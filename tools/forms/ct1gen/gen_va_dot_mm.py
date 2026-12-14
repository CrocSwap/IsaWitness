#!/usr/bin/env python3
"""D937/D969 mechanical porter for 12 forms:
  - VectorArithDotKernel (DotProduct, MixedDotProduct, MatrixMultiplyAccumulate, IntegerReciprocalEstimate/Vector)
  - VectorArithDotForms (7 forms: Sdot/Udot vec+elt, Sudot elt, Usdot vec+elt)
  - VectorArithMatRecipForms (5 forms: Smmla, Ummla, Usmmla, Urecpe, Ursqrte)
"""
import sys, os, re
sys.path.insert(0, os.path.dirname(__file__))
from v10port import git_show, load_form_rows, strip_ns, mech_port_body, wrap_c6

form_rows = load_form_rows()

def port_dot(path, ns):
    s = mech_port_body(strip_ns(git_show(path), ns))
    # Also strip *_effects theorems
    s = re.sub(
        r"(?:private )?theorem \w+_effects\b.*?(?=\n(?:private |noncomputable |theorem |def |abbrev |inductive |structure |/-|$))",
        "",
        s,
        flags=re.S,
    )
    return (s
        .replace("IsaWitness.Std.Decode.singletonAccess", "IsaWitness.ModelIface.Decode.singletonAccess")
        .replace("IsaWitness.Std.Regime.bit1_cases", "bit1_cases")
        .replace("IsaWitness.Std.Regime.bit2_cases", "bit2_cases")
        .replace("RangeTransfer.model_run", "hRT.model_run")
        .replace("checkAdvSimd_run", "hSA.checkAdvSimd_run")
        .replace("SimdReg.writeV_run", "hSVS.writeV_run")
        .replace("feature_run", "hEodM.feature_run")
        .replace("usingAArch32_run", "hEodM.usingAArch32_run")
        .replace("BtiStep.bumpsState_regs", "bumpsState_regs")
        .replace("BtiStep.run_bumps", "run_bumps")
        .replace("Prog.run_bump", "prog_run_bump")
        .replace("Prog.run_peek", "prog_run_peek")
        .replace("Prog.run_choose", "prog_run_choose")
        .replace("v10RangeFoldRun ", "v10RangeFoldRunN ")
    )

dp_defs = port_dot("IsaWitness/Std/Forms/VectorArithmetic/DotProduct/Defs.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.DotProduct")
dp_prog = port_dot("IsaWitness/Std/Forms/VectorArithmetic/DotProduct.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.DotProduct")
mdp_defs = port_dot("IsaWitness/Std/Forms/VectorArithmetic/MixedDotProduct/Defs.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.MixedDotProduct")
mdp_prog = port_dot("IsaWitness/Std/Forms/VectorArithmetic/MixedDotProduct.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.MixedDotProduct")
mm_defs = port_dot("IsaWitness/Std/Forms/VectorArithmetic/MatrixMultiplyAccumulate/Defs.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.MatrixMultiplyAccumulate")
mm_prog = port_dot("IsaWitness/Std/Forms/VectorArithmetic/MatrixMultiplyAccumulate.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.MatrixMultiplyAccumulate")
ire_defs = port_dot("IsaWitness/Std/Forms/VectorArithmetic/IntegerReciprocalEstimate/Defs.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalEstimate")
ire_prog = port_dot("IsaWitness/Std/Forms/VectorArithmetic/IntegerReciprocalEstimate.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalEstimate")
irv_defs = port_dot("IsaWitness/Std/Forms/VectorArithmetic/IntegerReciprocalVector/Defs.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalVector")
irv_prog = port_dot("IsaWitness/Std/Forms/VectorArithmetic/IntegerReciprocalVector.lean", "namespace IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalVector")
if "theorem loop_writes" in irv_prog:
    irv_prog = irv_prog[:irv_prog.index("theorem loop_writes")]

# 1. VectorArithDotKernel.lean
kern_mod = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.RangeTransfer

/-!
# `FormsStep` kernel for DotProduct, MixedDotProduct, MatrixMultiplyAccumulate, IntegerReciprocal (12 forms; D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hSVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
variable [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]

theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem bit2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have upper : x.toNat < 4 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases vals with h | h | h | h <;>
    · have hx : x = BitVec.ofNat 2 x.toNat := by simp
      rw [hx, h]; decide

theorem bit1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have upper : x.toNat < 2 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases vals with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

theorem bumpsState_regs (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).regs = s.regs := by
  induction ks generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem run_bumps (ks : List Nat) (p : Prog) (s : State) :
    (BtiStep.bumps ks p).run s = p.run (BtiStep.bumpsState ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem prog_run_bump (site : Nat) (k : Prog) (s : State) :
    (Prog.bump site k).run s = k.run (bumpState site s) := rfl

theorem prog_run_peek {{α : Type}} (f : Regs → α) (k : α → Prog) (s : State) :
    (Prog.peek f k).run s = (k (f s.regs)).run s := rfl

theorem prog_run_choose {{α : Type}} (site : Nat) (u : Undef α) (k : α → Prog) (s : State) :
    (Prog.choose site u k).run s =
      EStateM.bind (PreSail.occLabel site) (fun lbl =>
        EStateM.bind (u.run lbl) (fun v => (k v).run)) s := rfl

private def PreservesRegs (p : Prog) : Prop :=
  ∀ s t, p.run s = .ok () t → t.regs = s.regs

private theorem done_preserves : PreservesRegs .done := by
  intro s t h; cases h; rfl

private theorem testRegs_preserves (c : Regs → Bool) {{p q : Prog}}
    (hp : PreservesRegs p) (hq : PreservesRegs q) : PreservesRegs (testRegs c p q) := by
  intro s t h
  cases hc : c s.regs
  · exact hq s t (by simpa only [testRegs, Prog.run, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, hc, Bool.false_eq_true, ↓reduceIte] using h)
  · exact hp s t (by simpa only [testRegs, Prog.run, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, hc, ↓reduceIte] using h)

private theorem askEL2_preserves {{k : Bool → Prog}} (h : ∀ b, PreservesRegs (k b)) :
    PreservesRegs (askEL2 k) := by
  intro s t hrun
  rw [hSA.askEL2_run] at hrun
  exact (h _ _ _ hrun).trans (bumpsState_regs _ _)

private theorem askHost_preserves {{k : Bool → Prog}} (h : ∀ b, PreservesRegs (k b)) :
    PreservesRegs (askHost k) := by
  intro s t hrun
  rw [hSA.askHost_run] at hrun
  exact (h _ _ _ hrun).trans (bumpsState_regs _ _)

private theorem askFullA64_preserves {{k : Bool → Prog}} (h : ∀ b, PreservesRegs (k b)) :
    PreservesRegs (askFullA64 k) := by
  unfold askFullA64
  apply testRegs_preserves _ _ (h false)
  have h3 : PreservesRegs (testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)) :=
    testRegs_preserves _ (h true) (h false)
  have h2 : PreservesRegs (askEL2 fun enabled => if enabled then
      testRegs fullA64El2 (testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)) (k false)
      else testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)) := by
    apply askEL2_preserves; intro b; cases b
    · exact h3
    · exact testRegs_preserves _ h3 (h false)
  apply askHost_preserves; intro b; cases b
  · exact testRegs_preserves _ h2 (h false)
  · exact h2

private theorem enterStreamingTrap_preserves (el : BitVec 2) : PreservesRegs (enterStreamingTrap el) := by
  intro s t h
  simp only [enterStreamingTrap, Prog.run, bind, EStateM.bind, Call.run, Exc.run] at h
  repeat (split at h <;> try cases h)
  rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ htake
  obtain ⟨_, _, he⟩ := (hAE.ae_take el _ _ 0).err _
  rw [he] at htake; cases htake

theorem checkAdvSimd_regs (s t : State) (h0 : s.regs.PSTATE.EL = EL0)
    (h32 : Regime.noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (h : AArch64_CheckFPAdvSIMDEnabled () s = .ok () t) : t.regs = s.regs := by
  have he := hSA.checkAdvSimd_run .done s h0 h32 h64
  have hrun : (checkFpen (checkStreaming .done)).run s = .ok () t := by
    change (checkAdvSimd .done).run s = .ok () t
    rw [← he]; simp [EStateM.bind, h, Prog.run, pure, EStateM.pure]
  rw [← hSA.checkFpen_run _ s h0 h32 h64] at hrun
  cases hf : AArch64_CheckFPEnabled () s with
  | error e u => simp only [EStateM.bind, hf] at hrun; cases hrun
  | ok _ u =>
    simp only [EStateM.bind, hf] at hrun
    have hu := hSA.checkFPEnabled_regs s u h0 h32 h64 hf
    have hst : PreservesRegs streamingTrap :=
      askEL2_preserves (fun b => by
        cases b
        · exact enterStreamingTrap_preserves EL1
        · exact testRegs_preserves _ (enterStreamingTrap_preserves EL2)
            (enterStreamingTrap_preserves EL1))
    have hcs : PreservesRegs (checkStreaming .done) :=
      testRegs_preserves _ (askFullA64_preserves (fun b => by
        cases b
        · exact hst
        · exact done_preserves)) done_preserves
    exact (hcs u t hrun).trans hu

namespace DotProduct
{dp_defs}
{dp_prog}
end DotProduct

namespace MixedDotProduct
{mdp_defs}
{mdp_prog}
end MixedDotProduct

namespace MatrixMultiplyAccumulate
{mm_defs}
{mm_prog}
end MatrixMultiplyAccumulate

namespace IntegerReciprocalEstimate
{ire_defs}
{ire_prog}
end IntegerReciprocalEstimate

namespace IntegerReciprocalVector
{irv_defs}
{irv_prog}
end IntegerReciprocalVector

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithDotKernel.lean", "w").write(kern_mod)
print("Generated VectorArithDotKernel")
