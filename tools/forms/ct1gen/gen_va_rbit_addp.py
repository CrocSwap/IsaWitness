#!/usr/bin/env python3
"""D937/D969 mechanical porter for VectorArithRbitAddp (4 forms: Rbit, AddpVector, AddpScalar, Addv)."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from v10port import git_show, load_form_rows, strip_ns, mech_port_body, wrap_c6

form_rows = load_form_rows()

rbit_prog = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/RbitProgram.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))
rbit_prog = rbit_prog.replace("Forms.Reversal.Bit.", "ReversalBit.").replace("v10RangeFoldRun ", "v10RangeFoldRunN ")

# AddpVector is already in VectorArithHalving; only Rbit, AddpScalar, Addv needed here.

radd_defs = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/ReduceAdd/Defs.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))
radd_prog = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/VectorArithmetic/ReduceAdd.lean"), "namespace IsaWitness.Std.Forms.VectorArithmetic"))
radd_prog = (radd_prog
    .replace("checkAdvSimd_run", "hSA.checkAdvSimd_run")
    .replace("SimdReg.writeV_run", "hSVS.writeV_run")
    .replace("BtiStep.bumpsState_regs", "bumpsState_regs")
    .replace("BtiStep.run_bumps", "run_bumps")
    .replace("feature_run", "hEodM.feature_run")
    .replace("usingAArch32_run", "hEodM.usingAArch32_run")
    .replace("ReadyBtiStep.ExecutionConfig", "ReadyBtiStep.ExecutionConfig")
)

rev_defs = """def step {w : Nat} (src : BitVec w) (i : Nat) (v : BitVec w) : BitVec w :=
  Sail.BitVec.update v (w - 1 - i) (BitVec.ofBool (src.getLsbD i))"""
rev_bit = mech_port_body(strip_ns(git_show("IsaWitness/Std/Forms/Reversal/Bit.lean"), "namespace IsaWitness.Std.Forms.Reversal.Bit"))
rev_bit = rev_bit[rev_bit.index("theorem get_update"):rev_bit.index("private theorem castSame")].replace("v10RangeFoldRun ", "v10RangeFoldRunN ").replace("IsaWitness.Std.Decode.singletonAccess", "IsaWitness.ModelIface.Decode.singletonAccess")

rbit_mask, rbit_val, rbit_see = form_rows["rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit"]
addps_mask, addps_val, addps_see = form_rows["addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd"]
addv_mask, addv_val, addv_see = form_rows["addv_advsimd_aarch64_instrs_vector_reduce_add_simd"]

mod_txt = wrap_c6(f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` RBIT, ADDP (vec/scalar), ADDV (4 forms; D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithRbitAddp

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hSVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact (Shape.vector (.byte false)).legal
  · exact (Shape.vector .doubleword).legal

private def PreservesRegs (p : Prog) : Prop :=
  ∀ s t, p.run s = .ok () t → t.regs = s.regs

private theorem done_preserves : PreservesRegs .done := by
  intro s t h; cases h; rfl

private theorem bumpsState_regs (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).regs = s.regs := by
  induction ks generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem run_bumps (ks : List Nat) (p : Prog) (s : State) :
    (BtiStep.bumps ks p).run s = p.run (BtiStep.bumpsState ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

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

private theorem checkAdvSimd_regs (s t : State) (h0 : s.regs.PSTATE.EL = EL0)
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

namespace ReversalBit
{rev_defs}
{rev_bit}
end ReversalBit

{rbit_prog}

{radd_defs}

{radd_prog}

private theorem sizes (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have upper : x.toNat < 4 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases vals with h | h | h | h <;>
    · have hx : x = BitVec.ofNat 2 x.toNat := by simp
      rw [hx, h]; decide

private theorem widths (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have upper : x.toNat < 2 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases vals with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

def rbitProg (q : BitVec 1) (d n : Fin 32) : Prog :=
  VectorResult.prog [4683, 4684, 4685] d (rbitValue (q == 1#1) n)

def addpScalarLayout (size : BitVec 2) : Option (Layout true) :=
  if size == 3#2 then some .doubleword else none

def addpScalarProg (size : BitVec 2) (d n : Fin 32) : Prog :=
  match addpScalarLayout size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog (reduceSites l) d (reduceValue l n)

private noncomputable def addpScalarModelFor (size : BitVec 2) (d n : Fin 32) : SailM Unit :=
  match addpScalarLayout size with
  | none => sailThrow (.Error_Undefined ())
  | some l => reduceModel l d n

def addvProg (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match reduceLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog (reduceSites l) d (reduceValue l n)

private noncomputable def addvModelFor (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    SailM Unit :=
  match reduceLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => reduceModel l d n

theorem step_rbit {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit
      = Form.value
      Form.rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit)
    (hq : fld word 30 1 = q) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (rbitProg q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (hVR.result_run (dataSize_legal (q == 1#1))
      (rbitModel_run (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
      (hRdy.preparedConfig ready _ []))
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨37, by change 37 < 42; decide⟩
  have hp : word &&& {rbit_mask} = {rbit_val} := pinned
  have hroute := decodeCertified (real := real) pc s 8 hseg none {rbit_see} arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit
    (fld word 0 5) (fld word 5 5) (fld word 30 1) _ = _
  rw [hrd, hrn, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases widths q with rfl | rfl <;>
    simp only [decode_rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit,
      nat, BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_addp_scalar {{real : Type}} [Sail.SailReal real]
    (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd
      = Form.value
      Form.addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd)
    (hsz : fld word 22 2 = size) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (addpScalarProg size ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := addpScalarModelFor size ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 0 < segs.length := by change 0 < 16; decide
    let arm := segs[0].get ⟨13, by change 13 < 39; decide⟩
    have hp : word &&& {addps_mask} = {addps_val} := pinned
    have hroute := decodeCertified (real := real) pc s 0 hseg none {addps_see} arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd
      (fld word 0 5) (fld word 5 5) (fld word 22 2) _ = _
    rw [hrd, hrn, hsz]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases sizes size with rfl | rfl | rfl | rfl <;>
      simp (config := {{ decide := true }}) only [
        decode_addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd,
        addpScalarModelFor, addpScalarLayout, Layout.bits, Layout.lanes,
        dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
        BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;>
      first | rfl | (simp only [← reduceModel_sisd_eq real] <;> rfl)
  · cases h : addpScalarLayout size with
    | none => simp only [addpScalarModelFor, addpScalarProg, h]; rfl
    | some l =>
      simp only [addpScalarModelFor, addpScalarProg, h]
      exact reduceModel_run l ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ _
        (hRdy.preparedConfig ready _ [])

theorem step_addv {{real : Type}} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.addv_advsimd_aarch64_instrs_vector_reduce_add_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.addv_advsimd_aarch64_instrs_vector_reduce_add_simd
      = Form.value
      Form.addv_advsimd_aarch64_instrs_vector_reduce_add_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.addv_advsimd_aarch64_instrs_vector_reduce_add_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (addvProg size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := addvModelFor size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 0 < segs.length := by change 0 < 16; decide
    let arm := segs[0].get ⟨14, by change 14 < 39; decide⟩
    have hp : word &&& {addv_mask} = {addv_val} := pinned
    have hroute := decodeCertified (real := real) pc s 0 hseg none {addv_see} arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_addv_advsimd_aarch64_instrs_vector_reduce_add_simd
      (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 30 1) _ = _
    rw [hrd, hrn, hsz, hq]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
      simp (config := {{ decide := true }}) only [
        decode_addv_advsimd_aarch64_instrs_vector_reduce_add_simd,
        addvModelFor, reduceLayout, Layout.bits, Layout.lanes,
        dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
        BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;>
      first | rfl | (simp only [← reduceModel_simd_eq real] <;> rfl)
  · cases h : reduceLayout (q == 1#1) size with
    | none => simp only [addvModelFor, addvProg, h]; rfl
    | some l =>
      simp only [addvModelFor, addvProg, h]
      exact reduceModel_run l ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ _
        (hRdy.preparedConfig ready _ [])

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithRbitAddp
""")
open("IsaWitness/ModelIface/Decode/FormsStep/VectorArithRbitAddp.lean", "w").write(mod_txt)
print("Generated VectorArithRbitAddp (4 forms)")
