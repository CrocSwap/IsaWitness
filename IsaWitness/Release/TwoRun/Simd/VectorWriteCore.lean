/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.SimdBank
public import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Kit.SimdReg
import IsaWitness.ModelIface.Core.Export.ModelFacts

/-! Vector writes shared by arithmetic, transfer and load steps, under the condition `Enabled`. The facts about one write are
those of `TwoRunSimdSteps`. -/
@[expose] public noncomputable section
namespace IsaWitness.Std.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

export IsaWitness.Release.Export.TwoRunSimdSteps (seen writeEnd writeMem writeRegs writeRun writeThen lanes)

/-- A register-only vector result, up to unused draws before the write. -/
theorem vectorRun {n : Nat} (sites : List Nat) (d : Fin 32) (v : Regs → BitVec n)
    (s : State) (h : Enabled s) :
    ∃ r : State, r.regs = s.regs ∧ r.mem = s.mem ∧
      (IsaWitness.Forms.Impl.VectorResult.prog sites d v).run s =
        .ok () (writeEnd d (v s.regs) r) := by
  have a := IsaWitness.Release.Export.TwoRunSimdSteps.afterAccess s
  exact ⟨_, (IsaWitness.Std.BtiStep.bumpsState_regs _ _).trans a.1, (bumpsMem _ _).trans a.2,
    IsaWitness.Release.Export.TwoRunSimdSteps.vectorRun sites d v s ((enabled_iff_access s).mp h)⟩

/-- The two decode cases share one enabled execution, including forms with
nonempty decode draw lists. Keep the SEE update and the draws in order. -/
theorem caseRun {F : Type} (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec F)
    (see : Int) (ks : List Nat) (real : Type) [SailReal real] (x : F)
    (c : Case F) (hc : c ∈ IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (s : State) (hb : ∀ m : State, m.regs = Register.SEE.set see s.regs → btiFault m = false) :
    (c.prog real x).run s = (E.prog x).run (BtiStep.bumpsState ks (seen see s)) := by
  have hprefix (p : Prog) :
      (IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks p).run s =
        p.run (BtiStep.bumpsState ks (seen see s)) := by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix
    rw [IsaWitness.Std.Prog.run_setRegs]
    exact IsaWitness.Std.BtiStep.run_bumps ks p (seen see s)
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hprefix _
  rcases List.mem_cons.mp hc with rfl | hc
  · change (IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks (.test btiFault
      (.call (fun u => .exc (.branchTargetException (pcBits u))) fun _ => E.prog x)
      (E.prog x))).run s = _
    rw [hprefix, IsaWitness.Std.Prog.run_test, hb _ (IsaWitness.Std.BtiStep.bumpsState_regs ks (seen see s))]
    rfl
  · cases hc

end IsaWitness.Std.Simd
end
