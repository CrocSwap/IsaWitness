/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.ReadyBtiStep

public section
namespace IsaWitness.Std.Forms.Sve
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false

theorem withVL_run (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (m : Int → SailM Unit) (p : Nat → Prog)
    (run : ∀ (vl : Nat) (t : State), vl ∈ [128,256,512,1024,2048] →
      lengthAt s.regs = vl → t.regs = s.regs → m vl t = (p vl).run t) :
    (CurrentVL_read () >>= m) s = (withVL p).run s := by
  have len := currentLength_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0 cfg.implementationParameters
  have valid : ValidImplementedVectorLength (lengthAt s.regs) := roundedLength_valid _ _
  have hv : (lengthAt s.regs).toNat ∈ [128,256,512,1024,2048] ∧
      lengthAt s.regs = ((lengthAt s.regs).toNat : Int) := by
    simp [ValidImplementedVectorLength] at valid ⊢
    omega
  let t := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  have h := run _ t hv.1 hv.2 (BtiStep.bumpsState_regs _ _)
  rw [← hv.2] at h
  cases hs : streaming s.regs <;>
    simp only [withVL, testRegs, Prog.run_test, hs, Bool.false_eq_true, ite_false, ite_true,
      lengthSetup_run, Prog.run_peek, BtiStep.bumpsState_regs, bind, EStateM.bind, len] <;>
    simpa only [t, hs] using h

end IsaWitness.Std.Forms.Sve
end
