/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrIdleOutcome
import all IsaWitness.Chip.GB10.St1bBrIdleOutcome
public import IsaWitness.Chip.GB10.SveFaultRelease
import IsaWitness.Std.Forms.Sve.St1bBr.Decode
import all IsaWitness.Std.Forms.Sve.Bytes.Base

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

theorem gb10_st1bBr_active_fault_release {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready st1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (sp : x.rn.toNat = 31) (bad : LdstKit.spBad s.regs = true)
    (active : Mask.anyActive (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv
      (lengthAt s.regs).toNat 8)) s.regs) (width x) = true) :
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_sve_fault_release st1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x)
  intro _ t regs ph
  obtain ⟨a,init,acc,v,fetch,ar,eq⟩ := to_base x t (lengthAt s.regs).toNat
  have enabled : Mask.anyActive (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv
      (lengthAt s.regs).toNat 8)) t.regs) (width x) = true := by rw [regs]; exact active
  simp only [enabled, selectBase, Bool.not_true, Bool.false_eq_true, ite_false, sp,
    beq_self_eq_true, ite_true] at eq
  exact CntdTerminal.transfer ar eq (sve_sp_bad_terminal fetch a (Decode.cycleExecReady_sameRegs ar ph)
    (by rw [ar,regs]; exact matched) (by rw [ar,regs]; exact bad))

end IsaWitness.Chip.GB10
end
