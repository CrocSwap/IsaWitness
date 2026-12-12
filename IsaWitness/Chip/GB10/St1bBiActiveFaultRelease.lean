/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiActiveFaultOutcome
public import IsaWitness.Chip.GB10.SveFaultRelease
import IsaWitness.Std.Forms.Sve.St1bBi.Binding
import IsaWitness.Std.Forms.Sve.St1bBi.Decode
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem gb10_st1bBi_active_fault_release {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready st1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (sp : x.rn.toNat = 31) (bad : LdstKit.spBad s.regs = true)
    (active : Mask.anyActive (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (SimdLength.lengthAt s.regs).toNat 8)) s.regs) (width x) = true) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ⟨gb10_st1bBi_active_fault_outcome x s ready phase latch matched sp bad active,?_⟩
  apply gb10_sve_fault_release st1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x)
  intro _ t hr live
  let vl := (SimdLength.lengthAt s.regs).toNat
  obtain ⟨u,acc,b,init,regs,cut⟩ := St1bBiRegistry.finish_run vl x t (pValue (pg x) _ s.regs)
    (by rw [hr]; exact rfl)
  have mt : MatchesChipFull gb10 u.regs := by rw [regs,hr]; exact matched
  have phaseU := Decode.cycleExecReady_sameRegs regs live
  rw [active] at cut
  simp only [selectBase, Bool.not_true, Bool.false_eq_true, ite_false, sp, beq_self_eq_true, ite_true] at cut
  exact CntdTerminal.transfer regs cut (sve_sp_bad_terminal _ u phaseU mt (by rw [regs,hr]; exact bad))

end IsaWitness.Chip.GB10
end
