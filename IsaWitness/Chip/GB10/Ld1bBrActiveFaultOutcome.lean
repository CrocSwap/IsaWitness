/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrFinishRun
public import IsaWitness.Chip.GB10.SveBaseOutcome
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem gb10_ld1bBr_active_fault_outcome {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (sp : x.rn.toNat = 31) (bad : LdstKit.spBad s.regs = true)
    (active : Mask.anyActive (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (SimdLength.lengthAt s.regs).toNat 8)) s.regs) 8 = true) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_ld1bBr_outcome x s ready phase latch matched
  intro _ t hr live
  let vl := (SimdLength.lengthAt s.regs).toNat
  obtain ⟨u,acc,data,init,regs,_,_,a,cut⟩ := Ld1bBrRegistry.finish_run vl x t (pValue (pg x) _ s.regs)
    (by rw [hr]; exact rfl)
  have mt : MatchesChipFull gb10 u.regs := by rw [regs,hr]; exact matched
  have phaseU := Decode.cycleExecReady_sameRegs regs live
  rw [active] at cut
  simp only [selectBase, Bool.not_true, Bool.false_eq_true, ite_false, sp, beq_self_eq_true, ite_true] at cut
  exact decoderOutcome_of_eq cut (sve_sp_bad_outcome _ u phaseU mt (by rw [regs,hr]; exact bad))

end IsaWitness.Chip.GB10
end
