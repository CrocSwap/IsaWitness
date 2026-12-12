/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrFinishRun
public import IsaWitness.Chip.GB10.SveBaseOutcome
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import IsaWitness.Chip.GB10.Ld1bEmptyWalk
import IsaWitness.Chip.GB10.SveEmptyMask

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem gb10_ld1bBr_idle_outcome {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (zero : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (SimdLength.lengthAt s.regs).toNat 8)) s.regs = 0) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_ld1bBr_outcome x s ready phase latch matched
  intro _ t hr live
  let vl := (SimdLength.lengthAt s.regs).toNat
  obtain ⟨u,acc,data,init,regs,_,_,a,cut⟩ := Ld1bBrRegistry.finish_run vl x t 0
    (by rw [hr]; exact zero)
  have mt : MatchesChipFull gb10 u.regs := by rw [regs,hr]; exact matched
  have phaseU := Decode.cycleExecReady_sameRegs regs live
  rw [sve_anyActive_zero] at cut
  apply decoderOutcome_of_eq cut
  apply sve_idle_outcome _ _ _ _ phaseU mt
  intro v _ readyV
  obtain ⟨w,ran,_,_,next⟩ := Ld1bRegistry.empty_phase_vl v readyV (zt x) (address a) acc data init
    (0 : BitVec (Sail.Int.toNatChecked (Int.ediv vl 8))) (fun i => sve_active_zero _ _ i)
  exact cycleDecodeOutcome_of_ok ran next

end IsaWitness.Chip.GB10
end
