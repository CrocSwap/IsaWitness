/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrEmptyCut
import all IsaWitness.Chip.GB10.Ld1bBrEmptyCut
public import IsaWitness.Chip.GB10.Ld1bEmptyWalk
import IsaWitness.Chip.GB10.SveEmptyMask
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Read

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem ld1bBr_empty_finish_base (vl : Nat) (x : Fields) (s : State) (phase : CycleExecReady s)
    (base : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) (zero : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs = 0) :
    ∃ t : State, (finish x vl).run s = .ok () t ∧ t.mem = s.mem ∧
      t.events = s.events ∧ CycleExecReady t := by
  obtain ⟨u,acc,data,init,regs,mem,events,a,cut⟩ := Ld1bBrRegistry.empty_cut_vl vl x s base zero
  obtain ⟨t,ok,tm,te,ready⟩ := Ld1bRegistry.empty_phase_vl u (Decode.cycleExecReady_sameRegs regs phase)
    (zt x) (address a) acc data init (0 : BitVec (Sail.Int.toNatChecked (Int.ediv vl 8))) (fun i => sve_active_zero _ _ i)
  exact ⟨t,cut.trans ok,tm.trans mem,te.trans events,ready⟩

theorem gb10_ld1bBr_empty_aligned {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (base : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) (zero : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (SimdLength.lengthAt s.regs).toNat 8)) s.regs = 0) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_ld1bBr_outcome x s ready phase latch matched
  intro _ t hr live
  obtain ⟨_,ok,_,_,next⟩ := ld1bBr_empty_finish_base (SimdLength.lengthAt s.regs).toNat x t live (by rw [hr]; exact base) (by rw [hr]; exact zero)
  exact cycleDecodeOutcome_of_ok ok next

end IsaWitness.Chip.GB10
end
