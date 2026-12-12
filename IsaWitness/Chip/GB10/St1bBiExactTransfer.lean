/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiTransferCut
public import IsaWitness.Chip.GB10.St1bBiDecodeOutcome
public import IsaWitness.Chip.GB10.SveExactMemory
import IsaWitness.Std.Forms.Sve.St1bBi.Binding
import IsaWitness.Std.Forms.Sve.St1bBi.Decode
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.Forms.Sve.Bytes
open IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

/-- On the active safe-base path it suffices to handle the byte store.
The byte walk starts with the memory and event log of the original instruction. -/
theorem gb10_st1bBi_exact_transfer {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready st1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (active : Mask.anyActive (pValue (pg x)
      (Sail.Int.toNatChecked (Int.ediv (SimdLength.lengthAt s.regs).toNat 8)) s.regs) (width x) = true)
    (callback : ∀ (u : State) (seed : AccessDescriptor),
      u.regs = Register.SEE.set st1bBi.seeIndex s.regs → u.mem = s.mem →
      u.events = s.events → CycleExecReady u →
      let vl := (SimdLength.lengthAt s.regs).toNat
      let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
      let walk := Bytes.store mask (zValue (zt x) vl s.regs) (width x) (lanes x vl)
        (address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs))
        (Mem.accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed s.regs)
      DecoderOutcome walk.run u ∧ CntdTerminal walk.run u) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_sve_exact_memory st1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x)
  intro _ t hr hm he _ live
  let vl := (SimdLength.lengthAt s.regs).toNat
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  have ok : x.rn.toNat ≠ 31 ∨ LdstKit.spBad t.regs = false := by rw [hr]; exact safe
  obtain ⟨u,seed,regs,mem,events,cut⟩ :=
    St1bBiRegistry.active_transfer_cut x vl t m (by rw [hr]; rfl) active ok
  obtain ⟨outcome,terminal⟩ := callback u seed (regs.trans hr) (mem.trans hm) (events.trans he)
    (Decode.cycleExecReady_sameRegs regs live)
  rw [hr] at cut
  exact ⟨decoderOutcome_of_eq cut outcome, CntdTerminal.transfer regs cut terminal⟩

end IsaWitness.Chip.GB10
end
