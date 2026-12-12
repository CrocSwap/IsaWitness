/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiTransferCut
public import IsaWitness.Chip.GB10.St1bBiDecodeOutcome
public import IsaWitness.Chip.GB10.SveFaultRelease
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
The callback sees the precise transfer parameters and prefix frame. -/
theorem gb10_st1bBi_transfer_release {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready st1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (active : Mask.anyActive (pValue (pg x)
      (Sail.Int.toNatChecked (Int.ediv (SimdLength.lengthAt s.regs).toNat 8)) s.regs) (width x) = true)
    (callback : ∀ (t u : State) (seed : AccessDescriptor),
      t.regs = Register.SEE.set st1bBi.seeIndex s.regs → CycleExecReady t →
      u.regs = t.regs → u.mem = t.mem → u.events = t.events → CycleExecReady u →
      let vl := (SimdLength.lengthAt s.regs).toNat
      let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) t.regs
      let walk := Bytes.store mask (zValue (zt x) vl t.regs) (width x) (lanes x vl)
        (address x.imm4.toInt (lanes x vl) (Bytes.base x.rn t.regs))
        (Mem.accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed t.regs)
      DecoderOutcome walk.run u ∧ CntdTerminal walk.run u) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let vl := (SimdLength.lengthAt s.regs).toNat
  have normal (t : State) (hr : t.regs = Register.SEE.set st1bBi.seeIndex s.regs)
      (live : CycleExecReady t) :
      DecoderOutcome (finish x vl).run t ∧ CntdTerminal (finish x vl).run t := by
    let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) t.regs
    have act : Mask.anyActive m (width x) = true := by unfold m; rw [hr]; exact active
    have ok : x.rn.toNat ≠ 31 ∨ LdstKit.spBad t.regs = false := by rw [hr]; exact safe
    obtain ⟨u,seed,regs,mem,events,cut⟩ :=
      St1bBiRegistry.active_transfer_cut x vl t m rfl act ok
    obtain ⟨outcome,terminal⟩ := callback t u seed hr live regs mem events
      (Decode.cycleExecReady_sameRegs regs live)
    exact ⟨decoderOutcome_of_eq cut outcome, CntdTerminal.transfer regs cut terminal⟩
  constructor
  · exact gb10_st1bBi_outcome x s ready phase latch matched (fun t hr h => (normal t hr h).1)
  · exact gb10_sve_fault_release st1bBi (encode x) s ready phase latch matched
      (k := finish x) (invalid := false) (binding x) (decode_eq x)
      (fun _ t hr h => (normal t hr h).2)

end IsaWitness.Chip.GB10
end
