/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrTransferCut
public import IsaWitness.Chip.GB10.SveFaultRelease
import IsaWitness.Std.Forms.Sve.Ld1bBr.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBr.Decode
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve.Ld1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false
set_option maxRecDepth 14000

theorem gb10_ld1bBr_transfer_release {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (active : Forms.Sve.Mask.anyActive (pValue (pg x)
      (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs) 8 = true)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (go : let vl := (lengthAt s.regs).toNat
          let p := Sail.Int.toNatChecked (Int.ediv vl 8)
          ∀ t : State, t.regs = Register.SEE.set ld1bBr.seeIndex s.regs → CycleExecReady t →
          ∀ u : State, u.regs = t.regs → u.mem = t.mem → u.events = t.events → CycleExecReady u →
          ∀ (seed : AccessDescriptor) (data : BitVec 8) (init : BitVec vl),
            let act := (load (pValue (pg x) p s.regs) (zt x) p
              (address (base x.rn t.regs, offset x.rm t.regs))
              (Mem.accSVEV2 .MemOp_LOAD false true true seed t.regs) data init).run
            DecoderOutcome act u ∧ CntdTerminal act u) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let vl := (lengthAt s.regs).toNat
  have normal (t : State) (hr : t.regs = Register.SEE.set ld1bBr.seeIndex s.regs)
      (live : CycleExecReady t) :
      DecoderOutcome (finish x vl).run t ∧ CntdTerminal (finish x vl).run t := by
    obtain ⟨u,seed,data,init,regs,mem,events,cut⟩ := Ld1bBrRegistry.transfer_cut x vl t
      (pValue (pg x) _ s.regs) (by rw [hr]; rfl) active (by rw [hr]; exact safe)
    obtain ⟨out,term⟩ := go t hr live u regs mem events (Decode.cycleExecReady_sameRegs regs live) seed data init
    exact ⟨decoderOutcome_of_eq cut out,CntdTerminal.transfer regs cut term⟩
  exact ⟨gb10_ld1bBr_outcome x s ready phase latch matched (fun _ t hr live => (normal t hr live).1),
    gb10_sve_fault_release ld1bBr (encode x) s ready phase latch matched
      (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x)
      (fun _ t hr live => (normal t hr live).2)⟩

end IsaWitness.Chip.GB10
end
