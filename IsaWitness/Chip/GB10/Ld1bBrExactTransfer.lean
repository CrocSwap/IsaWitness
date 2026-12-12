/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrTransferCut
public import IsaWitness.Chip.GB10.SveExactMemory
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

theorem gb10_ld1bBr_exact_transfer {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ld1bBr s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (active : Forms.Sve.Mask.anyActive (pValue (pg x)
      (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs) 8 = true)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (go : let vl := (lengthAt s.regs).toNat
          let p := Sail.Int.toNatChecked (Int.ediv vl 8)
          ∀ u : State, u.regs = Register.SEE.set ld1bBr.seeIndex s.regs →
            u.mem = s.mem → u.events = s.events → CycleExecReady u →
          ∀ (seed : AccessDescriptor) (data : BitVec 8) (init : BitVec vl),
            let act := (load (pValue (pg x) p s.regs) (zt x) p
              (address (base x.rn s.regs, offset x.rm s.regs))
              (Mem.accSVEV2 .MemOp_LOAD false true true seed s.regs) data init).run
            DecoderOutcome act u ∧ CntdTerminal act u) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  apply gb10_sve_exact_memory ld1bBr (encode x) s ready phase latch matched
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x)
  intro _ t hr hm he _ live
  let vl := (lengthAt s.regs).toNat
  obtain ⟨u,seed,data,init,regs,mem,events,cut⟩ := Ld1bBrRegistry.transfer_cut x vl t
    (pValue (pg x) _ s.regs) (by rw [hr]; rfl) active (by rw [hr]; exact safe)
  obtain ⟨out,term⟩ := go u (regs.trans hr) (mem.trans hm) (events.trans he)
    (Decode.cycleExecReady_sameRegs regs live) seed data init
  rw [hr] at cut
  exact ⟨decoderOutcome_of_eq cut out,CntdTerminal.transfer regs cut term⟩

end IsaWitness.Chip.GB10
end
