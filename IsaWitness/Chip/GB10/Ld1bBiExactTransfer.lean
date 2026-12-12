/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiTransferCut
public import IsaWitness.Chip.GB10.Ld1bBiDecodeOutcome
public import IsaWitness.Chip.GB10.SveExactMemory
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Ld1bRegistry
/-- The postcondition is needed only for the load reached from the finish
state. The load sees the original decoder memory and event log. -/
@[expose] def ExactTransferPost (x : Fields) (s : State) : Prop :=
  let vl := (lengthAt s.regs).toNat
  let n := predicateSize vl
  let m := pValue (pg x) n s.regs
  ∀ t : State, t.regs = Register.SEE.set ld1bBi.seeIndex s.regs →
    t.mem = s.mem → t.events = s.events → t.tags = s.tags → CycleExecReady t →
    ∀ (u : State) (init : BitVec vl) (data : BitVec 8) (acc : AccessDescriptor),
      u.regs = Register.SEE.set ld1bBi.seeIndex s.regs →
      u.mem = s.mem → u.events = s.events → CycleExecReady u →
      let p := load m (zt x) n (address x.imm4.toInt n (Bytes.base x.rn s.regs)) acc data init
      (finish x vl).run t = p.run u → DecoderOutcome p.run u ∧ CntdTerminal p.run u

theorem exact_transfer_finish (x : Fields) (s : State)
    (active : Mask.anyActive (pValue (pg x) (predicateSize (lengthAt s.regs).toNat) s.regs) 8 = true)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (post : ExactTransferPost x s) (t : State) (hr : t.regs = Register.SEE.set ld1bBi.seeIndex s.regs)
    (mem : t.mem = s.mem) (ev : t.events = s.events) (tags : t.tags = s.tags)
    (hp : CycleExecReady t) :
    let p := finish x (lengthAt s.regs).toNat
    DecoderOutcome p.run t ∧ CntdTerminal p.run t := by
  let vl := (lengthAt s.regs).toNat
  let m := pValue (pg x) (predicateSize vl) s.regs
  have hm : pValue (pg x) (predicateSize vl) t.regs = m := by rw [hr]; rfl
  have good : x.rn.toNat ≠ 31 ∨ LdstKit.spBad t.regs = false := by rw [hr]; exact safe
  obtain ⟨u,init,data,acc,ur,um,ue,eq⟩ := transfer_cut x vl t m hm active good
  have baseEq : Bytes.base x.rn t.regs = Bytes.base x.rn s.regs := by rw [hr]; rfl
  rw [baseEq] at eq
  have res := post t hr mem ev tags hp u init data acc (ur.trans hr)
    (um.trans mem) (ue.trans ev) (Decode.cycleExecReady_sameRegs ur hp) eq
  exact ⟨decoderOutcome_of_eq eq res.1, CntdTerminal.transfer ur eq res.2⟩
end Ld1bRegistry

theorem gb10_ld1bBi_exact_transfer_release {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (active : Mask.anyActive (pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs) 8 = true)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false) (post : Ld1bRegistry.ExactTransferPost x s) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  exact gb10_sve_exact_memory ld1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x)
    (fun _ => Ld1bRegistry.exact_transfer_finish x s active safe post)

end IsaWitness.Chip.GB10
end
