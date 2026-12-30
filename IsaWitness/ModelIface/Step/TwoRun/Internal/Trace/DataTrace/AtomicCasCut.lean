/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AtomicSuccessDoneCut

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
namespace TypedMem

theorem cas_cutV3 {s u1 u2 t : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {ad : AddressDescriptor} {ti : Option TranslationInfo}
    {retR retW : PhysMemRetStatus} {old cmp op : BitVec (8 * n)}
    (hcas : acc.modop = .MemAtomicOp_CAS)
    (hrelAcc : isReleaseAccType acc) (hv : ad.vaddress = va)
    (pWalk : EventsPrefix s u1) (qWalk : dataVATraceV3 (eventDelta s u1) = [])
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (hRead : PhysMemRead ad n { acc with relsc := false } ti u1 = .ok (retR, old) u2)

    (low : va.toNat + n ≤ 2 ^ 55)
    (effect : if cmp = old then
        PhysMemWrite ad n { acc with acqsc := false } ti op u2 = .ok retW t
      else t.events = u2.events)
    (frame : ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b, el0ReadByte? t q = some b →
      if cmp = old ∧ va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n then
        op.extractLsb' (8 * (q.toNat - va.toNat)) 8 = b
      else el0ReadByte? s q = some b) :
    if cmp = old then
      let L := [(false, va, n), (true, va, n)]
      MemFaultCutV3 s t L (accBytes L).length (byteWrites va op n)
    else
      let L := [(false, va, n)]
      MemFaultCutV3 s t L (accBytes L).length [] := by
  by_cases e : cmp = old
  · subst cmp
    rw [ite_eq_left rfl] at effect ⊢
    obtain ⟨pref, eq, bytes⟩ :=
      cas_success_write_traceV3 hcas hrelAcc hv pWalk qWalk hG hU hRead effect
    exact atomic_write_done low pref eq bytes (by simpa using frame)
  · rw [ite_eq_right e] at effect ⊢
    exact (atomicFail_doneCutV3 hcas e hrelAcc hv pWalk qWalk hG hU hRead effect
      (by simpa [e] using frame)).1

end TypedMem
end IsaWitness.Std.Leak
