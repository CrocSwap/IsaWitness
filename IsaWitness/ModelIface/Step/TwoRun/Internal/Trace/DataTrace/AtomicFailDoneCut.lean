/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AtomicTraceAtCallV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutCall

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
namespace TypedMem

theorem atomicFail_doneCutV3 {s u1 u2 t : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {ad : AddressDescriptor} {ti : Option TranslationInfo}
    {retR : PhysMemRetStatus} {old cmp : BitVec (8 * n)}
    (hcas : acc.modop = .MemAtomicOp_CAS) (hne : cmp ≠ old)
    (hrelAcc : isReleaseAccType acc) (hv : ad.vaddress = va)
    (pWalk : EventsPrefix s u1) (qWalk : dataVATraceV3 (eventDelta s u1) = [])
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (hRead : PhysMemRead ad n { acc with relsc := false } ti u1 = .ok (retR, old) u2)
    (hNoWr : t.events = u2.events)
    (hframe : ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b,
      el0ReadByte? t q = some b → el0ReadByte? s q = some b) :
    MemFaultCutV3 s t [(false, va, n)] (accBytes [(false, va, n)]).length [] ∧
    Cycle.Proof.NoSveDataEventsV2 (eventDelta s t) := by
  have hfail : atomicCmpFail acc.modop cmp old = true := atomicCmpFail_cas_ne hcas hne
  obtain ⟨pt, t3, t2, _, _⟩ := atomic_read_write_traceV3 (t := t) (cmp := cmp) (newv := old)
    (retW := retR) hrelAcc hv pWalk qWalk hG hU hRead (by simp [hfail, hNoWr])
  simp only [hfail, ↓reduceIte] at t3 t2
  exact atomicFail_cutV3_of_trace pt t3 t2 hframe

theorem atomicFail_doneCut {s u1 u2 t : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {ad : AddressDescriptor} {ti : Option TranslationInfo}
    {retR : PhysMemRetStatus} {old cmp : BitVec (8 * n)}
    (hcas : acc.modop = .MemAtomicOp_CAS) (hne : cmp ≠ old)
    (hrelAcc : isReleaseAccType acc) (hv : ad.vaddress = va)
    (pWalk : EventsPrefix s u1) (qWalk : dataVATraceV3 (eventDelta s u1) = [])
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (hRead : PhysMemRead ad n { acc with relsc := false } ti u1 = .ok (retR, old) u2)
    (hNoWr : t.events = u2.events)
    (hframe : ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b,
      el0ReadByte? t q = some b → el0ReadByte? s q = some b) :
    MemDoneCut s t [(false, va, n)] [] :=
  (atomicFail_doneCutV3 hcas hne hrelAcc hv pWalk qWalk hG hU hRead hNoWr hframe).1.1

end TypedMem
end IsaWitness.Std.Leak
