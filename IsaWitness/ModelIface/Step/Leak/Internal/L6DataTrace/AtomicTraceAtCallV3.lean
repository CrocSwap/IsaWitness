/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.TypedReadTraceV3
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.TypedWriteTraceV3
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.AtomicFailFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
namespace TypedMem

theorem atomic_read_write_traceV3 {s u1 u2 t : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {ad : AddressDescriptor} {ti : Option TranslationInfo}
    {retR retW : PhysMemRetStatus} {old cmp newv : BitVec (8 * n)}
    (hrelAcc : isReleaseAccType acc) (hv : ad.vaddress = va)
    (pWalk : EventsPrefix s u1) (qWalk : dataVATraceV3 (eventDelta s u1) = [])
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (hRead : PhysMemRead ad n acc ti u1 = .ok (retR, old) u2)
    (hWrite : if atomicCmpFail acc.modop cmp old then t.events = u2.events
      else PhysMemWrite ad n acc ti newv u2 = .ok retW t) :
    EventsPrefix s t ∧
    dataVATraceV3 (eventDelta s t) = (some va.toNat, n, false) ::
      (if atomicCmpFail acc.modop cmp old then [] else [(some va.toNat, n, true)]) ∧
    dataVATraceV2 (eventDelta s t) = (some va.toNat, n, false) ::
      (if atomicCmpFail acc.modop cmp old then [] else [(some va.toNat, n, true)]) ∧
    Cycle.Proof.NoSveDataEventsV2 (eventDelta s t) ∧ runBytesV3 s t = runBytes s t := by
  obtain ⟨_, pRead, r3, r2⟩ :=
    physMemRead_nonGic_head_va ad n acc ti hrelAcc hG hU u1 u2 retR old hRead
  rw [hv] at r3 r2
  obtain ⟨e3, e2⟩ := quiet_before pWalk pRead qWalk
  have p12 : EventsPrefix s u2 := pWalk.trans pRead
  have s3 : dataVATraceV3 (eventDelta s u2) = [(some va.toNat, n, false)] := e3.trans r3
  have s2 : dataVATraceV2 (eventDelta s u2) = [(some va.toNat, n, false)] := e2.trans r2
  cases hf : atomicCmpFail acc.modop cmp old with
  | true =>
    simp only [hf, ↓reduceIte] at hWrite ⊢
    have pt : EventsPrefix s t := p12.trans (EventsPrefix.of_eq hWrite)
    have t3 : dataVATraceV3 (eventDelta s t) = [(some va.toNat, n, false)] := by
      simpa [eventDelta, hWrite] using s3
    have t2 : dataVATraceV2 (eventDelta s t) = [(some va.toNat, n, false)] := by
      simpa [eventDelta, hWrite] using s2
    have he := t3.trans t2.symm
    exact ⟨pt, t3, t2, noSveDataEventsV2_trace.mpr he, (runBytesV3_eq_iff_of_traceEq he).2⟩
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hWrite ⊢
    obtain ⟨_, pWr, w3, w2⟩ :=
      physMemWrite_nonGic_head_va ad n acc ti newv hrelAcc hG hU u2 t retW hWrite
    rw [hv] at w3 w2
    have pt : EventsPrefix s t := p12.trans pWr
    have t3 : dataVATraceV3 (eventDelta s t) =
        [(some va.toNat, n, false), (some va.toNat, n, true)] := by
      rw [p12.eventDelta_append pWr, dataVATraceV3_append, s3, w3]; rfl
    have t2 : dataVATraceV2 (eventDelta s t) =
        [(some va.toNat, n, false), (some va.toNat, n, true)] := by
      rw [p12.eventDelta_append pWr, dataVATraceV2_append, s2, w2]; rfl
    have he := t3.trans t2.symm
    exact ⟨pt, t3, t2, noSveDataEventsV2_trace.mpr he, (runBytesV3_eq_iff_of_traceEq he).2⟩

theorem cas_success_write_traceV3 {s u1 u2 t : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {ad : AddressDescriptor} {ti : Option TranslationInfo}
    {retR retW : PhysMemRetStatus} {cmp newv : BitVec (8 * n)}
    (hcas : acc.modop = .MemAtomicOp_CAS)
    (hrelAcc : isReleaseAccType acc) (hv : ad.vaddress = va)
    (pWalk : EventsPrefix s u1) (qWalk : dataVATraceV3 (eventDelta s u1) = [])
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (hRead : PhysMemRead ad n acc ti u1 = .ok (retR, cmp) u2)
    (hWrite : PhysMemWrite ad n acc ti newv u2 = .ok retW t) :
    EventsPrefix s t ∧ runBytesV3 s t = runBytes s t ∧
    ∀ b, b ∈ runBytesV3 s t ↔ b ∈ accBytes [(false, va, n), (true, va, n)] := by
  have hok : atomicCmpFail acc.modop cmp cmp = false := atomicCmpFail_cas_eq hcas
  obtain ⟨pt, t3, _, _, hEq⟩ := atomic_read_write_traceV3 (t := t) (retW := retW)
    (cmp := cmp) (newv := newv) hrelAcc hv pWalk qWalk hG hU hRead (by simp [hok, hWrite])
  refine ⟨pt, hEq, fun b => ?_⟩
  simp [runBytesV3, t3, hok, traceBytes, accBytes]

end TypedMem
end IsaWitness.Std.Leak
