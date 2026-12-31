/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.ReadKind
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBind
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedMemDefs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
namespace TypedMem

private theorem forM_writeByte_events (l : List (Nat × BitVec 8)) (t : State) :
    (List.forM l (fun (p : Nat × BitVec 8) => (PreSail.writeByte p.1 p.2 : SailM PUnit))) t =
      .ok PUnit.unit { t with mem := l.foldl (fun m p => m.insert p.1 p.2) t.mem } := by
  induction l generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    show EStateM.bind (PreSail.writeByte x.1 x.2) (fun _ => List.forM xs _) t = _
    simp only [EStateM.bind, PreSail.writeByte, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet]
    exact ih _

theorem dataKind_writeReq_explicit (acc : AccessDescriptor) (ti : Option TranslationInfo)
    (n : Nat) (va : BitVec 64) (pa : BitVec 56) (v : BitVec (8 * n)) (h : isReleaseAccType acc) :
    isExplicitV3 (write_request acc ti n va pa v).access_kind = true := by
  change isExplicitV3 (AccessDescriptor_to_Access_kind acc) = true
  rw [IsaWitness.ReadKind.view]
  cases IsaWitness.ReadKind.nt acc <;> rcases acc with ⟨t⟩ <;>
    rcases h with h | h <;> change t = _ at h <;> subst t <;> rfl

theorem physMemWrite_nonGic_head_va (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (v : BitVec (8 * n)) (hrelAcc : isReleaseAccType acc)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (s t : State) (ret : PhysMemRetStatus)
    (h1 : PhysMemWrite ad n acc ti v s = .ok ret t) :
    ret = CreatePhysMemRetStatus .Fault_None ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) =
      [(some ad.vaddress.toNat, n, true)] ∧
    dataVATraceV2 (eventDelta s t) = [(some ad.vaddress.toNat, n, true)] := by
  have hG' : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address (Int.toNatChecked (↑(BitVec.length
        ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this]; exact hG
  have hU' : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address (Int.toNatChecked (↑(BitVec.length
        ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this]; exact hU
  have hPM : PhysMemWrite ad n acc ti v =
      (do
        let w__1 ← ConcurrencyInterfaceV1.sail_mem_write
          (write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v))
        pure (match w__1 with
          | Sail.Result.Ok _ => CreatePhysMemRetStatus Fault.Fault_None
          | Sail.Result.Err statuscode => CreatePhysMemRetStatus statuscode)) := by
    rw [PhysMemWrite.eq_def]; dsimp only
    split
    · next hc =>
      rw [Bool.and_eq_true] at hc
      exact absurd (hG'.symm.trans hc.2) Bool.false_ne_true
    · split
      · next hc => exact absurd (hU'.symm.trans hc) Bool.false_ne_true
      · rfl
  rw [hPM] at h1
  obtain ⟨w, u, o, h1'⟩ := bind_ok_elim h1
  obtain ⟨hv, rfl⟩ := pure_ok_elim h1'
  let req := write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v)
  let ev : Event := .memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value
    req.tag
  change (PreSail.sail_mem_write req : SailM _) s = .ok w t at o
  unfold PreSail.sail_mem_write at o
  have hval : req.value = some (Sail.BitVec.castWidth v) := rfl
  rw [hval] at o
  simp only [bind, EStateM.bind, PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet, PreSail.writeBytes, pure, EStateM.pure] at o
  rw [forM_writeByte_events] at o
  cases o
  cases hv
  have ha : (s.events.push ev).toList = s.events.toList ++ [ev] := by simp
  refine ⟨rfl, EventsPrefix.of_append ha, ?_⟩
  rw [eventDelta_of_append ha]
  change dataVATraceV3 [.memWrite ad.paddress.address.toNat n (some ad.vaddress.toNat)
      (AccessDescriptor_to_Access_kind acc) (some (Sail.BitVec.castWidth v)) none] = _ ∧
    dataVATraceV2 [.memWrite ad.paddress.address.toNat n (some ad.vaddress.toNat)
      (AccessDescriptor_to_Access_kind acc) (some (Sail.BitVec.castWidth v)) none] = _
  rw [IsaWitness.ReadKind.view]
  cases IsaWitness.ReadKind.nt acc <;> rcases acc with ⟨t⟩ <;>
    rcases hrelAcc with h | h <;> change t = _ at h <;> subst t <;> exact ⟨rfl,rfl⟩

end TypedMem
end IsaWitness.Std.Leak
