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
theorem dataKind_readReq_explicit (acc : AccessDescriptor) (ti : Option TranslationInfo)
    (n : Nat) (va : BitVec 64) (pa : BitVec 56) (h : isReleaseAccType acc) :
    isExplicitV3 (read_request acc ti n va pa).access_kind = true := by
  change isExplicitV3 (AccessDescriptor_to_Access_kind acc) = true
  rw [IsaWitness.ReadKind.view]
  cases IsaWitness.ReadKind.nt acc <;> rcases acc with ⟨t⟩ <;>
    rcases h with h | h <;> change t = _ at h <;> subst t <;> rfl

theorem physMemRead_nonGic_head_va (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (hrelAcc : isReleaseAccType acc)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (s t : State) (ret : PhysMemRetStatus) (val : BitVec (8 * n))
    (h1 : PhysMemRead ad n acc ti s = .ok (ret, val) t) :
    ret = CreatePhysMemRetStatus .Fault_None ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) =
      [(some ad.vaddress.toNat, n, false)] ∧
    dataVATraceV2 (eventDelta s t) = [(some ad.vaddress.toNat, n, false)] := by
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
  have hPM : PhysMemRead ad n acc ti =
      (do
        let w__1 ← ConcurrencyInterfaceV1.sail_mem_read
          (read_request acc ti n ad.vaddress ad.paddress.address)
        pure (match w__1 with
          | Sail.Result.Ok (value, _) => (CreatePhysMemRetStatus Fault.Fault_None, value)
          | Sail.Result.Err statuscode =>
            (CreatePhysMemRetStatus statuscode,
              BitVec.castWidth (BitVec.zero (Int.toNatChecked (8 * ↑n)))))) := by
    rw [PhysMemRead.eq_def]; dsimp only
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
  let req := read_request acc ti n ad.vaddress ad.paddress.address
  let ev : Event := .memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag
  let u : State := {s with events := s.events.push ev}
  change (PreSail.sail_mem_read req : SailM _) s = .ok w t at o
  rw [PreSail.sail_mem_read_eq] at o
  obtain ⟨_, z, log, o⟩ := bind_ok_elim o
  rw [PreSail.logEvent_apply] at log
  cases log
  obtain ⟨b, z, rb, ok⟩ := bind_ok_elim o
  obtain ⟨rfl, rfl⟩ := pure_ok_elim ok
  have eq : t = u := by
    rcases PreSail.readBytes_state (ue := exception) n req.pa.toNat u with ⟨v, h⟩ | ⟨e, h⟩
    · change (PreSail.readBytes n req.pa.toNat : SailM _) u = .ok b t at rb
      rw [h] at rb
      exact (EStateM.Result.ok.inj rb).2.symm
    · change (PreSail.readBytes n req.pa.toNat : SailM _) u = .ok b t at rb
      rw [h] at rb
      cases rb <;> rfl
  subst t
  cases hv
  have ha : u.events.toList = s.events.toList ++ [ev] := by simp [u]
  refine ⟨rfl, EventsPrefix.of_append ha, ?_⟩
  rw [eventDelta_of_append ha]
  change dataVATraceV3 [.memRead ad.paddress.address.toNat n (some ad.vaddress.toNat)
      (AccessDescriptor_to_Access_kind acc) false] = _ ∧
    dataVATraceV2 [.memRead ad.paddress.address.toNat n (some ad.vaddress.toNat)
      (AccessDescriptor_to_Access_kind acc) false] = _
  rw [IsaWitness.ReadKind.view]
  cases IsaWitness.ReadKind.nt acc <;> rcases acc with ⟨t⟩ <;>
    rcases hrelAcc with h | h <;> change t = _ at h <;> subst t <;> exact ⟨rfl,rfl⟩

end TypedMem

end IsaWitness.Std.Leak
