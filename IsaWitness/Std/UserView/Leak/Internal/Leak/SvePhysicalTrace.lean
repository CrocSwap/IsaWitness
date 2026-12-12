/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemHeadVA
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemHeadVA
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV3Compat
public import IsaWitness.Std.Kit.Translate.Internal.SveKinds
public section
namespace IsaWitness.Std.Leak.Sve

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxHeartbeats 1500000
open IsaWitness.Std.Leak.Rel2
theorem dataKind_readReq_explicit (acc : AccessDescriptor) (ti : Option TranslationInfo)
    (n : Nat) (va : BitVec 64) (pa : BitVec 56) (h : Translate.DataKind acc.acctype) :
    isExplicitV3 (read_request acc ti n va pa).access_kind = true := by
  rcases h with h | h | h <;> simp [read_request, AccessDescriptor_to_Access_kind, h, isExplicitV3]

theorem dataKind_writeReq_explicit (acc : AccessDescriptor) (ti : Option TranslationInfo)
    (n : Nat) (va : BitVec 64) (pa : BitVec 56) (v : BitVec (8 * n)) (h : Translate.DataKind acc.acctype) :
    isExplicitV3 (write_request acc ti n va pa v).access_kind = true := by
  rcases h with h | h | h <;> simp [write_request, AccessDescriptor_to_Access_kind, h, isExplicitV3]

theorem physMemRead_nonGic_head_va (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (hrelAcc : Translate.DataKind acc.acctype)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (s t : State) (ret : PhysMemRetStatus) (val : BitVec (8 * n))
    (h1 : PhysMemRead ad n acc ti s = .ok (ret, val) t) :
    ret = CreatePhysMemRetStatus .Fault_None ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some ad.vaddress.toNat, n, false)] := by
  have hG' : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this]; exact hG
  have hU' : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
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
    · next hc => exfalso; rw [Bool.and_eq_true] at hc; exact absurd (hG'.symm.trans hc.2) Bool.false_ne_true
    · split
      · next hc => exact absurd (hU'.symm.trans hc) Bool.false_ne_true
      · rfl
  rw [hPM] at h1
  obtain ⟨w, u, o, h1'⟩ := bind_ok_elim h1
  obtain ⟨_, rfl⟩ := pure_ok_elim h1'
  let req := read_request acc ti n ad.vaddress ad.paddress.address
  obtain ⟨hp1, _, hd1, _, _, _⟩ :=
    explicit_sail_mem_read_pair req (fun _ => False) s s t t w w (lowEq_refl s) o o
  have hexp := dataKind_readReq_explicit acc ti n ad.vaddress ad.paddress.address hrelAcc
  have hreq_va : req.va.map (·.toNat) = some ad.vaddress.toNat := by simp [req, read_request]
  have hret := (physMemRead_nonGic_pair ad n acc ti hG (fun _ => False) s s t t (ret, val) (ret, val) (lowEq_refl s) (by rw [hPM]; exact h1) (by rw [hPM]; exact h1)).1
  refine ⟨hret, hp1, ?_⟩
  rw [hd1]; simp only [dataVATraceV3, List.filterMap_cons, List.filterMap_nil, req, hexp, ↓reduceIte, hreq_va]

/-- Outside GIC and UART, `PhysMemWrite` with a data access type emits a single explicit
`.memWrite` at `some ad.vaddress.toNat`. -/
theorem physMemWrite_nonGic_head_va (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (v : BitVec (8 * n)) (hrelAcc : Translate.DataKind acc.acctype)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (s t : State) (ret : PhysMemRetStatus)
    (h1 : PhysMemWrite ad n acc ti v s = .ok ret t) :
    ret = CreatePhysMemRetStatus .Fault_None ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some ad.vaddress.toNat, n, true)] := by
  have hG' : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this]; exact hG
  have hU' : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this]; exact hU
  have hPM : PhysMemWrite ad n acc ti v =
      (do
        let w__0 ← ConcurrencyInterfaceV1.sail_mem_write
          (write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v))
        pure (match w__0 with
          | Sail.Result.Ok _ => CreatePhysMemRetStatus Fault.Fault_None
          | Sail.Result.Err statuscode => CreatePhysMemRetStatus statuscode)) := by
    unfold PhysMemWrite; dsimp only
    split
    · next hc => exfalso; rw [Bool.and_eq_true] at hc; exact absurd (hG'.symm.trans hc.2) Bool.false_ne_true
    · split
      · next hc => exact absurd (hU'.symm.trans hc) Bool.false_ne_true
      · rfl
  rw [hPM] at h1
  obtain ⟨w, u, o, h1'⟩ := bind_ok_elim h1
  obtain ⟨hret, rfl⟩ := pure_ok_elim h1'
  let req := write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v)
  have hr := Mem.Store.sailMemWrite_run req (Sail.BitVec.castWidth v) rfl s
  have h1o : (PreSail.sail_mem_write req : SailM _) s = .ok w t := o
  rw [hr] at h1o; cases h1o
  let ev : Event := .memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag
  have happ : ({ s with
      events := s.events.push ev,
      mem := (List.ofFn fun i : Fin n => (req.pa.toNat + i.val, (Sail.BitVec.castWidth v : BitVec (8 * n)).extractLsb' (8 * i.val) 8)).foldl
        (fun m p => m.insert p.1 p.2) s.mem } : State).events.toList = s.events.toList ++ [ev] := by simp
  have hexp := dataKind_writeReq_explicit acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v) hrelAcc
  have hreq_va : req.va.map (·.toNat) = some ad.vaddress.toNat := by simp [req, write_request]
  refine ⟨by simpa using hret, EventsPrefix.of_append happ, ?_⟩
  rw [eventDelta_of_append happ]; simp only [ev, dataVATraceV3, req, hexp, ↓reduceIte, hreq_va, List.filterMap_cons, List.filterMap_nil]

end IsaWitness.Std.Leak.Sve
end
