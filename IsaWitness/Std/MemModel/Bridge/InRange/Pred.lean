/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.InRange.Closure
public import IsaWitness.Std.MemModel.Bridge.ExecVal
public noncomputable section
/-!
# `InRangeLog`: every logged memory access lies below `2 ^ 64` (D2687)

`InRangeLog p`: `p` is `MemReify` and every event it logs satisfies `Thread.InRange`
(`ExecVal.lean`), from any state. Closed under the Sail constructs (`inRangeClosed`); the memory
leaves need `pa_size ≤ 56` and a size at most `2 ^ 63`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge

set_option autoImplicit false

namespace IsaWitness.Std.MemModel.Bridge.InRange

/-- Boolean form of `Thread.InRange` (the side condition at a memory leaf). -/
@[expose] def inRangeb : Sail.ConcurrencyInterfaceV1.Event → Bool
  | .memRead pa n _ _ _ => decide (pa + n ≤ 2^64)
  | .memWrite pa n _ _ _ _ => decide (pa + n ≤ 2^64)
  | _ => true

theorem inRange_of (e : Sail.ConcurrencyInterfaceV1.Event) (h : inRangeb e = true) : Thread.InRange e := by
  cases e <;> simp_all [inRangeb, Thread.InRange]

@[expose] def InRangeLog {α : Type} (p : M α) : Prop :=
  MemReify p ∧ ∀ s : St, ∀ e ∈ newEvents s (p s), Thread.InRange e

theorem InRangeLog.of_same {α : Type} (p : M α)
    (same : ∀ s : St, (finSt (p s)).events = s.events ∧ (finSt (p s)).mem = s.mem) : InRangeLog p := by
  refine ⟨MemReify.of_same p same, fun s e he => ?_⟩
  have h : newEvents s (p s) = [] := newEvents_of (d := []) (by rw [(same s).1, List.append_nil])
  rw [h] at he; cases he

theorem ir_pure {α : Type} (a : α) : InRangeLog (pure a : M α) := InRangeLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem ir_throw {α : Type} (e : Sail.Error ArmFull.exception) : InRangeLog (EStateM.throw e : M α) :=
  InRangeLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem ir_readReg {α : Type} (r : RegisterRef ArmFull.Regs α) : InRangeLog (readReg r : M α) :=
  InRangeLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem ir_writeReg {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α) :
    InRangeLog (writeReg r v : M PUnit) := InRangeLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem ir_occ (n : Nat) : InRangeLog (occLabel n : M ChoiceLabel) := InRangeLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem ir_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) :
    InRangeLog (PreSail.chooseAt q l : M q.reflect) := InRangeLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem ir_choose (q : Sail.Primitive) : InRangeLog (PreSail.choose q : M q.reflect) :=
  InRangeLog.of_same _ fun _ => ⟨rfl, rfl⟩

theorem ir_bind {α β : Type} (p : M α) (f : α → M β) (hp : InRangeLog p) (hf : ∀ a, InRangeLog (f a)) :
    InRangeLog (p >>= f) := by
  refine ⟨mr_bind p f hp.1 (fun a => (hf a).1), fun s e he => ?_⟩
  obtain ⟨d1, e1, _⟩ := hp.1 s
  have n1 : newEvents s (p s) = d1 := newEvents_of e1
  rcases hps : p s with ⟨a, t⟩ | ⟨x, t⟩
  · rw [hps] at e1 n1
    change t.events.toList = _ at e1
    obtain ⟨d2, e2, _⟩ := (hf a).1 t
    have n2 : newEvents t (f a t) = d2 := newEvents_of e2
    have n12 : newEvents s (f a t) = d1 ++ d2 :=
      newEvents_of (by rw [e2, e1, List.append_assoc])
    rw [bind_ok hps, n12] at he
    rcases List.mem_append.1 he with h | h
    · exact hp.2 s e (by rw [hps, n1]; exact h)
    · exact (hf a).2 t e (by rw [n2]; exact h)
  · rw [hps] at n1
    have n1' :
        newEvents s (.error x t : EStateM.Result (Sail.Error ArmFull.exception) St β) = d1 := n1
    rw [bind_err hps, n1'] at he
    exact hp.2 s e (by rw [hps, n1]; exact he)

theorem ir_tryCatch {α : Type} (p : M α) (g : Sail.Error ArmFull.exception → M α)
    (hp : InRangeLog p) (hg : ∀ x, InRangeLog (g x)) : InRangeLog (EStateM.tryCatch p g) := by
  refine ⟨mr_tryCatch p g hp.1 (fun x => (hg x).1), fun s e he => ?_⟩
  obtain ⟨d1, e1, _⟩ := hp.1 s
  have n1 : newEvents s (p s) = d1 := newEvents_of e1
  rcases hps : p s with ⟨a, t⟩ | ⟨x, t⟩
  · rw [hps] at n1
    rw [try_ok hps, n1] at he
    exact hp.2 s e (by rw [hps, n1]; exact he)
  · rw [hps] at e1 n1
    change t.events.toList = _ at e1
    obtain ⟨d2, e2, _⟩ := (hg x).1 t
    have n2 : newEvents t (g x t) = d2 := newEvents_of e2
    have n12 : newEvents s (g x t) = d1 ++ d2 :=
      newEvents_of (by rw [e2, e1, List.append_assoc])
    rw [try_err hps, n12] at he
    rcases List.mem_append.1 he with h | h
    · exact hp.2 s e (by rw [hps, n1]; exact h)
    · exact (hg x).2 t e (by rw [n2]; exact h)

theorem ir_log_prop (e : Sail.ConcurrencyInterfaceV1.Event) (solo : soloEvent e = true) (h : Thread.InRange e) :
    InRangeLog (PreSail.logEvent e : M Unit) := by
  refine ⟨mr_log e solo, fun s e' he => ?_⟩
  have n : newEvents s ((PreSail.logEvent e : M Unit) s) = [e] :=
    newEvents_of (by simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, finSt])
  rw [n] at he
  simp only [List.mem_singleton] at he
  subst he; exact h

theorem ir_log (e : Sail.ConcurrencyInterfaceV1.Event) (h : (soloEvent e && inRangeb e) = true) :
    InRangeLog (PreSail.logEvent e : M Unit) := by
  simp only [Bool.and_eq_true] at h
  exact ir_log_prop e h.1 (inRange_of e h.2)

theorem ir_readBytes (size addr : Nat) : InRangeLog (PreSail.readBytes size addr : M _) := by
  apply InRangeLog.of_same
  intro s
  rcases PreSail.readBytes_state (ue := ArmFull.exception) size addr s with ⟨_, hit⟩ | ⟨_, miss⟩
  · rw [hit]; exact ⟨rfl, rfl⟩
  · rw [miss]; exact ⟨rfl, rfl⟩

theorem bound_of {pa_size n : Nat} (x : BitVec pa_size)
    (h : (Nat.ble pa_size 56 && Nat.ble n (2^63)) = true) : x.toNat + n ≤ 2^64 := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  have h1 : x.toNat < 2^pa_size := x.isLt
  have h2 : 2^pa_size ≤ 2^56 := Nat.pow_le_pow_right (by decide) h.1
  have h3 : (2:Nat)^56 + 2^63 ≤ 2^64 := by decide
  have h4 := h.2
  omega

theorem ir_memRead {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (h : (Nat.ble pa_size 56 && Nat.ble n (2^63)) = true) :
    InRangeLog (PreSail.sail_mem_read req : M _) := by
  unfold PreSail.sail_mem_read
  exact ir_bind _ _ (ir_log_prop _ rfl (bound_of req.pa h)) fun _ =>
    ir_bind _ _ (ir_readBytes _ _) fun _ => ir_pure _

theorem ir_memWrite {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (h : (Nat.ble pa_size 56 && Nat.ble n (2^63)) = true) :
    InRangeLog (PreSail.sail_mem_write req : M _) := by
  refine ⟨mr_memWrite req, fun s e he => ?_⟩
  have hev : (finSt ((PreSail.sail_mem_write req : M _) s)).events.toList =
      s.events.toList ++ [.memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind
        req.value req.tag] := by
    unfold PreSail.sail_mem_write
    cases hv : req.value with
    | none =>
      simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, bind,
        EStateM.bind, pure, EStateM.pure, finSt]
    | some v =>
      simp only [PreSail.logEvent, PreSail.writeBytes, modify, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, bind, EStateM.bind]
      rw [forM_insert]
      simp [pure, EStateM.pure, finSt]
  rw [newEvents_of hev] at he
  simp only [List.mem_singleton] at he
  subst he; exact bound_of req.pa h

theorem ir_assert_bind {β : Type} (c : Bool) (msg : String) (k : Unit → M β)
    (hk : c = true → InRangeLog (k ())) : InRangeLog (ArmFull.assert c msg >>= k) := by
  cases c with
  | false => apply InRangeLog.of_same; intro s; exact ⟨rfl, rfl⟩
  | true =>
    have e : (ArmFull.assert true msg >>= k) = k () := by funext s; rfl
    rw [e]; exact hk rfl

theorem ir_assert_bindE {ε β : Type} (c : Bool) (msg : String) (f : Unit → ExceptT ε M β)
    (hf : c = true → InRangeLog (f ()).run) :
    InRangeLog (((monadLift (ArmFull.assert c msg : M Unit) : ExceptT ε M Unit) >>= f).run) := by
  cases c with
  | false => apply InRangeLog.of_same; intro s; exact ⟨rfl, rfl⟩
  | true =>
    have e : (((monadLift (ArmFull.assert true msg : M Unit) : ExceptT ε M Unit) >>= f).run) =
        (f ()).run := by funext s; rfl
    rw [e]; exact hf rfl

theorem inRangeClosed : ClosedNoMem @InRangeLog (fun e => (soloEvent e && inRangeb e) = true) where
  pure := ir_pure
  bind := ir_bind
  throw := ir_throw
  readReg := ir_readReg
  writeReg := ir_writeReg
  logEvent := ir_log
  occLabel := ir_occ
  chooseAt := ir_chooseAt
  choose := ir_choose
  tryCatch := ir_tryCatch



end IsaWitness.Std.MemModel.Bridge.InRange
