/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.InRange.Closure
public import IsaWitness.Std.MemModel.Bridge.ExecVal
public noncomputable section
/-!
# `CoveredLog`: every valued write a run logs is classified, a translation-table write, or an SPE/NV2 write (D2695)

`CovOrTTW e`: `e` is not a valued memory write, or its access kind is classified by `armCls`
(`ExecVal.Covered armCls e`), or it is an `AK_ttw` write, or an SPE/NV2 write (`sepKind`; those
two paths are excluded by separate hypotheses). `CoveredLog p`: `p` is `MemReify` and
every event it logs, from any state, satisfies it. Closed under the Sail constructs
(`coveredClosed`, over `InRange.ClosedNoMem`); a memory write leaf needs its kind's condition.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.InRange (ClosedNoMem)

set_option autoImplicit false

namespace IsaWitness.Std.MemModel.Bridge.Covered

/-- The access kinds of the two write paths that are excluded separately, not by classification:
SPE profiling-buffer writes (excluded under the signed debug-off premise, D2694) and NV2
register-memory writes (D2695 decision). -/
@[expose] def sepKind : Sail.ConcurrencyInterfaceV1.Access_kind ArmFull.arm_acc_type → Bool
  | .AK_arch (.SAcc_SPE _) | .AK_arch (.SAcc_NV2 _) => true
  | _ => false

/-- Boolean form of `CovOrTTW` (the side condition at a write leaf). -/
@[expose] def covb : Sail.ConcurrencyInterfaceV1.Event → Bool
  | .memWrite _ _ _ kd (some _) _ =>
    (Thread.armCls kd).isSome || (match kd with | .AK_ttw _ => true | _ => false) || sepKind kd
  | _ => true

/-- A logged event is no valued write, or a write that `armCls` classifies, or a translation-table
write, or an SPE or NV2 write (`sepKind`, excluded separately). -/
@[expose] def CovOrTTW (e : Sail.ConcurrencyInterfaceV1.Event) : Prop := covb e = true

@[expose] def CoveredLog {α : Type} (p : M α) : Prop :=
  MemReify p ∧ ∀ s : St, ∀ e ∈ newEvents s (p s), CovOrTTW e

theorem CoveredLog.of_same {α : Type} (p : M α)
    (same : ∀ s : St, (finSt (p s)).events = s.events ∧ (finSt (p s)).mem = s.mem) : CoveredLog p := by
  refine ⟨MemReify.of_same p same, fun s e he => ?_⟩
  have h : newEvents s (p s) = [] := newEvents_of (d := []) (by rw [(same s).1, List.append_nil])
  rw [h] at he; cases he

theorem cv_pure {α : Type} (a : α) : CoveredLog (pure a : M α) := CoveredLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem cv_throw {α : Type} (e : Sail.Error ArmFull.exception) : CoveredLog (EStateM.throw e : M α) :=
  CoveredLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem cv_readReg {α : Type} (r : RegisterRef ArmFull.Regs α) : CoveredLog (readReg r : M α) :=
  CoveredLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem cv_writeReg {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α) :
    CoveredLog (writeReg r v : M PUnit) := CoveredLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem cv_occ (n : Nat) : CoveredLog (occLabel n : M ChoiceLabel) := CoveredLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem cv_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) :
    CoveredLog (PreSail.chooseAt q l : M q.reflect) := CoveredLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem cv_choose (q : Sail.Primitive) : CoveredLog (PreSail.choose q : M q.reflect) :=
  CoveredLog.of_same _ fun _ => ⟨rfl, rfl⟩

theorem cv_bind {α β : Type} (p : M α) (f : α → M β) (hp : CoveredLog p) (hf : ∀ a, CoveredLog (f a)) :
    CoveredLog (p >>= f) := by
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

theorem cv_tryCatch {α : Type} (p : M α) (g : Sail.Error ArmFull.exception → M α)
    (hp : CoveredLog p) (hg : ∀ x, CoveredLog (g x)) : CoveredLog (EStateM.tryCatch p g) := by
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

theorem cv_log_prop (e : Sail.ConcurrencyInterfaceV1.Event) (solo : soloEvent e = true) (h : CovOrTTW e) :
    CoveredLog (PreSail.logEvent e : M Unit) := by
  refine ⟨mr_log e solo, fun s e' he => ?_⟩
  have n : newEvents s ((PreSail.logEvent e : M Unit) s) = [e] :=
    newEvents_of (by simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, finSt])
  rw [n] at he
  simp only [List.mem_singleton] at he
  subst he; exact h

theorem cv_log (e : Sail.ConcurrencyInterfaceV1.Event) (h : (soloEvent e && covb e) = true) :
    CoveredLog (PreSail.logEvent e : M Unit) := by
  simp only [Bool.and_eq_true] at h
  exact cv_log_prop e h.1 (id h.2)

theorem cv_readBytes (size addr : Nat) : CoveredLog (PreSail.readBytes size addr : M _) := by
  apply CoveredLog.of_same
  intro s
  rcases PreSail.readBytes_state (ue := ArmFull.exception) size addr s with ⟨_, hit⟩ | ⟨_, miss⟩
  · rw [hit]; exact ⟨rfl, rfl⟩
  · rw [miss]; exact ⟨rfl, rfl⟩

theorem cv_memRead {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    CoveredLog (PreSail.sail_mem_read req : M _) := by
  unfold PreSail.sail_mem_read
  exact cv_bind _ _ (cv_log_prop _ rfl rfl) fun _ =>
    cv_bind _ _ (cv_readBytes _ _) fun _ => cv_pure _

theorem cv_memWrite {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (h : covb (.memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value
      req.tag) = true) :
    CoveredLog (PreSail.sail_mem_write req : M _) := by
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
  subst he; exact h

theorem cv_assert_bind {β : Type} (c : Bool) (msg : String) (k : Unit → M β)
    (hk : c = true → CoveredLog (k ())) : CoveredLog (ArmFull.assert c msg >>= k) := by
  cases c with
  | false => apply CoveredLog.of_same; intro s; exact ⟨rfl, rfl⟩
  | true =>
    have e : (ArmFull.assert true msg >>= k) = k () := by funext s; rfl
    rw [e]; exact hk rfl

theorem cv_assert_bindE {ε β : Type} (c : Bool) (msg : String) (f : Unit → ExceptT ε M β)
    (hf : c = true → CoveredLog (f ()).run) :
    CoveredLog (((monadLift (ArmFull.assert c msg : M Unit) : ExceptT ε M Unit) >>= f).run) := by
  cases c with
  | false => apply CoveredLog.of_same; intro s; exact ⟨rfl, rfl⟩
  | true =>
    have e : (((monadLift (ArmFull.assert true msg : M Unit) : ExceptT ε M Unit) >>= f).run) =
        (f ()).run := by funext s; rfl
    rw [e]; exact hf rfl

theorem coveredClosed : ClosedNoMem @CoveredLog (fun e => (soloEvent e && covb e) = true) where
  pure := cv_pure
  bind := cv_bind
  throw := cv_throw
  readReg := cv_readReg
  writeReg := cv_writeReg
  logEvent := cv_log
  occLabel := cv_occ
  chooseAt := cv_chooseAt
  choose := cv_choose
  tryCatch := cv_tryCatch



end IsaWitness.Std.MemModel.Bridge.Covered
