/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.InRange.Closure
public import IsaWitness.Std.MemModel.Bridge.Covered.Post
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Disjoint

public noncomputable section
/-!
# D2702 1c(i): Every valued `AK_ttw` write has a matching `AK_ttw` read in the same log or targets `GIC_BASE`

`TTWWriteReadOrGIC log`: every valued `AK_ttw` write in `log` either has a matching `AK_ttw` read
at the exact same `(pa, n)` in `log`, or targets the `GIC_BASE` MMIO page (where Sail's
`PhysMemRead` intercepts `size ≥ 4` while `PhysMemWrite` intercepts only `size == 4`).
`TTWWriteReadLog p`: `p` is `MemReify` and every run logs `TTWWriteReadOrGIC`.
Closed under all Sail constructs (`ttwWriteReadClosed`), with one hand lemma on
`AArch64_MemSwapTableDesc` (`memSwapTableDesc_ttwWriteRead`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.InRange (ClosedNoMem)
open IsaWitness.Std.MemModel.Bridge.Covered (Post PostE)

set_option autoImplicit false

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj

/-- Every valued `AK_ttw` write in `log` has a matching `AK_ttw` read at `(pa, n)` in `log`. -/
@[expose] def TTWWriteRead (log : List Sail.ConcurrencyInterfaceV1.Event) : Prop :=
  ∀ e ∈ log, match e with
    | .memWrite pa n _ (.AK_ttw _) (some _) _ =>
      ∃ va' tag', Sail.ConcurrencyInterfaceV1.Event.memRead pa n va' (.AK_ttw ()) tag' ∈ log
    | _ => True

/-- Every valued `AK_ttw` write in `log` either has a matching `AK_ttw` read at `(pa, n)` in `log`
or lies in the `GIC_BASE` 64 KiB MMIO page. -/
@[expose] def TTWWriteReadOrGIC (log : List Sail.ConcurrencyInterfaceV1.Event) : Prop :=
  ∀ e ∈ log, match e with
    | .memWrite pa n _ (.AK_ttw _) (some _) _ =>
      (∃ va' tag', Sail.ConcurrencyInterfaceV1.Event.memRead pa n va' (.AK_ttw ()) tag' ∈ log) ∨
      pa >>> 16 = GIC_BASE.toNat
    | _ => True

theorem ttwWriteRead_of_noGIC {log : List Sail.ConcurrencyInterfaceV1.Event}
    (h : TTWWriteReadOrGIC log)
    (hnoGIC : ∀ pa n va v tag,
      Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va (.AK_ttw ()) (some v) tag ∈ log →
      pa >>> 16 ≠ GIC_BASE.toNat) :
    TTWWriteRead log := by
  intro e he
  have h1 := h e he
  cases e with
  | memWrite pa n va kd v tag =>
    cases kd with
    | AK_ttw u =>
      cases v with
      | none => trivial
      | some v' =>
        rcases h1 with hread | hgic
        · exact hread
        · exact absurd hgic (hnoGIC pa n va v' tag he)
    | _ => trivial
  | _ => trivial

/-- Bridge from `TTWWriteRead` to `TTWWritesInWalk` (consumed by `coveredTTW_of_walkDisj`). -/
theorem ttwWritesInWalk_of_ttwWriteRead {s : St}
    {log : List Sail.ConcurrencyInterfaceV1.Event}
    (h : TTWWriteRead log)
    (hreads : ∀ pa n va tag,
      Sail.ConcurrencyInterfaceV1.Event.memRead pa n va (.AK_ttw ()) tag ∈ log →
      ∀ a, pa ≤ a → a < pa + n → IsWalkByte s a) :
    TTWWritesInWalk s log := by
  intro e he
  have h1 := h e he
  cases e with
  | memWrite pa n va kd v tag =>
    cases kd with
    | AK_ttw u =>
      cases v with
      | none => trivial
      | some v' =>
        obtain ⟨va', tag', hmem⟩ := h1
        exact hreads pa n va' tag' hmem
    | _ => trivial
  | _ => trivial

theorem ttwWriteReadOrGIC_append {d1 d2 : List Sail.ConcurrencyInterfaceV1.Event}
    (h1 : TTWWriteReadOrGIC d1) (h2 : TTWWriteReadOrGIC d2) :
    TTWWriteReadOrGIC (d1 ++ d2) := by
  intro e he
  rcases List.mem_append.1 he with he1 | he2
  · have h := h1 e he1
    cases e with
    | memWrite pa n va kd v tag =>
      cases kd with
      | AK_ttw u =>
        cases v with
        | none => trivial
        | some v' =>
          rcases h with ⟨va', tag', hm⟩ | hgic
          · exact Or.inl ⟨va', tag', List.mem_append_left d2 hm⟩
          · exact Or.inr hgic
      | _ => trivial
    | _ => trivial
  · have h := h2 e he2
    cases e with
    | memWrite pa n va kd v tag =>
      cases kd with
      | AK_ttw u =>
        cases v with
        | none => trivial
        | some v' =>
          rcases h with ⟨va', tag', hm⟩ | hgic
          · exact Or.inl ⟨va', tag', List.mem_append_right d1 hm⟩
          · exact Or.inr hgic
      | _ => trivial
    | _ => trivial

/-! ## Side-condition booleans and `TTWWriteReadLog` closure -/

/-- `true` for every event except a valued `AK_ttw` write. -/
@[expose] def nonTTWWriteb : Sail.ConcurrencyInterfaceV1.Event → Bool
  | .memWrite _ _ _ (.AK_ttw _) (some _) _ => false
  | _ => true

/-- `true` for any access descriptor whose `acctype` is not `AccessType_TTW`. -/
@[expose] def nonTTWDescb (d : ArmFull.AccessDescriptor) : Bool :=
  d.acctype != .AccessType_TTW

/-- `true` for any `AccessType` other than `AccessType_TTW`. -/
@[expose] def nonTTWT (t : ArmFull.AccessType) : Bool :=
  t != .AccessType_TTW

theorem nonTTWDescb_of_acctype (d : ArmFull.AccessDescriptor) (t : ArmFull.AccessType)
    (heq : d.acctype = t) (ht : nonTTWT t = true) : nonTTWDescb d = true := by
  unfold nonTTWDescb; rw [heq]; exact ht

theorem nonTTWDescb_of_acctype_eq (d1 d2 : ArmFull.AccessDescriptor)
    (heq : d1.acctype = d2.acctype) (h2 : nonTTWDescb d2 = true) : nonTTWDescb d1 = true := by
  unfold nonTTWDescb at h2 ⊢; rw [heq]; exact h2

theorem nonTTWWriteb_of_nonTTWDescb (d : ArmFull.AccessDescriptor) (pa n : Nat)
    (va : Option Nat) (v : Option (BitVec (8 * n))) (tg : Option Bool)
    (h : nonTTWDescb d = true) :
    nonTTWWriteb (.memWrite pa n va (AccessDescriptor_to_Access_kind d) v tg) = true := by
  unfold nonTTWDescb at h
  cases v with
  | none => cases AccessDescriptor_to_Access_kind d <;> rfl
  | some v' =>
    unfold nonTTWWriteb AccessDescriptor_to_Access_kind
    cases ht : d.acctype <;> simp [ht] at h ⊢
    · cases h
    all_goals (repeat split) <;> rfl

@[expose] def TTWWriteReadLog {α : Type} (p : M α) : Prop :=
  MemReify p ∧ ∀ s : St, TTWWriteReadOrGIC (newEvents s (p s))

theorem TTWWriteReadLog.of_same {α : Type} (p : M α)
    (same : ∀ s : St, (finSt (p s)).events = s.events ∧ (finSt (p s)).mem = s.mem) :
    TTWWriteReadLog p := by
  refine ⟨MemReify.of_same p same, fun s e he => ?_⟩
  have h : newEvents s (p s) = [] := newEvents_of (d := []) (by rw [(same s).1, List.append_nil])
  rw [h] at he; cases he

theorem wr_pure {α : Type} (a : α) : TTWWriteReadLog (pure a : M α) :=
  TTWWriteReadLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem wr_throw {α : Type} (e : Sail.Error ArmFull.exception) :
    TTWWriteReadLog (EStateM.throw e : M α) :=
  TTWWriteReadLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem wr_readReg {α : Type} (r : RegisterRef ArmFull.Regs α) :
    TTWWriteReadLog (readReg r : M α) :=
  TTWWriteReadLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem wr_writeReg {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α) :
    TTWWriteReadLog (writeReg r v : M PUnit) :=
  TTWWriteReadLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem wr_occ (n : Nat) : TTWWriteReadLog (occLabel n : M ChoiceLabel) :=
  TTWWriteReadLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem wr_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) :
    TTWWriteReadLog (PreSail.chooseAt q l : M q.reflect) :=
  TTWWriteReadLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem wr_choose (q : Sail.Primitive) : TTWWriteReadLog (PreSail.choose q : M q.reflect) :=
  TTWWriteReadLog.of_same _ fun _ => ⟨rfl, rfl⟩

theorem wr_bind {α β : Type} (p : M α) (f : α → M β)
    (hp : TTWWriteReadLog p) (hf : ∀ a, TTWWriteReadLog (f a)) :
    TTWWriteReadLog (p >>= f) := by
  refine ⟨mr_bind p f hp.1 (fun a => (hf a).1), fun s => ?_⟩
  obtain ⟨d1, e1, _⟩ := hp.1 s
  have n1 : newEvents s (p s) = d1 := newEvents_of e1
  rcases hps : p s with ⟨a, t⟩ | ⟨x, t⟩
  · rw [hps] at e1 n1
    change t.events.toList = _ at e1
    obtain ⟨d2, e2, _⟩ := (hf a).1 t
    have n2 : newEvents t (f a t) = d2 := newEvents_of e2
    have n12 : newEvents s (f a t) = d1 ++ d2 :=
      newEvents_of (by rw [e2, e1, List.append_assoc])
    rw [bind_ok hps, n12]
    exact ttwWriteReadOrGIC_append (by rw [← n1, ← hps]; exact hp.2 s)
      (by rw [← n2]; exact (hf a).2 t)
  · rw [hps] at n1
    have n1' :
        newEvents s (.error x t : EStateM.Result (Sail.Error ArmFull.exception) St β) = d1 := n1
    rw [bind_err hps, n1', ← n1, ← hps]
    exact hp.2 s

theorem wr_tryCatch {α : Type} (p : M α) (g : Sail.Error ArmFull.exception → M α)
    (hp : TTWWriteReadLog p) (hg : ∀ x, TTWWriteReadLog (g x)) :
    TTWWriteReadLog (EStateM.tryCatch p g) := by
  refine ⟨mr_tryCatch p g hp.1 (fun x => (hg x).1), fun s => ?_⟩
  obtain ⟨d1, e1, _⟩ := hp.1 s
  have n1 : newEvents s (p s) = d1 := newEvents_of e1
  rcases hps : p s with ⟨a, t⟩ | ⟨x, t⟩
  · rw [hps] at n1
    rw [try_ok hps, ← hps]
    exact hp.2 s
  · rw [hps] at e1 n1
    change t.events.toList = _ at e1
    obtain ⟨d2, e2, _⟩ := (hg x).1 t
    have n2 : newEvents t (g x t) = d2 := newEvents_of e2
    have n12 : newEvents s (g x t) = d1 ++ d2 :=
      newEvents_of (by rw [e2, e1, List.append_assoc])
    rw [try_err hps, n12]
    exact ttwWriteReadOrGIC_append (by rw [← n1, ← hps]; exact hp.2 s)
      (by rw [← n2]; exact (hg x).2 t)

private theorem ttwWriteReadOrGIC_singleton {e : Sail.ConcurrencyInterfaceV1.Event}
    (h : nonTTWWriteb e = true) : TTWWriteReadOrGIC [e] := by
  intro e' he'
  simp only [List.mem_singleton] at he'
  subst he'
  cases e' with
  | memWrite pa n va kd v tag =>
    cases kd with
    | AK_ttw u =>
      cases v with
      | none => trivial
      | some v' => simp [nonTTWWriteb] at h
    | _ => trivial
  | _ => trivial

theorem wr_log_prop (e : Sail.ConcurrencyInterfaceV1.Event) (hs : soloEvent e = true)
    (h : nonTTWWriteb e = true) : TTWWriteReadLog (PreSail.logEvent e : M Unit) := by
  refine ⟨mr_log e hs, fun s => ?_⟩
  have n : newEvents s ((PreSail.logEvent e : M Unit) s) = [e] :=
    newEvents_of (by simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, finSt])
  rw [n]
  exact ttwWriteReadOrGIC_singleton h

theorem wr_log (e : Sail.ConcurrencyInterfaceV1.Event) (h : (soloEvent e && nonTTWWriteb e) = true) :
    TTWWriteReadLog (PreSail.logEvent e : M Unit) := by
  simp only [Bool.and_eq_true] at h
  exact wr_log_prop e h.1 h.2

theorem wr_readBytes (size addr : Nat) : TTWWriteReadLog (PreSail.readBytes size addr : M _) := by
  apply TTWWriteReadLog.of_same
  intro s
  rcases PreSail.readBytes_state (ue := ArmFull.exception) size addr s with ⟨_, hit⟩ | ⟨_, miss⟩
  · rw [hit]; exact ⟨rfl, rfl⟩
  · rw [miss]; exact ⟨rfl, rfl⟩

theorem wr_memRead {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    TTWWriteReadLog (PreSail.sail_mem_read req : M _) := by
  unfold PreSail.sail_mem_read
  exact wr_bind _ _ (wr_log_prop _ rfl rfl) fun _ =>
    wr_bind _ _ (wr_readBytes _ _) fun _ => wr_pure _

theorem wr_memWrite {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (h : nonTTWWriteb (.memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value
      req.tag) = true) :
    TTWWriteReadLog (PreSail.sail_mem_write req : M _) := by
  refine ⟨mr_memWrite req, fun s => ?_⟩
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
  rw [newEvents_of hev]
  exact ttwWriteReadOrGIC_singleton h

theorem wr_assert_bind {β : Type} (c : Bool) (msg : String) (k : Unit → M β)
    (hk : c = true → TTWWriteReadLog (k ())) : TTWWriteReadLog (ArmFull.assert c msg >>= k) := by
  cases c with
  | false => apply TTWWriteReadLog.of_same; intro s; exact ⟨rfl, rfl⟩
  | true =>
    have e : (ArmFull.assert true msg >>= k) = k () := by funext s; rfl
    rw [e]; exact hk rfl

theorem wr_assert_bindE {ε β : Type} (c : Bool) (msg : String) (f : Unit → ExceptT ε M β)
    (hf : c = true → TTWWriteReadLog (f ()).run) :
    TTWWriteReadLog (((monadLift (ArmFull.assert c msg : M Unit) : ExceptT ε M Unit) >>= f).run) := by
  cases c with
  | false => apply TTWWriteReadLog.of_same; intro s; exact ⟨rfl, rfl⟩
  | true =>
    have e : (((monadLift (ArmFull.assert true msg : M Unit) : ExceptT ε M Unit) >>= f).run) =
        (f ()).run := by funext s; rfl
    rw [e]; exact hf rfl

theorem wr_bind_post {α β : Type} (p : M α) (k : α → M β) (Q : α → Prop)
    (hpost : Post p Q) (hp : TTWWriteReadLog p) (hk : ∀ a, Q a → TTWWriteReadLog (k a)) :
    TTWWriteReadLog (p >>= k) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · obtain ⟨d1, e1, m1⟩ := hp.1 s
    rcases hps : p s with ⟨a, t⟩ | ⟨x, t⟩
    · rw [hps] at e1 m1
      change t.events.toList = _ at e1
      change t.mem = _ at m1
      obtain ⟨d2, e2, m2⟩ := (hk a (hpost s a t hps)).1 t
      rw [bind_ok hps]
      exact ⟨d1 ++ d2, by rw [e2, e1, List.append_assoc], by rw [m2, m1]; exact (List.foldl_append ..).symm⟩
    · rw [bind_err hps]; rw [hps] at e1 m1; exact ⟨d1, e1, m1⟩
  · obtain ⟨d1, e1, _⟩ := hp.1 s
    have n1 : newEvents s (p s) = d1 := newEvents_of e1
    rcases hps : p s with ⟨a, t⟩ | ⟨x, t⟩
    · rw [hps] at e1 n1
      change t.events.toList = _ at e1
      obtain ⟨d2, e2, _⟩ := (hk a (hpost s a t hps)).1 t
      have n2 : newEvents t (k a t) = d2 := newEvents_of e2
      have n12 : newEvents s (k a t) = d1 ++ d2 :=
        newEvents_of (by rw [e2, e1, List.append_assoc])
      rw [bind_ok hps, n12]
      exact ttwWriteReadOrGIC_append (by rw [← n1, ← hps]; exact hp.2 s)
        (by rw [← n2]; exact (hk a (hpost s a t hps)).2 t)
    · rw [hps] at n1
      have n1' :
          newEvents s (.error x t : EStateM.Result (Sail.Error ArmFull.exception) St β) = d1 := n1
      rw [bind_err hps, n1', ← n1, ← hps]
      exact hp.2 s

theorem wr_bind_postE {ε α β : Type} (p : M α) (f : α → ExceptT ε M β) (Q : α → Prop)
    (hpost : Post p Q) (hp : TTWWriteReadLog p) (hf : ∀ a, Q a → TTWWriteReadLog (f a).run) :
    TTWWriteReadLog ((liftM p : ExceptT ε M α) >>= f).run := by
  have e : ((liftM p : ExceptT ε M α) >>= f).run = (p >>= fun a => (f a).run) := by
    funext s
    show (ExceptT.bind (ExceptT.lift p) f).run s = _
    simp only [ExceptT.bind, ExceptT.lift, ExceptT.run, ExceptT.mk, ExceptT.bindCont,
      Bind.bind, EStateM.bind, Functor.map, EStateM.map]
    cases p s <;> rfl
  rw [e]
  exact wr_bind_post p (fun a => (f a).run) Q hpost hp hf

theorem wr_bind_postEE {ε α β : Type} (p : ExceptT ε M α) (f : α → ExceptT ε M β) (Q : α → Prop)
    (hpost : PostE p Q) (hp : TTWWriteReadLog p.run) (hf : ∀ a, Q a → TTWWriteReadLog (f a).run) :
    TTWWriteReadLog (p >>= f).run := by
  have e : (p >>= f).run = (p.run >>= fun r => match r with | .ok a => (f a).run | .error x => pure (.error x)) := by
    funext s
    show (ExceptT.bind p f).run s = _
    simp only [ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, Bind.bind, EStateM.bind]
    cases p.run s with
    | error _ _ => rfl
    | ok r _ => cases r <;> rfl
  rw [e]
  refine wr_bind_post p.run _ _ hpost hp fun r hr => ?_
  cases r with
  | error x => exact wr_pure _
  | ok a => exact hf a hr

theorem ttwWriteReadClosed : ClosedNoMem @TTWWriteReadLog (fun e => (soloEvent e && nonTTWWriteb e) = true) where
  pure := wr_pure
  bind := wr_bind
  throw := wr_throw
  readReg := wr_readReg
  writeReg := wr_writeReg
  logEvent := wr_log
  occLabel := wr_occ
  chooseAt := wr_chooseAt
  choose := wr_choose
  tryCatch := wr_tryCatch

/-! ## The one hand lemma: `AArch64_MemSwapTableDesc` -/

private theorem memWrite_events {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) (s : St) :
    newEvents s ((PreSail.sail_mem_write req : M _) s) =
      [.memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag] := by
  apply newEvents_of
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

private theorem memRead_events {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) (s : St) :
    newEvents s ((PreSail.sail_mem_read req : M _) s) =
      [.memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag] := by
  apply newEvents_of
  unfold PreSail.sail_mem_read
  simp only [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    bind, EStateM.bind, pure, EStateM.pure]
  rcases PreSail.readBytes_state (ue := ArmFull.exception) n req.pa.toNat
    { s with events := s.events.push (.memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag) } with
    ⟨_, hit⟩ | ⟨_, miss⟩
  · rw [hit]; simp [finSt]
  · rw [miss]; simp [finSt]

private theorem gic_check_iff_page (pa : BitVec 56) :
    ((Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb pa
          (Sail.Int.toNatChecked (((Sail.BitVec.length pa) -i 1))) 16)) ==
        (Sail.BitVec.castWidth (m := 40) (ZeroExtend1
          (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) GIC_BASE))) = true ↔
    pa.toNat >>> 16 = GIC_BASE.toNat := by
  have h1 : pa.toNat < 2 ^ 56 := pa.isLt
  have h2 : pa.toNat >>> 16 < 2 ^ 40 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have h3 : GIC_BASE.toNat < 2 ^ 40 := by decide
  constructor
  · intro h
    simp only [beq_iff_eq] at h
    have hto := congrArg BitVec.toNat h
    change (pa.toNat >>> 16) % 2 ^ 40 = GIC_BASE.toNat % 2 ^ 40 at hto
    rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3] at hto
    exact hto
  · intro h
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    change (pa.toNat >>> 16) % 2 ^ 40 = GIC_BASE.toNat % 2 ^ 40
    rw [h]

private theorem uart_check_iff_page (pa : BitVec 56) :
    ((Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb pa
          (Sail.Int.toNatChecked (((Sail.BitVec.length pa) -i 1))) 16)) ==
        (Sail.BitVec.castWidth (m := 40) (ZeroExtend1
          (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) UART_BASE))) = true ↔
    pa.toNat >>> 16 = UART_BASE.toNat := by
  have h1 : pa.toNat < 2 ^ 56 := pa.isLt
  have h2 : pa.toNat >>> 16 < 2 ^ 40 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have h3 : UART_BASE.toNat < 2 ^ 40 := by decide
  constructor
  · intro h
    simp only [beq_iff_eq] at h
    have hto := congrArg BitVec.toNat h
    change (pa.toNat >>> 16) % 2 ^ 40 = UART_BASE.toNat % 2 ^ 40 at hto
    rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3] at hto
    exact hto
  · intro h
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    change (pa.toNat >>> 16) % 2 ^ 40 = UART_BASE.toNat % 2 ^ 40
    rw [h]

private theorem wr_physMemWrite_of_gic (desc : AddressDescriptor) (size : Nat)
    (accdesc : AccessDescriptor) (ti : Option TranslationInfo) (data : BitVec (8 * size))
    (hWriteGIC : ∀ off d, TTWWriteReadLog (__WriteGIC off d))
    (hgic : desc.paddress.address.toNat >>> 16 = GIC_BASE.toNat) :
    TTWWriteReadLog (PhysMemWrite desc size accdesc ti data) := by
  unfold PhysMemWrite
  dsimp only
  split
  · exact wr_bind _ _ (hWriteGIC _ _) fun _ => wr_pure _
  · split
    · exact wr_pure _
    · apply wr_bind
      · refine ⟨mr_memWrite _, fun s => ?_⟩
        rw [memWrite_events]
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        dsimp only [write_request]
        cases hk : AccessDescriptor_to_Access_kind accdesc with
        | AK_ttw u => exact Or.inr hgic
        | _ => trivial
      · intro _; exact wr_pure _

private theorem wr_physMemWrite_of_uart (desc : AddressDescriptor) (size : Nat)
    (accdesc : AccessDescriptor) (ti : Option TranslationInfo) (data : BitVec (8 * size))
    (hWriteGIC : ∀ off d, TTWWriteReadLog (__WriteGIC off d))
    (huart : desc.paddress.address.toNat >>> 16 = UART_BASE.toNat) :
    TTWWriteReadLog (PhysMemWrite desc size accdesc ti data) := by
  unfold PhysMemWrite
  dsimp only
  apply InRange.iteG ttwWriteReadClosed
  · exact wr_bind _ _ (hWriteGIC _ _) fun _ => wr_pure _
  · have hu : ((Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address
        (Sail.Int.toNatChecked (((Sail.BitVec.length desc.paddress.address) -i 1))) 16)) ==
      (Sail.BitVec.castWidth (m := 40) (ZeroExtend1
        (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) UART_BASE))) = true :=
      (uart_check_iff_page desc.paddress.address).2 huart
    rw [ite_eq_left hu]
    exact wr_pure _

/-- Helper: `TTWWriteReadOrGIC` when a specific `(pa, n)` `AK_ttw` read is already in `d1`
and `d2` only has non-`TTW` writes or writes at `(pa, n)`. -/
private def TTWWriteReadWith (pa n : Nat) (log : List Sail.ConcurrencyInterfaceV1.Event) : Prop :=
  ∀ e ∈ log, match e with
    | .memWrite pa' n' _ (.AK_ttw _) (some _) _ =>
      (pa' = pa ∧ n' = n) ∨
      (∃ va' tag', Sail.ConcurrencyInterfaceV1.Event.memRead pa' n' va' (.AK_ttw ()) tag' ∈ log) ∨
      pa' >>> 16 = GIC_BASE.toNat
    | _ => True

private theorem ttwWriteReadWith_of_ttwWriteReadOrGIC {pa n : Nat}
    {log : List Sail.ConcurrencyInterfaceV1.Event} (h : TTWWriteReadOrGIC log) :
    TTWWriteReadWith pa n log := by
  intro e he
  have h1 := h e he
  cases e with
  | memWrite pa' n' va kd v tag =>
    cases kd with
    | AK_ttw u =>
      cases v with
      | none => trivial
      | some v' => exact Or.inr h1
    | _ => trivial
  | _ => trivial

private theorem ttwWriteReadWith_append {pa n : Nat}
    {d1 d2 : List Sail.ConcurrencyInterfaceV1.Event}
    (h1 : TTWWriteReadWith pa n d1) (h2 : TTWWriteReadWith pa n d2) :
    TTWWriteReadWith pa n (d1 ++ d2) := by
  intro e he
  rcases List.mem_append.1 he with he1 | he2
  · have h := h1 e he1
    cases e with
    | memWrite pa' n' va kd v tag =>
      cases kd with
      | AK_ttw u =>
        cases v with
        | none => trivial
        | some v' =>
          rcases h with heq | ⟨va', tag', hm⟩ | hgic
          · exact Or.inl heq
          · exact Or.inr (Or.inl ⟨va', tag', List.mem_append_left d2 hm⟩)
          · exact Or.inr (Or.inr hgic)
      | _ => trivial
    | _ => trivial
  · have h := h2 e he2
    cases e with
    | memWrite pa' n' va kd v tag =>
      cases kd with
      | AK_ttw u =>
        cases v with
        | none => trivial
        | some v' =>
          rcases h with heq | ⟨va', tag', hm⟩ | hgic
          · exact Or.inl heq
          · exact Or.inr (Or.inl ⟨va', tag', List.mem_append_right d1 hm⟩)
          · exact Or.inr (Or.inr hgic)
      | _ => trivial
    | _ => trivial

private theorem ttwWriteReadOrGIC_of_read_prefix {pa n : Nat} {va : Option Nat} {tag : Bool}
    {d2 : List Sail.ConcurrencyInterfaceV1.Event}
    (h2 : TTWWriteReadWith pa n d2) :
    TTWWriteReadOrGIC (Sail.ConcurrencyInterfaceV1.Event.memRead pa n va (.AK_ttw ()) tag :: d2) := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he2
  · trivial
  · have h := h2 e he2
    cases e with
    | memWrite pa' n' va' kd v tag' =>
      cases kd with
      | AK_ttw u =>
        cases v with
        | none => trivial
        | some v' =>
          rcases h with ⟨rfl, rfl⟩ | ⟨va2, tag2, hm⟩ | hgic
          · exact Or.inl ⟨va, tag, List.mem_cons_self ..⟩
          · exact Or.inl ⟨va2, tag2, List.mem_cons_of_mem _ hm⟩
          · exact Or.inr hgic
      | _ => trivial
    | _ => trivial

private def TTWWriteReadWithLog (pa n : Nat) {α : Type} (p : M α) : Prop :=
  MemReify p ∧ ∀ s : St, TTWWriteReadWith pa n (newEvents s (p s))

private theorem wrWith_of_wr {pa n : Nat} {α : Type} {p : M α} (h : TTWWriteReadLog p) :
    TTWWriteReadWithLog pa n p :=
  ⟨h.1, fun s => ttwWriteReadWith_of_ttwWriteReadOrGIC (h.2 s)⟩

private theorem wrWith_bind {pa n : Nat} {α β : Type} (p : M α) (f : α → M β)
    (hp : TTWWriteReadWithLog pa n p) (hf : ∀ a, TTWWriteReadWithLog pa n (f a)) :
    TTWWriteReadWithLog pa n (p >>= f) := by
  refine ⟨mr_bind p f hp.1 (fun a => (hf a).1), fun s => ?_⟩
  obtain ⟨d1, e1, _⟩ := hp.1 s
  have n1 : newEvents s (p s) = d1 := newEvents_of e1
  rcases hps : p s with ⟨a, t⟩ | ⟨x, t⟩
  · rw [hps] at e1 n1
    change t.events.toList = _ at e1
    obtain ⟨d2, e2, _⟩ := (hf a).1 t
    have n2 : newEvents t (f a t) = d2 := newEvents_of e2
    have n12 : newEvents s (f a t) = d1 ++ d2 :=
      newEvents_of (by rw [e2, e1, List.append_assoc])
    rw [bind_ok hps, n12]
    exact ttwWriteReadWith_append (by rw [← n1, ← hps]; exact hp.2 s)
      (by rw [← n2]; exact (hf a).2 t)
  · rw [hps] at n1
    have n1' :
        newEvents s (.error x t : EStateM.Result (Sail.Error ArmFull.exception) St β) = d1 := n1
    rw [bind_err hps, n1', ← n1, ← hps]
    exact hp.2 s

private theorem wrWith_physMemWrite (desc : AddressDescriptor) (size : Nat)
    (accdesc : AccessDescriptor) (ti : Option TranslationInfo) (data : BitVec (8 * size))
    (hWriteGIC : ∀ off d, TTWWriteReadLog (__WriteGIC off d)) :
    TTWWriteReadWithLog desc.paddress.address.toNat size (PhysMemWrite desc size accdesc ti data) := by
  unfold PhysMemWrite
  dsimp only
  split
  · exact wrWith_of_wr (wr_bind _ _ (hWriteGIC _ _) fun _ => wr_pure _)
  · split
    · exact wrWith_of_wr (wr_pure _)
    · apply wrWith_bind
      · refine ⟨mr_memWrite _, fun s => ?_⟩
        rw [memWrite_events]
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        dsimp only [write_request]
        cases hk : AccessDescriptor_to_Access_kind accdesc with
        | AK_ttw u => exact Or.inl ⟨rfl, rfl⟩
        | _ => trivial
      · intro _; exact wrWith_of_wr (wr_pure _)

private theorem wr_read_then_with {β : Type} (desc : AddressDescriptor) (size : Nat)
    (accdesc : AccessDescriptor) (ti : Option TranslationInfo)
    (k : PhysMemRetStatus × BitVec (8 * size) → M β)
    (hnotGIC : desc.paddress.address.toNat >>> 16 ≠ GIC_BASE.toNat)
    (hnotUART : desc.paddress.address.toNat >>> 16 ≠ UART_BASE.toNat)
    (httw : AccessDescriptor_to_Access_kind accdesc = .AK_ttw ())
    (hk : ∀ r, TTWWriteReadWithLog desc.paddress.address.toNat size (k r)) :
    TTWWriteReadLog (PhysMemRead desc size accdesc ti >>= k) := by
  have hread : PhysMemRead desc size accdesc ti =
      (PreSail.sail_mem_read (read_request accdesc ti size desc.vaddress desc.paddress.address) >>=
        fun w1 => pure (match w1 with
          | .Ok (value, _) => (CreatePhysMemRetStatus Fault.Fault_None, value)
          | .Err statuscode => (CreatePhysMemRetStatus statuscode,
              Sail.BitVec.castWidth (BitVec.zero (Sail.Int.toNatChecked (8 *i size)))))) := by
    unfold PhysMemRead
    dsimp only
    have hg : ((Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address
          (Sail.Int.toNatChecked (((Sail.BitVec.length desc.paddress.address) -i 1))) 16)) ==
        (Sail.BitVec.castWidth (m := 40) (ZeroExtend1
          (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) GIC_BASE))) = false :=
      Bool.eq_false_iff.2 fun h => hnotGIC ((gic_check_iff_page desc.paddress.address).1 h)
    have hu : ((Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address
          (Sail.Int.toNatChecked (((Sail.BitVec.length desc.paddress.address) -i 1))) 16)) ==
        (Sail.BitVec.castWidth (m := 40) (ZeroExtend1
          (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) UART_BASE))) = false :=
      Bool.eq_false_iff.2 fun h => hnotUART ((uart_check_iff_page desc.paddress.address).1 h)
    have hg2 : ((size ≥b 4) && ((Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address
          (Sail.Int.toNatChecked (((Sail.BitVec.length desc.paddress.address) -i 1))) 16)) ==
        (Sail.BitVec.castWidth (m := 40) (ZeroExtend1
          (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) GIC_BASE)))) = false := by
      rw [hg, Bool.and_false]
    rw [ite_eq_right (by rw [hg2]; decide), ite_eq_right (by rw [hu]; decide)]
    rfl
  rw [hread]
  have hmr_r : MemReify (PreSail.sail_mem_read (read_request accdesc ti size desc.vaddress desc.paddress.address) >>=
      fun w1 => pure (match w1 with
        | .Ok (value, _) => (CreatePhysMemRetStatus Fault.Fault_None, value)
        | .Err statuscode => (CreatePhysMemRetStatus statuscode,
            Sail.BitVec.castWidth (BitVec.zero (Sail.Int.toNatChecked (8 *i size)))))) :=
    mr_bind _ _ (mr_memRead _) (fun _ => mr_pure _)
  refine ⟨mr_bind _ _ hmr_r (fun r => (hk r).1), fun s => ?_⟩
  have hnev_r : newEvents s ((PreSail.sail_mem_read (read_request accdesc ti size desc.vaddress desc.paddress.address) : M _) s) =
      [.memRead desc.paddress.address.toNat size (some desc.vaddress.toNat) (.AK_ttw ()) false] := by
    have h1 := memRead_events (read_request accdesc ti size desc.vaddress desc.paddress.address) s
    simpa [read_request, httw] using h1
  obtain ⟨d1, e1, _⟩ := hmr_r s
  have hd1 : d1 = [.memRead desc.paddress.address.toNat size (some desc.vaddress.toNat) (.AK_ttw ()) false] := by
    have hn : newEvents s ((PreSail.sail_mem_read (read_request accdesc ti size desc.vaddress desc.paddress.address) >>=
        fun w1 => pure (match w1 with
          | .Ok (value, _) => (CreatePhysMemRetStatus Fault.Fault_None, value)
          | .Err statuscode => (CreatePhysMemRetStatus statuscode,
              Sail.BitVec.castWidth (BitVec.zero (Sail.Int.toNatChecked (8 *i size)))))) s) = d1 :=
      newEvents_of e1
    rw [← hn]
    rcases hr : (PreSail.sail_mem_read (read_request accdesc ti size desc.vaddress desc.paddress.address) : M _) s with ⟨v, t⟩ | ⟨x, t⟩
    · rw [bind_ok hr]
      simpa [newEvents, finSt, hr, pure, EStateM.pure] using hnev_r
    · rw [bind_err hr]
      simpa [newEvents, finSt, hr] using hnev_r
  subst hd1
  rcases hps : ((PreSail.sail_mem_read (read_request accdesc ti size desc.vaddress desc.paddress.address) >>=
      fun w1 => pure (match w1 with
        | .Ok (value, _) => (CreatePhysMemRetStatus Fault.Fault_None, value)
        | .Err statuscode => (CreatePhysMemRetStatus statuscode,
            Sail.BitVec.castWidth (BitVec.zero (Sail.Int.toNatChecked (8 *i size)))))) s) with ⟨r, t⟩ | ⟨x, t⟩
  · rw [hps] at e1
    change t.events.toList = _ at e1
    obtain ⟨d2, e2, _⟩ := (hk r).1 t
    have n2 : newEvents t (k r t) = d2 := newEvents_of e2
    have n12 : newEvents s (k r t) =
        .memRead desc.paddress.address.toNat size (some desc.vaddress.toNat) (.AK_ttw ()) false :: d2 :=
      newEvents_of (by rw [e2, e1, List.append_assoc]; rfl)
    rw [bind_ok hps, n12]
    exact ttwWriteReadOrGIC_of_read_prefix (by rw [← n2]; exact (hk r).2 t)
  · rw [hps] at e1
    have n1 : newEvents s (.error x t : EStateM.Result (Sail.Error ArmFull.exception) St β) =
        [.memRead desc.paddress.address.toNat size (some desc.vaddress.toNat) (.AK_ttw ()) false] :=
      newEvents_of e1
    rw [bind_err hps, n1]
    exact ttwWriteReadOrGIC_singleton rfl

private theorem wr_physMemRead (desc : AddressDescriptor) (size : Nat)
    (accdesc : AccessDescriptor) (ti : Option TranslationInfo)
    (hReadGIC : ∀ off, TTWWriteReadLog (__ReadGIC off)) :
    TTWWriteReadLog (PhysMemRead desc size accdesc ti) := by
  unfold PhysMemRead
  dsimp only
  split
  · exact wr_bind _ _ (hReadGIC _) fun _ => wr_pure _
  · split
    · exact wr_pure _
    · exact wr_bind _ _ (wr_memRead _) (fun _ => wr_pure _)

private theorem wr_physMemWrite_of_nonTTW (desc : AddressDescriptor) (size : Nat)
    (accdesc : AccessDescriptor) (ti : Option TranslationInfo) (data : BitVec (8 * size))
    (hWriteGIC : ∀ off d, TTWWriteReadLog (__WriteGIC off d))
    (h : AccessDescriptor_to_Access_kind accdesc ≠ .AK_ttw ()) :
    TTWWriteReadLog (PhysMemWrite desc size accdesc ti data) := by
  unfold PhysMemWrite
  dsimp only
  split
  · exact wr_bind _ _ (hWriteGIC _ _) fun _ => wr_pure _
  · split
    · exact wr_pure _
    · apply wr_bind
      · refine wr_memWrite _ ?_
        unfold write_request nonTTWWriteb
        cases hk : AccessDescriptor_to_Access_kind accdesc with
        | AK_ttw u => exact absurd hk h
        | _ => rfl
      · intro _; exact wr_pure _

set_option maxHeartbeats 400000 in
/-- **The one hand lemma (D2702 1c(i))**: `AArch64_MemSwapTableDesc` satisfies `TTWWriteReadLog`.
Every valued `AK_ttw` write it performs is preceded by a `PhysMemRead` at the exact same
`(descpaddr, k_N / 8, descaccess)` (unless `descpaddr` is in `GIC_BASE`). -/
theorem memSwapTableDesc_ttwWriteRead {k_N : Nat}
    (fault_in : FaultRecord) (prev_desc new_desc : BitVec k_N) (ee : BitVec 1)
    (descaccess : AccessDescriptor) (descpaddr : AddressDescriptor)
    (translation_info : TranslationInfo)
    (hRME : TTWWriteReadLog (HaveRME ()))
    (hGPC : TTWWriteReadLog (GranuleProtectionCheck descpaddr descaccess))
    (hUnk : ∀ n, TTWWriteReadLog (__UNKNOWN_bits n))
    (hAbort : ∀ ms iw sz flt, TTWWriteReadLog (HandleExternalTTWAbort ms iw descpaddr descaccess sz flt))
    (hReadGIC : ∀ off, TTWWriteReadLog (__ReadGIC off))
    (hWriteGIC : ∀ off d, TTWWriteReadLog (__WriteGIC off d))
    (hUndefPMRS : ∀ l, TTWWriteReadLog (undefined_PhysMemRetStatus l ())) :
    TTWWriteReadLog (AArch64_MemSwapTableDesc fault_in prev_desc new_desc ee
      descaccess descpaddr translation_info) := by
  unfold AArch64_MemSwapTableDesc
  apply InRange.runSME ttwWriteReadClosed
  dsimp only [SailME, PreSailME]
  -- Prefix up to PhysMemRead: all TTWWriteReadLog
  -- We handle the full body by splitting on whether descpaddr is GIC, UART, or RAM, and whether descaccess is AK_ttw.
  have hprefix_bind : ∀ {ε α β : Type} (p : ExceptT ε M α) (k : α → ExceptT ε M β),
      TTWWriteReadLog p.run → (∀ a, TTWWriteReadLog (k a).run) → TTWWriteReadLog ((p >>= k).run) :=
    fun p k hp hk => InRange.bindE ttwWriteReadClosed p k hp hk
  have hlift : ∀ {ε α : Type} (p : M α), TTWWriteReadLog p →
      TTWWriteReadLog (monadLift p : ExceptT ε M α).run :=
    fun p hp => InRange.monadLiftE ttwWriteReadClosed p hp
  have hmap : ∀ {ε α β : Type} (f : α → β) (p : ExceptT ε M α),
      TTWWriteReadLog p.run → TTWWriteReadLog (f <$> p).run :=
    fun f p hp => InRange.mapE ttwWriteReadClosed f p hp
  have hthrow : ∀ {ε α : Type} (e : ε), TTWWriteReadLog (ExceptT.run (ArmFull.SailME.throw e : ArmFull.SailME ε α)) :=
    fun e => InRange.throwSME ttwWriteReadClosed e
  have hpure : ∀ {ε α : Type} (a : α), TTWWriteReadLog (pure a : ExceptT ε M α).run :=
    fun a => InRange.pureE ttwWriteReadClosed a
  -- Helper for undefined_bitvector_at / undefined_bool_at / undefined_PhysMemRetStatus
  have hundef_bv : ∀ l n, TTWWriteReadLog (undefined_bitvector_at l n) := fun l n => by
    unfold undefined_bitvector_at; exact wr_chooseAt _ _
  have hundef_bool : ∀ l, TTWWriteReadLog (undefined_bool_at l ()) := fun l => by
    unfold undefined_bool_at; exact wr_chooseAt _ _
  have hundef_pmrs := hUndefPMRS
  refine hprefix_bind _ _ (hprefix_bind _ _ (hlift _ (wr_occ _)) fun _ => hmap _ _ (hlift _ (hundef_bv _ _))) fun _ => ?_
  refine hprefix_bind _ _ (hprefix_bind _ _ (hlift _ (wr_occ _)) fun _ => hlift _ (hundef_bool _)) fun iswrite => ?_
  refine hprefix_bind _ _ (hlift _ hRME) fun w0 => ?_
  refine hprefix_bind _ _ (by
    cases w0
    · exact hpure _
    · refine hprefix_bind _ _ (hlift _ hGPC) fun w1 => ?_
      split
      · refine hprefix_bind _ _ (hmap _ _ (hlift _ (hUnk _))) fun w2 => ?_
        refine hprefix_bind _ _ (hthrow _) fun _ => hpure _
      · exact hpure _) fun fault => ?_
  refine hprefix_bind _ _ (hprefix_bind _ _ (hlift _ (wr_occ _)) fun _ => hmap _ _ (hlift _ (hundef_bv _ _))) fun _ => ?_
  refine hprefix_bind _ _ (hprefix_bind _ _ (hlift _ (wr_occ _)) fun _ => hlift _ (hundef_pmrs _)) fun _ => ?_
  -- Now at PhysMemRead followed by HandleExternalTTWAbort + if (mem_desc == prev_desc) PhysMemWrite ...
  have hite : ∀ {ε α : Type} (c : Prop) [Decidable c] (a b : ExceptT ε M α),
      TTWWriteReadLog a.run → TTWWriteReadLog b.run → TTWWriteReadLog (if c then a else b).run :=
    fun c _ a b ha hb => InRange.iteE ttwWriteReadClosed c a b ha hb
  by_cases hgic : descpaddr.paddress.address.toNat >>> 16 = GIC_BASE.toNat
  · refine hprefix_bind _ _ (hmap _ _ (hlift _ (wr_physMemRead _ _ _ _ hReadGIC))) fun w3 => ?_
    refine hprefix_bind _ _ ((by
      repeat (first
        | exact hpure _
        | exact hthrow _
        | exact hAbort _ _ _ _
        | exact hUnk _
        | apply InRange.bindE ttwWriteReadClosed
        | apply InRange.iteE ttwWriteReadClosed
        | apply InRange.mapE ttwWriteReadClosed
        | apply InRange.monadLiftE ttwWriteReadClosed
        | apply InRange.liftE ttwWriteReadClosed
        | apply InRange.mapG ttwWriteReadClosed
        | intro _))) fun _ => ?_
    refine hite _ _ _ ?_ (hpure _)
    refine hprefix_bind _ _ (hlift _ (wr_physMemWrite_of_gic _ _ _ _ _ hWriteGIC hgic)) fun _ => ?_
    refine hprefix_bind _ _ ((by
      repeat (first
        | exact hpure _
        | exact hthrow _
        | exact hAbort _ _ _ _
        | exact hUnk _
        | apply InRange.bindE ttwWriteReadClosed
        | apply InRange.iteE ttwWriteReadClosed
        | apply InRange.mapE ttwWriteReadClosed
        | apply InRange.monadLiftE ttwWriteReadClosed
        | apply InRange.liftE ttwWriteReadClosed
        | apply InRange.mapG ttwWriteReadClosed
        | intro _))) fun _ => hpure _
  · by_cases huart : descpaddr.paddress.address.toNat >>> 16 = UART_BASE.toNat
    · refine hprefix_bind _ _ (hmap _ _ (hlift _ (wr_physMemRead _ _ _ _ hReadGIC))) fun w3 => ?_
      refine hprefix_bind _ _ ((by
      repeat (first
        | exact hpure _
        | exact hthrow _
        | exact hAbort _ _ _ _
        | exact hUnk _
        | apply InRange.bindE ttwWriteReadClosed
        | apply InRange.iteE ttwWriteReadClosed
        | apply InRange.mapE ttwWriteReadClosed
        | apply InRange.monadLiftE ttwWriteReadClosed
        | apply InRange.liftE ttwWriteReadClosed
        | apply InRange.mapG ttwWriteReadClosed
        | intro _))) fun _ => ?_
      refine hite _ _ _ ?_ (hpure _)
      refine hprefix_bind _ _ (hlift _ (wr_physMemWrite_of_uart _ _ _ _ _ hWriteGIC huart)) fun _ => ?_
      refine hprefix_bind _ _ ((by
      repeat (first
        | exact hpure _
        | exact hthrow _
        | exact hAbort _ _ _ _
        | exact hUnk _
        | apply InRange.bindE ttwWriteReadClosed
        | apply InRange.iteE ttwWriteReadClosed
        | apply InRange.mapE ttwWriteReadClosed
        | apply InRange.monadLiftE ttwWriteReadClosed
        | apply InRange.liftE ttwWriteReadClosed
        | apply InRange.mapG ttwWriteReadClosed
        | intro _))) fun _ => hpure _
    · by_cases httw : AccessDescriptor_to_Access_kind descaccess = .AK_ttw ()
      · let sz := Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length prev_desc) 8)
        have hlift_map_bind : ∀ {ε α β γ : Type} (p : M α) (f : α → β) (k : β → ExceptT ε M γ),
            ((f <$> (monadLift p : ExceptT ε M α)) >>= k).run = (p >>= fun a => (k (f a)).run) := by
          intro ε α β γ p f k
          funext s
          change (ExceptT.bind (ExceptT.map f (ExceptT.lift p)) k).run s = (p >>= fun a => (k (f a)).run) s
          simp only [ExceptT.bind, ExceptT.lift, ExceptT.run, ExceptT.mk, ExceptT.bindCont,
            ExceptT.map, Bind.bind, EStateM.bind, Functor.map, EStateM.map, pure]
          cases p s <;> rfl
        rw [hlift_map_bind]
        refine wr_read_then_with descpaddr sz descaccess (some translation_info) _ hgic huart httw fun r => ?_
        have hw_bind : ∀ {ε α β : Type} (p : ExceptT ε M α) (k : α → ExceptT ε M β),
            TTWWriteReadWithLog descpaddr.paddress.address.toNat sz p.run →
            (∀ a, TTWWriteReadWithLog descpaddr.paddress.address.toNat sz (k a).run) →
            TTWWriteReadWithLog descpaddr.paddress.address.toNat sz ((p >>= k).run) := by
          intro ε α β p k hp hk
          have heq : (p >>= k).run =
              (p.run >>= fun r => match r with | .error e => pure (.error e) | .ok a => (k a).run) := by
            funext s
            change (ExceptT.bind p k).run s = _
            simp only [ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, Bind.bind,
              EStateM.bind, pure]
            cases (p : M (Except ε α)) s with
            | error _ _ => rfl
            | ok r _ => cases r <;> rfl
          rw [heq]
          exact wrWith_bind _ _ hp fun r => by cases r with | error _ => exact wrWith_of_wr (wr_pure _) | ok a => exact hk a
        have hw_lift : ∀ {ε α : Type} (p : M α),
            TTWWriteReadWithLog descpaddr.paddress.address.toNat sz p →
            TTWWriteReadWithLog descpaddr.paddress.address.toNat sz (monadLift p : ExceptT ε M α).run := by
          intro ε α p hp
          have heq : (monadLift p : ExceptT ε M α).run = (p >>= fun a => pure (.ok a)) := by
            funext s
            change (ExceptT.lift p).run s = _
            simp only [ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, EStateM.map,
              Bind.bind, EStateM.bind, pure]
            rfl
          rw [heq]
          exact wrWith_bind _ _ hp fun _ => wrWith_of_wr (wr_pure _)
        have hw_ite : ∀ {ε α : Type} (c : Prop) [Decidable c] (a b : ExceptT ε M α),
            TTWWriteReadWithLog descpaddr.paddress.address.toNat sz a.run →
            TTWWriteReadWithLog descpaddr.paddress.address.toNat sz b.run →
            TTWWriteReadWithLog descpaddr.paddress.address.toNat sz (if c then a else b).run := by
          intro ε α c _ a b ha hb; by_cases hc : c <;> simp [hc, ha, hb]
        refine hw_bind _ _ (wrWith_of_wr ((by
      repeat (first
        | exact hpure _
        | exact hthrow _
        | exact hAbort _ _ _ _
        | exact hUnk _
        | apply InRange.bindE ttwWriteReadClosed
        | apply InRange.iteE ttwWriteReadClosed
        | apply InRange.mapE ttwWriteReadClosed
        | apply InRange.monadLiftE ttwWriteReadClosed
        | apply InRange.liftE ttwWriteReadClosed
        | apply InRange.mapG ttwWriteReadClosed
        | intro _)))) fun _ => ?_
        refine hw_ite _ _ _ ?_ (wrWith_of_wr (hpure _))
        refine hw_bind _ _ (hw_lift _ (wrWith_physMemWrite _ _ _ _ _ hWriteGIC)) fun _ => ?_
        exact wrWith_of_wr (hprefix_bind _ _ ((by
      repeat (first
        | exact hpure _
        | exact hthrow _
        | exact hAbort _ _ _ _
        | exact hUnk _
        | apply InRange.bindE ttwWriteReadClosed
        | apply InRange.iteE ttwWriteReadClosed
        | apply InRange.mapE ttwWriteReadClosed
        | apply InRange.monadLiftE ttwWriteReadClosed
        | apply InRange.liftE ttwWriteReadClosed
        | apply InRange.mapG ttwWriteReadClosed
        | intro _))) fun _ => hpure _)
      · refine hprefix_bind _ _ (hmap _ _ (hlift _ (wr_physMemRead _ _ _ _ hReadGIC))) fun w3 => ?_
        refine hprefix_bind _ _ ((by
      repeat (first
        | exact hpure _
        | exact hthrow _
        | exact hAbort _ _ _ _
        | exact hUnk _
        | apply InRange.bindE ttwWriteReadClosed
        | apply InRange.iteE ttwWriteReadClosed
        | apply InRange.mapE ttwWriteReadClosed
        | apply InRange.monadLiftE ttwWriteReadClosed
        | apply InRange.liftE ttwWriteReadClosed
        | apply InRange.mapG ttwWriteReadClosed
        | intro _))) fun _ => ?_
        refine hite _ _ _ ?_ (hpure _)
        refine hprefix_bind _ _ (hlift _ (wr_physMemWrite_of_nonTTW _ _ _ _ _ hWriteGIC httw)) fun _ => ?_
        refine hprefix_bind _ _ ((by
      repeat (first
        | exact hpure _
        | exact hthrow _
        | exact hAbort _ _ _ _
        | exact hUnk _
        | apply InRange.bindE ttwWriteReadClosed
        | apply InRange.iteE ttwWriteReadClosed
        | apply InRange.mapE ttwWriteReadClosed
        | apply InRange.monadLiftE ttwWriteReadClosed
        | apply InRange.liftE ttwWriteReadClosed
        | apply InRange.mapG ttwWriteReadClosed
        | intro _))) fun _ => hpure _

end IsaWitness.Std.MemModel.Bridge.WalkDisj
