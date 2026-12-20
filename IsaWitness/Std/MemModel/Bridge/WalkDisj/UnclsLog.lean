/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.InRange.Closure
public import IsaWitness.Std.MemModel.Bridge.Covered.Post
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.SwapDesc

public noncomputable section
/-!
# D2731: `UnclsOrGICLog` — every memory read/write is unclassified under `armCls` or targets `GIC_BASE`

Applied to the 513-function call cone of `AArch64_TranslateAddress` in `TranslateUncls.lean`:
every `.memRead` or valued `.memWrite` emitted by `AArch64_TranslateAddress` either has
`(armCls kd).isSome = false` (e.g. `.AK_ttw ()` or `.AK_arch .SAcc_GPT`) or targets `GIC_BASE`.
Combined with `InScope.descMem` (which excludes `GIC_BASE`), this gives `UnclassifiedReads` and
vacuous `ClsTouchesEl0` for every in-scope `AArch64_TranslateAddress` run.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.Std.MemModel.Bridge.InRange (ClosedNoMem)
open IsaWitness.Std.MemModel.Bridge.Covered (Post PostE)

set_option autoImplicit false

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj

/-- `true` if `e` is either unclassified under `armCls` (not a classified read/write) or targets
the `GIC_BASE` 64 KiB MMIO page. -/
@[expose] def unclsOrGICb : Sail.ConcurrencyInterfaceV1.Event → Bool
  | .memRead pa _ _ kd _ => !(armCls kd).isSome || (pa >>> 16 == GIC_BASE.toNat)
  | .memWrite pa _ _ kd _ _ => !(armCls kd).isSome || (pa >>> 16 == GIC_BASE.toNat)
  | _ => true

/-- `true` for any `AccessType` that maps to an unclassified `Access_kind` (`armCls = none`). -/
@[expose] def unclsT : ArmFull.AccessType → Bool
  | .AccessType_TTW => true
  | .AccessType_GPTW => true
  | .AccessType_IFETCH => true
  | .AccessType_DC => true
  | .AccessType_IC => true
  | .AccessType_AT => true
  | .AccessType_NV2 => true
  | .AccessType_SPE => true
  | _ => false

/-- `true` for any `AccessDescriptor` whose `acctype` is unclassified. -/
@[expose] def unclsDescb (d : ArmFull.AccessDescriptor) : Bool :=
  unclsT d.acctype

theorem unclsDescb_of_acctype (d : ArmFull.AccessDescriptor) (t : ArmFull.AccessType)
    (heq : d.acctype = t) (ht : unclsT t = true) : unclsDescb d = true := by
  unfold unclsDescb; rw [heq]; exact ht

theorem unclsDescb_of_acctype_eq (d1 d2 : ArmFull.AccessDescriptor)
    (heq : d1.acctype = d2.acctype) (h2 : unclsDescb d2 = true) : unclsDescb d1 = true := by
  unfold unclsDescb at h2 ⊢; rw [heq]; exact h2

theorem armCls_none_of_unclsDescb (d : ArmFull.AccessDescriptor) (h : unclsDescb d = true) :
    (armCls (AccessDescriptor_to_Access_kind d)).isSome = false := by
  unfold unclsDescb at h
  cases ht : d.acctype <;> rw [ht] at h <;> simp only [unclsT] at h
  all_goals first | exact Bool.noConfusion h | (unfold AccessDescriptor_to_Access_kind; rw [ht]; rfl)

theorem unclsOrGICb_read_of_unclsDescb (d : ArmFull.AccessDescriptor) (pa n : Nat)
    (va : Option Nat) (tg : Bool) (h : unclsDescb d = true) :
    unclsOrGICb (.memRead pa n va (AccessDescriptor_to_Access_kind d) tg) = true := by
  simp [unclsOrGICb, armCls_none_of_unclsDescb d h]

theorem unclsOrGICb_write_of_unclsDescb (d : ArmFull.AccessDescriptor) (pa n : Nat)
    (va : Option Nat) (v : Option (BitVec (8 * n))) (tg : Option Bool) (h : unclsDescb d = true) :
    unclsOrGICb (.memWrite pa n va (AccessDescriptor_to_Access_kind d) v tg) = true := by
  simp [unclsOrGICb, armCls_none_of_unclsDescb d h]

theorem unclsOrGICb_read_of_gic (pa n : Nat) (va : Option Nat) (kd : Access_kind ArmFull.arm_acc_type)
    (tg : Bool) (h : pa >>> 16 = GIC_BASE.toNat) :
    unclsOrGICb (.memRead pa n va kd tg) = true := by
  simp [unclsOrGICb, h]

theorem unclsOrGICb_write_of_gic (pa n : Nat) (va : Option Nat) (kd : Access_kind ArmFull.arm_acc_type)
    (v : Option (BitVec (8 * n))) (tg : Option Bool) (h : pa >>> 16 = GIC_BASE.toNat) :
    unclsOrGICb (.memWrite pa n va kd v tg) = true := by
  simp [unclsOrGICb, h]

/-- `p` appends events (with memory replayed) all satisfying `unclsOrGICb`. -/
@[expose] def UnclsOrGICLog {α : Type} (p : M α) : Prop :=
  ∀ s : St, ∃ d,
    (finSt (p s)).events.toList = s.events.toList ++ d ∧
    (finSt (p s)).mem = replayWrites d s.mem ∧
    ∀ e ∈ d, unclsOrGICb e = true

theorem UnclsOrGICLog.newEvents_ok {α : Type} {p : M α} (hp : UnclsOrGICLog p) (s : St) :
    ∀ e ∈ newEvents s (p s), unclsOrGICb e = true := by
  obtain ⟨d, he, _, hd⟩ := hp s
  rw [newEvents_of he]
  exact hd

theorem UnclsOrGICLog.of_same {α : Type} (p : M α)
    (same : ∀ s : St, (finSt (p s)).events = s.events ∧ (finSt (p s)).mem = s.mem) :
    UnclsOrGICLog p := by
  intro s
  refine ⟨[], by rw [(same s).1, List.append_nil], (same s).2, fun _ h => nomatch h⟩

theorem ug_pure {α : Type} (a : α) : UnclsOrGICLog (pure a : M α) :=
  UnclsOrGICLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem ug_throw {α : Type} (e : Sail.Error ArmFull.exception) :
    UnclsOrGICLog (EStateM.throw e : M α) :=
  UnclsOrGICLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem ug_readReg {α : Type} (r : RegisterRef ArmFull.Regs α) : UnclsOrGICLog (readReg r : M α) :=
  UnclsOrGICLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem ug_writeReg {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α) :
    UnclsOrGICLog (writeReg r v : M PUnit) :=
  UnclsOrGICLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem ug_occ (n : Nat) : UnclsOrGICLog (occLabel n : M ChoiceLabel) :=
  UnclsOrGICLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem ug_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) :
    UnclsOrGICLog (PreSail.chooseAt q l : M q.reflect) :=
  UnclsOrGICLog.of_same _ fun _ => ⟨rfl, rfl⟩
theorem ug_choose (q : Sail.Primitive) : UnclsOrGICLog (PreSail.choose q : M q.reflect) :=
  UnclsOrGICLog.of_same _ fun _ => ⟨rfl, rfl⟩

@[expose] def soloUncls (e : Sail.ConcurrencyInterfaceV1.Event) : Bool :=
  soloEvent e && unclsOrGICb e

theorem ug_log (e : Sail.ConcurrencyInterfaceV1.Event) (h : soloUncls e = true) :
    UnclsOrGICLog (PreSail.logEvent e : M Unit) := by
  have hs : soloEvent e = true := (Bool.and_eq_true _ _).mp h |>.1
  have hu : unclsOrGICb e = true := (Bool.and_eq_true _ _).mp h |>.2
  intro s
  obtain ⟨d, he, hm⟩ := mr_log e hs s
  have hd : d = [e] := by
    have h1 : newEvents s ((PreSail.logEvent e : M Unit) s) = d := newEvents_of he
    have h2 : newEvents s ((PreSail.logEvent e : M Unit) s) = [e] :=
      newEvents_of (d := [e]) (by simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, finSt])
    exact h1.symm.trans h2
  subst hd
  exact ⟨[e], he, hm, fun x hx => (List.mem_singleton.mp hx) ▸ hu⟩

theorem ug_memRead {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (hok : unclsOrGICb (.memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag) = true) :
    UnclsOrGICLog (PreSail.sail_mem_read req : M _) := by
  intro s
  obtain ⟨d, he, hm⟩ := mr_memRead req s
  let ev : Sail.ConcurrencyInterfaceV1.Event :=
    .memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag
  have hd : d = [ev] := by
    have h1 := newEvents_of he
    let x1 : St := {s with events := s.events.push ev}
    have unf : (PreSail.sail_mem_read req : M _) s =
        ((PreSail.logEvent ev : M Unit) >>= fun _ =>
          (PreSail.readBytes (ue := ArmFull.exception) n req.pa.toNat : M _) >>=
            fun v => pure (.Ok v)) s := rfl
    have he' := he
    rw [unf, bind_ok (rfl : (PreSail.logEvent ev : M Unit) s = .ok () x1)] at he'
    rcases PreSail.readBytes_state (ue := ArmFull.exception) n req.pa.toNat x1 with
      ⟨v, hv⟩ | ⟨er, herr⟩
    · rw [bind_ok hv] at he'; have : x1.events.toList = s.events.toList ++ d := he'; simpa [x1] using this.symm
    · rw [bind_err herr] at he'; have : x1.events.toList = s.events.toList ++ d := he'; simpa [x1] using this.symm
  subst hd
  exact ⟨[ev], he, hm, fun x hx => (List.mem_singleton.mp hx) ▸ hok⟩

theorem ug_memWrite {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (hok : unclsOrGICb (.memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag) = true) :
    UnclsOrGICLog (PreSail.sail_mem_write req : M _) := by
  intro s
  obtain ⟨d, he, hm⟩ := mr_memWrite req s
  let ev : Sail.ConcurrencyInterfaceV1.Event :=
    .memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag
  have hd : d = [ev] := by
    have he' := he
    unfold PreSail.sail_mem_write at he'
    cases hv : req.value with
    | none =>
      simp [hv, PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
        bind, EStateM.bind, pure, EStateM.pure, finSt] at he'
      simpa [ev, hv] using he'.symm
    | some v =>
      simp only [hv, PreSail.logEvent, PreSail.writeBytes, modify, modifyGet,
        MonadStateOf.modifyGet, EStateM.modifyGet, bind, EStateM.bind] at he'
      rw [forM_insert] at he'
      simp [pure, EStateM.pure, finSt] at he'
      simpa [ev, hv] using he'.symm
  subst hd
  exact ⟨[ev], he, hm, fun x hx => (List.mem_singleton.mp hx) ▸ hok⟩

theorem ug_bind_post {α β : Type} (p : M α) (f : α → M β) (Q : α → Prop)
    (hpost : Post p Q) (hp : UnclsOrGICLog p) (hf : ∀ a, Q a → UnclsOrGICLog (f a)) :
    UnclsOrGICLog (p >>= f) := by
  intro s
  obtain ⟨dp, hep, hmp, hdp⟩ := hp s
  cases hps : p s with
  | error e t =>
    rw [bind_err hps]
    rw [hps] at hep hmp
    exact ⟨dp, hep, hmp, hdp⟩
  | ok a t =>
    rw [bind_ok hps]
    rw [hps] at hep hmp; dsimp only [finSt] at hep hmp
    obtain ⟨df, hef, hmf, hdf⟩ := hf a (hpost s a t hps) t
    refine ⟨dp ++ df, by rw [hef, hep, List.append_assoc],
      by rw [hmf, hmp, replayWrites_append], fun x hx => ?_⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact hdp x h1
    · exact hdf x h2

theorem ug_bind {α β : Type} (p : M α) (f : α → M β) (hp : UnclsOrGICLog p)
    (hf : ∀ a, UnclsOrGICLog (f a)) : UnclsOrGICLog (p >>= f) :=
  ug_bind_post p f (fun _ => True) (fun _ _ _ _ => trivial) hp (fun a _ => hf a)

theorem ug_bind_postE {ε α β : Type} (p : ExceptT ε M α) (f : α → ExceptT ε M β) (Q : α → Prop)
    (hpost : PostE p Q) (hp : UnclsOrGICLog p.run) (hf : ∀ a, Q a → UnclsOrGICLog (f a).run) :
    UnclsOrGICLog (p >>= f).run := by
  have heq : (p >>= f).run =
      (p.run >>= fun r => match r with | .error e => pure (.error e) | .ok a => (f a).run) := by
    funext s
    change EStateM.bind p.run _ s = EStateM.bind p.run _ s
    cases hp' : p.run s with
    | error _ _ => simp [EStateM.bind, hp']
    | ok r _ => cases r <;> simp [EStateM.bind, ExceptT.bindCont, hp', pure, Pure.pure, EStateM.pure]; rfl
  rw [heq]
  exact ug_bind_post p.run _ (fun r => match r with | .error _ => True | .ok a => Q a)
    (fun s r t hr => by cases r with | error _ => trivial | ok a => exact hpost s (.ok a) t hr) hp
    (fun r hr => by cases r with | error e => exact ug_pure _ | ok a => exact hf a hr)

theorem ug_tryCatch {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α)
    (hp : UnclsOrGICLog p) (hh : ∀ e, UnclsOrGICLog (h e)) :
    UnclsOrGICLog (EStateM.tryCatch p h) := by
  intro s
  obtain ⟨dp, hep, hmp, hdp⟩ := hp s
  cases hps : p s with
  | ok a t =>
    have ht : EStateM.tryCatch p h s = .ok a t := by simp only [EStateM.tryCatch, hps]
    rw [ht]; rw [hps] at hep hmp
    exact ⟨dp, hep, hmp, hdp⟩
  | error e t =>
    have ht : EStateM.tryCatch p h s = h e t := by simp only [EStateM.tryCatch, hps]; rfl
    rw [ht]; rw [hps] at hep hmp; dsimp only [finSt] at hep hmp
    obtain ⟨dh, heh, hmh, hdh⟩ := hh e t
    refine ⟨dp ++ dh, by rw [heh, hep, List.append_assoc],
      by rw [hmh, hmp, replayWrites_append], fun x hx => ?_⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact hdp x h1
    · exact hdh x h2

theorem unclsOrGICClosed :
    ClosedNoMem @UnclsOrGICLog (fun e => soloUncls e = true) where
  pure := ug_pure
  bind := ug_bind
  throw := ug_throw
  readReg := ug_readReg
  writeReg := ug_writeReg
  logEvent := ug_log
  occLabel := ug_occ
  chooseAt := ug_chooseAt
  choose := ug_choose
  tryCatch := ug_tryCatch

theorem gic_pa_shift (offset : BitVec 16) :
    (Sail.BitVec.zeroExtend (GIC_BASE +++ offset) 56).toNat >>> 16 = GIC_BASE.toNat := by
  have h1 : (Sail.BitVec.zeroExtend (GIC_BASE +++ offset) 56).toNat = (GIC_BASE +++ offset).toNat := by
    rw [Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (GIC_BASE +++ offset).isLt (by decide))
  rw [h1, BitVec.toNat_append]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have ho : offset.toNat.testBit (16 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le offset.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [ho]

theorem postE_monadLift {ε α : Type} {Q : α → Prop} (p : M α) (hp : Post p Q) :
    PostE (monadLift p : ExceptT ε M α) Q := by
  intro s r t hr
  cases r with
  | error _ => trivial
  | ok a =>
    change EStateM.bind p (fun a => pure (Except.ok a)) s = EStateM.Result.ok (Except.ok a) t at hr
    cases hp' : p s with
    | error _ _ => simp [EStateM.bind, hp'] at hr
    | ok b u =>
      simp [EStateM.bind, hp', pure, Pure.pure, EStateM.pure] at hr
      rcases hr with ⟨rfl, rfl⟩
      exact hp s b u hp'

end IsaWitness.Std.MemModel.Bridge.WalkDisj

