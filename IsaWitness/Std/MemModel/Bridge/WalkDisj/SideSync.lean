/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ExecRun
public import IsaWitness.Std.MemModel.Bridge.Closure

public noncomputable section
/-!
# D2731: `SideSync` — `Side`-synchronized execution for unclassified-read programs

`SideSync p`: `p` is `MemReify`, and whenever `p` runs from `{s with mem := m}` with `Side armCls`
holding between `m` and `s.mem` on the logged events of `p {s with mem := m}`, AND every `memRead`
logged by `p s` is unclassified (`(armCls kd).isSome = false`, e.g. `.AK_ttw ()` or `.AK_ifetch _`),
then `p {s with mem := m} = withMem (replayWrites (newEvents s (p s)) m) (p s)`.

This breaks the apparent circularity between hardware memory `m'` and trace memory `x.mem` in
`HwISA`: because translation walks only perform unclassified `.AK_ttw ()` reads, `Side` alone
forces `AArch64_TranslateAddress` on `m'` to match `AArch64_TranslateAddress` on shadow trace
memory `m_ref` identically, without `m' = x.mem` or `AdequateSail`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj
set_option autoImplicit false

private theorem tryCatch_ok {α : Type} {p : M α} {h : Sail.Error ArmFull.exception → M α}
    {s : St} {a : α} {t : St} (hp : p s = .ok a t) :
    EStateM.tryCatch p h s = .ok a t := by
  simp only [EStateM.tryCatch, hp]

private theorem tryCatch_err {α : Type} {p : M α} {h : Sail.Error ArmFull.exception → M α}
    {s : St} {e : Sail.Error ArmFull.exception} {t : St} (hp : p s = .error e t) :
    EStateM.tryCatch p h s = h e t := by
  simp only [EStateM.tryCatch, hp]
  rfl

theorem side_append {cls : AccCls} : ∀ (a b : List Sail.ConcurrencyInterfaceV1.Event) (m1 m2 : Mem),
    Side cls m1 m2 (a ++ b) ↔
      Side cls m1 m2 a ∧ Side cls (replayWrites a m1) (replayWrites a m2) b
  | [], b, m1, m2 => by simp [Side, replayWrites]
  | e :: a, b, m1, m2 => by
    simp only [List.cons_append, Side]
    rw [side_append a b]
    simp [replayWrites, and_assoc]

/-- Every `.memRead` in `es` is unclassified under `armCls`. -/
@[expose] def UnclassifiedReads (es : List Sail.ConcurrencyInterfaceV1.Event) : Prop :=
  ∀ pa n va kd tag,
    Sail.ConcurrencyInterfaceV1.Event.memRead pa n va kd tag ∈ es → (armCls kd).isSome = false

theorem unclassifiedReads_append {a b : List Sail.ConcurrencyInterfaceV1.Event} :
    UnclassifiedReads (a ++ b) ↔ UnclassifiedReads a ∧ UnclassifiedReads b := by
  constructor
  · intro h
    exact ⟨fun pa n va kd tag hm => h pa n va kd tag (List.mem_append_left b hm),
           fun pa n va kd tag hm => h pa n va kd tag (List.mem_append_right a hm)⟩
  · rintro ⟨ha, hb⟩ pa n va kd tag hm
    rcases List.mem_append.mp hm with h | h
    · exact ha pa n va kd tag h
    · exact hb pa n va kd tag h

/-- `p` is `MemReify`, and whenever `Side armCls m s.mem` holds on `p {s with mem := m}` and
`p s` only performs unclassified reads, `p {s with mem := m}` agrees with `p s` up to memory. -/
@[expose] def SideSync {α : Type} (p : M α) : Prop :=
  MemReify p ∧
  ∀ (s : St) (m : Mem),
    Side armCls m s.mem (newEvents {s with mem := m} (p {s with mem := m})) →
    UnclassifiedReads (newEvents s (p s)) →
    p {s with mem := m} = withMem (replayWrites (newEvents s (p s)) m) (p s)

theorem SideSync.of_pure {α : Type} (p : M α)
    (same : ∀ s : St, (finSt (p s)).events = s.events ∧ (finSt (p s)).mem = s.mem)
    (ignore : ∀ (s : St) (m : Mem), p {s with mem := m} = withMem m (p s)) : SideSync p := by
  refine ⟨MemReify.of_same p same, fun s m _ _ => ?_⟩
  have h : newEvents s (p s) = [] := newEvents_of (d := []) (by rw [(same s).1, List.append_nil])
  rw [h]
  exact ignore s m

theorem ss_pure {α : Type} (a : α) : SideSync (pure a : M α) :=
  SideSync.of_pure _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)

theorem ss_throw {α : Type} (e : Sail.Error ArmFull.exception) :
    SideSync (EStateM.throw e : M α) :=
  SideSync.of_pure _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)

theorem ss_readReg {α : Type} (r : RegisterRef ArmFull.Regs α) : SideSync (readReg r : M α) :=
  SideSync.of_pure _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)

theorem ss_writeReg {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α) :
    SideSync (writeReg r v : M PUnit) :=
  SideSync.of_pure _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)

theorem ss_occ (n : Nat) : SideSync (occLabel n : M ChoiceLabel) :=
  SideSync.of_pure _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)

theorem ss_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) :
    SideSync (PreSail.chooseAt q l : M q.reflect) :=
  SideSync.of_pure _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)

theorem ss_choose (q : Sail.Primitive) : SideSync (PreSail.choose q : M q.reflect) :=
  SideSync.of_pure _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)

theorem ss_log (e : Sail.ConcurrencyInterfaceV1.Event) (solo : soloEvent e = true) :
    SideSync (PreSail.logEvent e : M Unit) := by
  refine ⟨mr_log e solo, fun s m _ _ => ?_⟩
  have h : newEvents s ((PreSail.logEvent e : M Unit) s) = [e] :=
    newEvents_of (d := [e]) (by simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, finSt])
  rw [h]
  have hne : applyEvent m e = m := by
    cases e <;> simp_all [soloEvent, applyEvent]
  simp [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    withMem, replayWrites, hne]

theorem ss_memRead {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    SideSync (PreSail.sail_mem_read req : M _) := by
  refine ⟨mr_memRead req, fun s m hside huncls => ?_⟩
  have hrl := (rl_memRead req).2 s m
  let ev : Sail.ConcurrencyInterfaceV1.Event :=
    .memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag
  have hnev : ∀ x : St, newEvents x ((PreSail.sail_mem_read req : M _) x) = [ev] := by
    intro x
    obtain ⟨d, e, _⟩ := mr_memRead req x
    rw [newEvents_of e]
    let x1 : St := {x with events := x.events.push ev}
    have unf : (PreSail.sail_mem_read req : M _) x =
        ((PreSail.logEvent ev : M Unit) >>= fun _ =>
          (PreSail.readBytes (ue := ArmFull.exception) n req.pa.toNat : M _) >>=
            fun v => pure (.Ok v)) x := rfl
    rw [unf, bind_ok (rfl : (PreSail.logEvent ev : M Unit) x = .ok () x1)] at e
    rcases PreSail.readBytes_state (ue := ArmFull.exception) n req.pa.toNat x1 with
      ⟨v, hv⟩ | ⟨er, he⟩
    · rw [bind_ok hv] at e
      have : x1.events.toList = x.events.toList ++ d := e
      simpa [x1] using this.symm
    · rw [bind_err he] at e
      have : x1.events.toList = x.events.toList ++ d := e
      simpa [x1] using this.symm
  rw [hnev {s with mem := m}] at hside
  rw [hnev s] at huncls
  have hu : (armCls req.access_kind).isSome = false :=
    huncls req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag (List.mem_singleton_self _)
  have hagree : ReadsAgree s.mem m (newEvents s ((PreSail.sail_mem_read req : M _) s)) := by
    rw [hnev s]
    refine ⟨?_, trivial⟩
    intro i hi
    have h1 := hside.1
    cases hkd : req.access_kind with
    | AK_ifetch u =>
      simp only [ev, hkd] at h1
      exact (h1 i hi).symm
    | _ =>
      simp only [ev, hkd] at h1
      rw [hkd] at hu
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at h1
      exact (h1 i hi).symm
  exact hrl hagree

theorem ss_memWrite {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    SideSync (PreSail.sail_mem_write req : M _) := by
  refine ⟨mr_memWrite req, fun s m _ _ => ?_⟩
  have hrl := (rl_memWrite req).2 s m
  let ev : Sail.ConcurrencyInterfaceV1.Event :=
    .memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag
  have hnev : newEvents s ((PreSail.sail_mem_write req : M _) s) = [ev] := by
    obtain ⟨d, e, _⟩ := mr_memWrite req s
    rw [newEvents_of e]
    unfold PreSail.sail_mem_write at e
    cases hv : req.value with
    | none =>
      simp [hv, PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
        bind, EStateM.bind, pure, EStateM.pure, finSt] at e
      simpa [ev, hv] using e.symm
    | some v =>
      simp only [hv, PreSail.logEvent, PreSail.writeBytes, modify, modifyGet,
        MonadStateOf.modifyGet, EStateM.modifyGet, bind, EStateM.bind] at e
      rw [forM_insert] at e
      simp [pure, EStateM.pure, finSt] at e
      simpa [ev, hv] using e.symm
  apply hrl
  rw [hnev]
  exact ⟨trivial, trivial⟩

theorem ss_bind {α β : Type} (p : M α) (f : α → M β) (hp : SideSync p) (hf : ∀ a, SideSync (f a)) :
    SideSync (p >>= f) := by
  refine ⟨mr_bind p f hp.1 (fun a => (hf a).1), fun s m hside huncls => ?_⟩
  let s1 : St := {s with mem := m}
  obtain ⟨dp, hep, hmp⟩ := hp.1 s
  have hnp : newEvents s (p s) = dp := newEvents_of hep
  obtain ⟨dp1, hep1, _⟩ := hp.1 s1
  have hnp1 : newEvents s1 (p s1) = dp1 := newEvents_of hep1
  have hside_p : Side armCls m s.mem (newEvents s1 (p s1)) := by
    rw [hnp1]
    cases hp1 : p s1 with
    | error e t1 =>
      rw [bind_err hp1] at hside
      rw [← hnp1, hp1]; exact hside
    | ok a1 t1 =>
      rw [bind_ok hp1] at hside
      obtain ⟨df1, hef1, _⟩ := (hf a1).1 t1
      rw [hp1] at hep1
      dsimp only [finSt] at hep1
      have htot1 : (finSt (f a1 t1)).events.toList = s1.events.toList ++ (dp1 ++ df1) := by
        rw [hef1, hep1, List.append_assoc]
      have hntot1 : newEvents s1 (f a1 t1) = dp1 ++ df1 := newEvents_of htot1
      rw [hntot1, side_append] at hside
      exact hside.1
  have huncls_p : UnclassifiedReads (newEvents s (p s)) := by
    rw [hnp]
    cases hps : p s with
    | error e t =>
      rw [bind_err hps] at huncls
      rw [← hnp, hps]; exact huncls
    | ok a t =>
      rw [bind_ok hps] at huncls
      obtain ⟨df, hef, _⟩ := (hf a).1 t
      rw [hps] at hep
      dsimp only [finSt] at hep
      have htot : (finSt (f a t)).events.toList = s.events.toList ++ (dp ++ df) := by
        rw [hef, hep, List.append_assoc]
      have hntot : newEvents s (f a t) = dp ++ df := newEvents_of htot
      rw [hntot, unclassifiedReads_append] at huncls
      exact huncls.1
  have hpeq := hp.2 s m hside_p huncls_p
  rw [hnp] at hpeq
  cases hps : p s with
  | error e t =>
    rw [hps] at hpeq hnp
    rw [bind_err hpeq, bind_err hps]
    dsimp only [withMem]
    change EStateM.Result.error e {t with mem := replayWrites dp m} = EStateM.Result.error e {t with mem := replayWrites (newEvents s (EStateM.Result.error (α := α) e t)) m}
    rw [hnp]
  | ok a t =>
    rw [hps] at hpeq hep hmp
    dsimp only [finSt] at hep hmp
    rw [bind_ok hpeq] at hside ⊢
    rw [bind_ok hps] at huncls ⊢
    obtain ⟨df, hef, _⟩ := (hf a).1 t
    have htot : (finSt (f a t)).events.toList = s.events.toList ++ (dp ++ df) := by
      rw [hef, hep, List.append_assoc]
    have hntot : newEvents s (f a t) = dp ++ df := newEvents_of htot
    have hnf : newEvents t (f a t) = df := newEvents_of hef
    rw [hntot, unclassifiedReads_append] at huncls
    have huncls_f : UnclassifiedReads (newEvents t (f a t)) := by rw [hnf]; exact huncls.2
    obtain ⟨df1, hef1, _⟩ := (hf a).1 {t with mem := replayWrites dp m}
    have htot1 : (finSt (f a {t with mem := replayWrites dp m})).events.toList =
        s1.events.toList ++ (dp ++ df1) := by
      rw [hef1]; change t.events.toList ++ df1 = s.events.toList ++ (dp ++ df1)
      rw [hep, List.append_assoc]
    have hntot1 : newEvents s1 (f a {t with mem := replayWrites dp m}) = dp ++ df1 :=
      newEvents_of htot1
    have hnf1 : newEvents {t with mem := replayWrites dp m} (f a {t with mem := replayWrites dp m}) =
        df1 := newEvents_of hef1
    rw [hntot1, side_append] at hside
    have hside_f : Side armCls (replayWrites dp m) t.mem
        (newEvents {t with mem := replayWrites dp m} (f a {t with mem := replayWrites dp m})) := by
      rw [hnf1, hmp]; exact hside.2
    have hfeq := (hf a).2 t (replayWrites dp m) hside_f huncls_f
    rw [hnf] at hfeq
    rw [hfeq, hntot, replayWrites_append]

theorem ss_tryCatch {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α)
    (hp : SideSync p) (hh : ∀ e, SideSync (h e)) : SideSync (EStateM.tryCatch p h) := by
  refine ⟨mr_tryCatch p h hp.1 (fun e => (hh e).1), fun s m hside huncls => ?_⟩
  let s1 : St := {s with mem := m}
  obtain ⟨dp, hep, hmp⟩ := hp.1 s
  have hnp : newEvents s (p s) = dp := newEvents_of hep
  obtain ⟨dp1, hep1, _⟩ := hp.1 s1
  have hnp1 : newEvents s1 (p s1) = dp1 := newEvents_of hep1
  have hside_p : Side armCls m s.mem (newEvents s1 (p s1)) := by
    rw [hnp1]
    cases hp1 : p s1 with
    | ok a1 t1 =>
      rw [tryCatch_ok hp1] at hside
      rw [← hnp1, hp1]; exact hside
    | error e1 t1 =>
      rw [tryCatch_err hp1] at hside
      obtain ⟨dh1, heh1, _⟩ := (hh e1).1 t1
      rw [hp1] at hep1
      dsimp only [finSt] at hep1
      have htot1 : (finSt (h e1 t1)).events.toList = s1.events.toList ++ (dp1 ++ dh1) := by
        rw [heh1, hep1, List.append_assoc]
      have hntot1 : newEvents s1 (h e1 t1) = dp1 ++ dh1 := newEvents_of htot1
      rw [hntot1, side_append] at hside
      exact hside.1
  have huncls_p : UnclassifiedReads (newEvents s (p s)) := by
    rw [hnp]
    cases hps : p s with
    | ok a t =>
      rw [tryCatch_ok hps] at huncls
      rw [← hnp, hps]; exact huncls
    | error e t =>
      rw [tryCatch_err hps] at huncls
      obtain ⟨dh, heh, _⟩ := (hh e).1 t
      rw [hps] at hep
      dsimp only [finSt] at hep
      have htot : (finSt (h e t)).events.toList = s.events.toList ++ (dp ++ dh) := by
        rw [heh, hep, List.append_assoc]
      have hntot : newEvents s (h e t) = dp ++ dh := newEvents_of htot
      rw [hntot, unclassifiedReads_append] at huncls
      exact huncls.1
  have hpeq := hp.2 s m hside_p huncls_p
  rw [hnp] at hpeq
  cases hps : p s with
  | ok a t =>
    rw [hps] at hpeq hnp
    rw [tryCatch_ok hpeq, tryCatch_ok hps]
    dsimp only [withMem]
    rw [hnp]
  | error e t =>
    rw [hps] at hpeq hep hmp
    dsimp only [finSt] at hep hmp
    rw [tryCatch_err hpeq] at hside ⊢
    rw [tryCatch_err hps] at huncls ⊢
    obtain ⟨dh, heh, _⟩ := (hh e).1 t
    have htot : (finSt (h e t)).events.toList = s.events.toList ++ (dp ++ dh) := by
      rw [heh, hep, List.append_assoc]
    have hntot : newEvents s (h e t) = dp ++ dh := newEvents_of htot
    have hnh : newEvents t (h e t) = dh := newEvents_of heh
    rw [hntot, unclassifiedReads_append] at huncls
    have huncls_h : UnclassifiedReads (newEvents t (h e t)) := by rw [hnh]; exact huncls.2
    obtain ⟨dh1, heh1, _⟩ := (hh e).1 {t with mem := replayWrites dp m}
    have htot1 : (finSt (h e {t with mem := replayWrites dp m})).events.toList =
        s1.events.toList ++ (dp ++ dh1) := by
      rw [heh1]; change t.events.toList ++ dh1 = s.events.toList ++ (dp ++ dh1)
      rw [hep, List.append_assoc]
    have hntot1 : newEvents s1 (h e {t with mem := replayWrites dp m}) = dp ++ dh1 :=
      newEvents_of htot1
    have hnh1 : newEvents {t with mem := replayWrites dp m} (h e {t with mem := replayWrites dp m}) =
        dh1 := newEvents_of heh1
    rw [hntot1, side_append] at hside
    have hside_h : Side armCls (replayWrites dp m) t.mem
        (newEvents {t with mem := replayWrites dp m} (h e {t with mem := replayWrites dp m})) := by
      rw [hnh1, hmp]; exact hside.2
    have hheq := (hh e).2 t (replayWrites dp m) hside_h huncls_h
    rw [hnh] at hheq
    rw [hheq, hntot, replayWrites_append]

theorem sideSyncClosed : ClosedOnMem @SideSync (fun e => soloEvent e = true) where
  pure := ss_pure
  bind := ss_bind
  throw := ss_throw
  readReg := ss_readReg
  writeReg := ss_writeReg
  logEvent := ss_log
  occLabel := ss_occ
  chooseAt := ss_chooseAt
  choose := ss_choose
  memRead := ss_memRead
  memWrite := ss_memWrite
  tryCatch := ss_tryCatch

end IsaWitness.Std.MemModel.Bridge.WalkDisj
