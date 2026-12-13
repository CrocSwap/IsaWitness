/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Defs.LeakFacts
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.DataVATraceV3

@[expose] public noncomputable section
/-! # IsaWitness.ModelIface.Step.Leak.Internal.LeakFetchND

NEW (SPRINT-90, D809/D827, cycle-design): proofs of the LeakFacts FetchND fields, verbatim from v10
FetchND/Fetch and FetchND/MappedV3 (branch boss-restore/evidence). The V2 helpers are the V3 ones
with `dataVATraceV2`. Small Arch-side facts the v10 proofs cite (`UserView.ifetchKind`) are
re-proved here, privately: Step cannot import the Arch modules. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Leak
open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.UserView (fetchAccess)
set_option autoImplicit false

namespace IsaWitness.Std.Leak.LeakInst.V3
open IsaWitness.Std.Leak.FetchND.V3 (NoData)
open IsaWitness.Std.Leak.FetchND (fin)
variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem dataVATraceV3_nil : dataVATraceV3 [] = [] := rfl
private theorem dataVATraceV3_append (a b : List Event) :
    dataVATraceV3 (a ++ b) = dataVATraceV3 a ++ dataVATraceV3 b := by
  unfold dataVATraceV3; exact List.filterMap_append

private theorem noData_iff {α : Type} (p : M α) :
    NoData p ↔ ∀ s : St, ∃ δ : List Event, (fin (p s)).events.toList = s.events.toList ++ δ ∧
      dataVATraceV3 δ = [] := by
  unfold NoData; exact Iff.rfl

/-- A run that keeps the event log. -/
private theorem of_events_eq {α : Type} (p : M α) (h : ∀ s : St, (fin (p s)).events = s.events) :
    NoData p :=
  (noData_iff p).2 fun s => ⟨[], by rw [h s, List.append_nil], dataVATraceV3_nil⟩

private theorem pureN {α : Type} (a : α) : NoData (pure a : M α) := of_events_eq _ (fun _ => rfl)
private theorem logEventN (e : Event) (h : dataVATraceV3 [e] = []) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit) :=
  (noData_iff _).2 fun s => ⟨[e], by show (s.events.push e).toList = _; exact Array.toList_push .., h⟩

private theorem bindN {α β : Type} (p : M α) (f : α → M β) (hp : NoData p)
    (hf : ∀ a, NoData (f a)) : NoData (p >>= f) := by
  rw [noData_iff] at hp ⊢
  intro s
  obtain ⟨δ1, h1, t1⟩ := hp s
  simp only [Bind.bind, EStateM.bind]
  revert h1
  cases p s with
  | ok a s₁ =>
    intro h1
    obtain ⟨δ2, h2, t2⟩ := (noData_iff _).1 (hf a) s₁
    exact ⟨δ1 ++ δ2, by rw [h2, show s₁.events.toList = s.events.toList ++ δ1 from h1,
      List.append_assoc], by rw [dataVATraceV3_append, t1, t2]; rfl⟩
  | error e s₁ => intro h1; exact ⟨δ1, h1, t1⟩

private theorem readBytesN (n a : Nat) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.readBytes n a : M ((BitVec (8 * n)) × Option Bool)) := by
  refine of_events_eq _ (fun s => ?_)
  rcases Sail.ConcurrencyInterfaceV1.PreSail.readBytes_state (ue := ArmFull.exception) n a s with
    ⟨v, hv⟩ | ⟨e, he⟩
  · rw [hv]; rfl
  · rw [he]; rfl

/-- A memory read whose access kind is not an explicit data access. -/
theorem memReadN {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (h : isExplicitV3 req.access_kind = false) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read
  refine bindN _ _ (logEventN _ ?_) (fun _ => bindN _ _ (readBytesN _ _) (fun _ => pureN _))
  simp [dataVATraceV3, h]

theorem physMemReadN (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor)
    (ti : Option TranslationInfo) (hk : isExplicitV3 (AccessDescriptor_to_Access_kind accdesc) = false)
    (hmm : isMMIO desc.paddress.address.toNat = false) : NoData (PhysMemRead desc size accdesc ti) := by
  obtain ⟨gic, uart⟩ := Bool.or_eq_false_iff.mp hmm
  have hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    Mem.Store.slice_ne _ _ (beq_eq_false_iff_ne.mp gic)
  have hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    Mem.Store.slice_ne _ _ (beq_eq_false_iff_ne.mp uart)
  have hG' : ((size ≥b 4) && (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false := by
    rw [hG, Bool.and_false]
  unfold PhysMemRead
  dsimp only
  split
  · next hc => exact absurd (hG'.symm.trans hc) Bool.false_ne_true
  split
  · next hc => exact absurd (hU.symm.trans hc) Bool.false_ne_true
  exact bindN _ _ (memReadN _ hk) (fun _ => pureN _)

end IsaWitness.Std.Leak.LeakInst.V3

namespace IsaWitness.Std.Leak.LeakInst.V2
open IsaWitness.Std.Leak.FetchND (NoData fin)
variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem dataVATraceV2_nil : dataVATraceV2 [] = [] := rfl
private theorem dataVATraceV2_append (a b : List Event) :
    dataVATraceV2 (a ++ b) = dataVATraceV2 a ++ dataVATraceV2 b := by
  unfold dataVATraceV2; exact List.filterMap_append

private theorem noData_iff {α : Type} (p : M α) :
    NoData p ↔ ∀ s : St, ∃ δ : List Event, (fin (p s)).events.toList = s.events.toList ++ δ ∧
      dataVATraceV2 δ = [] := by
  unfold NoData; exact Iff.rfl

/-- A run that keeps the event log. -/
private theorem of_events_eq {α : Type} (p : M α) (h : ∀ s : St, (fin (p s)).events = s.events) :
    NoData p :=
  (noData_iff p).2 fun s => ⟨[], by rw [h s, List.append_nil], dataVATraceV2_nil⟩

private theorem pureN {α : Type} (a : α) : NoData (pure a : M α) := of_events_eq _ (fun _ => rfl)
private theorem logEventN (e : Event) (h : dataVATraceV2 [e] = []) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit) :=
  (noData_iff _).2 fun s => ⟨[e], by show (s.events.push e).toList = _; exact Array.toList_push .., h⟩

private theorem bindN {α β : Type} (p : M α) (f : α → M β) (hp : NoData p)
    (hf : ∀ a, NoData (f a)) : NoData (p >>= f) := by
  rw [noData_iff] at hp ⊢
  intro s
  obtain ⟨δ1, h1, t1⟩ := hp s
  simp only [Bind.bind, EStateM.bind]
  revert h1
  cases p s with
  | ok a s₁ =>
    intro h1
    obtain ⟨δ2, h2, t2⟩ := (noData_iff _).1 (hf a) s₁
    exact ⟨δ1 ++ δ2, by rw [h2, show s₁.events.toList = s.events.toList ++ δ1 from h1,
      List.append_assoc], by rw [dataVATraceV2_append, t1, t2]; rfl⟩
  | error e s₁ => intro h1; exact ⟨δ1, h1, t1⟩

private theorem readBytesN (n a : Nat) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.readBytes n a : M ((BitVec (8 * n)) × Option Bool)) := by
  refine of_events_eq _ (fun s => ?_)
  rcases Sail.ConcurrencyInterfaceV1.PreSail.readBytes_state (ue := ArmFull.exception) n a s with
    ⟨v, hv⟩ | ⟨e, he⟩
  · rw [hv]; rfl
  · rw [he]; rfl

/-- A memory read whose access kind is not an explicit data access. -/
theorem memReadN {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (h : isExplicitV2 req.access_kind = false) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read
  refine bindN _ _ (logEventN _ ?_) (fun _ => bindN _ _ (readBytesN _ _) (fun _ => pureN _))
  simp [dataVATraceV2, h]

theorem physMemReadN (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor)
    (ti : Option TranslationInfo) (hk : isExplicitV2 (AccessDescriptor_to_Access_kind accdesc) = false)
    (hmm : isMMIO desc.paddress.address.toNat = false) : NoData (PhysMemRead desc size accdesc ti) := by
  obtain ⟨gic, uart⟩ := Bool.or_eq_false_iff.mp hmm
  have hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    Mem.Store.slice_ne _ _ (beq_eq_false_iff_ne.mp gic)
  have hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    Mem.Store.slice_ne _ _ (beq_eq_false_iff_ne.mp uart)
  have hG' : ((size ≥b 4) && (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false := by
    rw [hG, Bool.and_false]
  unfold PhysMemRead
  dsimp only
  split
  · next hc => exact absurd (hG'.symm.trans hc) Bool.false_ne_true
  split
  · next hc => exact absurd (hU.symm.trans hc) Bool.false_ne_true
  exact bindN _ _ (memReadN _ hk) (fun _ => pureN _)

end IsaWitness.Std.Leak.LeakInst.V2

namespace IsaWitness.Std.Leak.LeakInst

/-- v10 `UserView.ifetchKind` (Fetch/Internal/Fetch.lean, private there), re-proved: Step cannot
import the Arch-side class field. -/
private theorem ifetchKind {acc : AccessDescriptor} (access : accessOf acc true = fetchAccess) :
    acc.acctype = .AccessType_IFETCH := by
  have fetch := congrArg Access.fetch access
  change (acc.acctype == .AccessType_IFETCH) = true at fetch
  cases kind : acc.acctype
  all_goals first | rfl | (rw [kind] at fetch; cases fetch)

theorem ifetch_kind_nonExplicitV3 {acc : AccessDescriptor} (access : accessOf acc true = fetchAccess) :
    isExplicitV3 (AccessDescriptor_to_Access_kind acc) = false := by
  have kind := ifetchKind access
  unfold AccessDescriptor_to_Access_kind
  rw [kind]
  rfl

theorem ifetch_kind_nonExplicitV2 {acc : AccessDescriptor} (access : accessOf acc true = fetchAccess) :
    isExplicitV2 (AccessDescriptor_to_Access_kind acc) = false := by
  have kind := ifetchKind access
  unfold AccessDescriptor_to_Access_kind
  rw [kind]
  rfl

end IsaWitness.Std.Leak.LeakInst
