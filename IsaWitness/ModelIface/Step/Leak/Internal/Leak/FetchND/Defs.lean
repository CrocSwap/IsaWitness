/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.Model.Closure.ND
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleExplicitV2
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleExplicitV2

/-!
# `NoData`: a run appends only non-data events (lane A census A49(b), decision 269)

`NoData p`: every run of `p` (ok or error) appends a list of events `δ` to the event log with
    `dataVATraceV2 δ = []`. No
appended event is an explicit (GPR / ASIMD) data access. The property is closed under the `ClosedND`
    primitives
(`Model/Closure/ND`). `#nd_gen root` proves it for every function reachable from `root` that does
    not reach memory, and
fails at any function that does. The memory sites take hand lemmas, conditional on the access kind
    (`FetchND/Prims`).
-/

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option Elab.async false

namespace IsaWitness.Std.Leak.FetchND
set_option autoImplicit false
open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.Kit.Closure.ND

public section

/-- The final state of a run, ok or error. -/
@[expose] def fin {ε α : Type} : EStateM.Result ε St α → St
  | .ok _ s => s
  | .error _ s => s

/-- Every run of `p` appends events with an empty explicit-data trace. -/
@[irreducible] def NoData {α : Type} (p : M α) : Prop :=
  ∀ s : St, ∃ δ : List Event, (fin (p s)).events.toList = s.events.toList ++ δ ∧ dataVATraceV2 δ =
      []

theorem noData_iff {α : Type} (p : M α) :
    NoData p ↔ ∀ s : St, ∃ δ : List Event, (fin (p s)).events.toList = s.events.toList ++ δ ∧
        dataVATraceV2 δ = [] :=
      by
  unfold NoData; exact Iff.rfl

/-- A run that keeps the event log. -/
theorem of_events_eq {α : Type} (p : M α) (h : ∀ s : St, (fin (p s)).events = s.events) : NoData p
    :=
  (noData_iff p).2 fun s => ⟨[], by rw [h s, List.append_nil], dataVATraceV2_nil⟩

theorem pureN {α : Type} (a : α) : NoData (pure a : M α) := of_events_eq _ (fun _ => rfl)
theorem throwN {α : Type} (e : Sail.Error ArmFull.exception) : NoData (EStateM.throw e : M α) :=
  of_events_eq _ (fun _ => rfl)
theorem readRegN {α : Type} (r : RegisterRef ArmFull.Regs α) : NoData (readReg r : M α) :=
  of_events_eq _ (fun _ => rfl)
theorem writeRegN {α : Type} (r : RegisterRef Regs α) (v : α) : NoData (writeReg r v : M PUnit) :=
  of_events_eq _ (fun _ => rfl)
theorem occLabelN (n : Nat) : NoData (occLabel n : M ChoiceLabel) := of_events_eq _ (fun _ => rfl)
theorem chooseAtN (q : Sail.Primitive) (l : ChoiceLabel) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect) :=
      of_events_eq _ (fun _ => rfl)

/-- Logging a non-memory event (translation start / end, exception entry): its explicit-data trace
    is empty. -/
theorem logEventN (e : Event) (h : dataVATraceV2 [e] = []) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit) :=
  (noData_iff _).2 fun s => ⟨[e],
                             by show (s.events.push e).toList = _; exact Array.toList_push .., h⟩

theorem takeExceptionN (f : Arch.fault) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.sail_take_exception f : M Unit) :=
  logEventN _ rfl
theorem translationStartN (ts : Arch.trans_start) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.sail_translation_start ts : M Unit) :=
  logEventN _ rfl
theorem translationEndN (te : Arch.trans_end) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.sail_translation_end te : M Unit) :=
  logEventN _ rfl

theorem bindN {α β : Type} (p : M α) (f : α → M β) (hp : NoData p) (hf : ∀ a, NoData (f a)) :
    NoData (p >>= f) := by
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

theorem tryCatchN {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α) (hp : NoData p)
    (hh : ∀ e, NoData (h e)) : NoData (EStateM.tryCatch p h : M α) := by
  rw [noData_iff] at hp ⊢
  intro s
  obtain ⟨δ1, h1, t1⟩ := hp s
  simp only [EStateM.tryCatch]
  revert h1
  cases p s with
  | ok a s₁ => intro h1; exact ⟨δ1, h1, t1⟩
  | error e s₁ =>
    intro h1
    obtain ⟨δ2, h2, t2⟩ := (noData_iff _).1 (hh e) s₁
    refine ⟨δ1 ++ δ2, ?_, by rw [dataVATraceV2_append, t1, t2]; rfl⟩
    show (fin (h e s₁)).events.toList = _
    rw [h2, show s₁.events.toList = s.events.toList ++ δ1 from h1, List.append_assoc]


/-- `readBytes` keeps the event log (it fails or succeeds in the same state). -/
theorem readBytesN (n a : Nat) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.readBytes n a : M ((BitVec (8 * n)) × Option Bool))
        :=
      by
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

theorem ndClosed : ClosedND @NoData where
  pure := pureN
  bind := bindN
  throw := throwN
  readReg := readRegN
  occLabel := occLabelN
  chooseAt := chooseAtN
  tryCatch := tryCatchN

end

macro "nd_free" : tactic => `(tactic| repeat' (first
  | nd_heads IsaWitness.Std.Leak.FetchND.ndClosed
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
     exact IsaWitness.Std.Leak.FetchND.writeRegN _ _)
  | (ev_head ArmFull.writeReg; exact IsaWitness.Std.Leak.FetchND.writeRegN _ _)
  | (ev_head ArmFull.ConcurrencyInterfaceV1.sail_take_exception;
     exact IsaWitness.Std.Leak.FetchND.takeExceptionN _)
  | (ev_head ArmFull.ConcurrencyInterfaceV1.sail_translation_start;
     exact IsaWitness.Std.Leak.FetchND.translationStartN _)
  | (ev_head ArmFull.ConcurrencyInterfaceV1.sail_translation_end;
     exact IsaWitness.Std.Leak.FetchND.translationEndN _)
  | ev_known IsaWitness.Std.Leak.FetchND.NdAuto
  | nd_prims IsaWitness.Std.Leak.FetchND.ndClosed
  | (ev_unfold_head)
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

macro "#nd_gen " root:ident : command =>
  `(#prop_gen $root IsaWitness.Std.Leak.FetchND.NoData IsaWitness.Std.Leak.FetchND.NdAuto by
    nd_free)

end IsaWitness.Std.Leak.FetchND
