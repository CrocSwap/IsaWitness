module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Decode.SimdRouting
public import IsaWitness.ModelIface.Decode.Raise.Kit

/-! S7c: the first decode clause whose guard passes decides the outcome. If every such clause ends
(`Ends`) once selected, a run of decode segments either falls through to its tail or ends. -/
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting

namespace IsaWitness.ModelIface.Decode.Raise

/-- The clause `a` ends for `word` from `s` whenever its guard passes. -/
@[expose] public def ArmEnds (word : BitVec 32) (s : State) (a : Arm) : Prop :=
  a.route.guard.test word = true →
    Ends a.execute { s with regs := Register.SEE.set a.route.see s.regs }

/-- An outcome of `m'` from the `SEE`-written state is an outcome of `m` from the state before
the write, when `m` ends with every error `m'` ends with there. -/
public theorem Ends.unsee {α β : Type} {m : SailM α} {m' : SailM β} {s : State} {n : Int}
    (h : ∀ x t, m' { s with regs := Register.SEE.set n s.regs } = .error x t → m s = .error x t)
    (e : Ends m' { s with regs := Register.SEE.set n s.regs }) : Ends m s := by
  rcases e with ⟨x, t, he, cls⟩ | ⟨hb, u, hu, x, t, he, hu'⟩
  · exact Or.inl ⟨x, t, h _ _ he, cls⟩
  · exact Or.inr ⟨by rw [← btiFault_see s n]; exact hb, u, latched_unsee s u n hu, x, t, h _ _ he,
      hu'⟩

/-- An outcome of `m'` from `s` is an outcome of `m`, when `m` ends with every error `m'` ends
with there. -/
public theorem Ends.congr {α β : Type} {m : SailM α} {m' : SailM β} {s : State}
    (h : ∀ x t, m' s = .error x t → m s = .error x t) (e : Ends m' s) : Ends m s := by
  rcases e with ⟨x, t, he, cls⟩ | ⟨hb, u, hu, x, t, he, hu'⟩
  · exact Or.inl ⟨x, t, h _ _ he, cls⟩
  · exact Or.inr ⟨hb, u, hu, x, t, h _ _ he, hu'⟩

/-- Every outcome is an error. -/
public theorem Ends.err {α : Type} {m : SailM α} {s : State} (e : Ends m s) :
    ∃ x t, m s = .error x t := by
  rcases e with ⟨x, t, he, _⟩ | ⟨_, _, _, x, t, he, _⟩
  · exact ⟨_, t, he⟩
  · exact ⟨x, t, he⟩

theorem segment_first (word : BitVec 32) (arms : List Arm) (s : State)
    (good : ∀ a ∈ arms, ArmEnds word s a) :
    runSegment word arms s = .ok true s ∨ Ends (runSegment word arms) s := by
  rw [runSegment_select]
  cases hf : arms.find? (fun arm => arm.route.matches word (Register.SEE.get s.regs)) with
  | none => exact Or.inl rfl
  | some a =>
    right
    have mem := List.mem_of_find?_eq_some hf
    have sel := List.find?_some hf
    have test : a.route.guard.test word = true := by
      simp only [Route.matches, Bool.and_eq_true] at sel
      exact sel.1
    refine Ends.unsee (n := a.route.see) (m' := a.execute) ?_ (good a mem test)
    intro x t he
    rw [runSegment_select, hf]
    show runArm a s = _
    unfold runArm
    rw [he]

/-- A run of segments whose selected clauses end either falls through to its tail or ends. -/
public theorem segments_first (tail : SailM Unit) (word : BitVec 32) (s : State) :
    ∀ blocks : List (List Arm), (∀ arms ∈ blocks, ∀ a ∈ arms, ArmEnds word s a) →
      runSegments tail (blocks.map (runSegment word)) s = tail s ∨
        Ends (runSegments tail (blocks.map (runSegment word))) s
  | [], _ => Or.inl rfl
  | arms :: rest, good => by
    rcases segment_first word arms s (good arms List.mem_cons_self) with skip | e
    · have step : runSegments tail ((arms :: rest).map (runSegment word)) s =
          runSegments tail (rest.map (runSegment word)) s := by
        simp only [List.map_cons, runSegments, bind, EStateM.bind, skip, ↓reduceIte]
      rw [step]
      rcases segments_first tail word s rest (fun a h => good a (List.mem_cons_of_mem _ h))
        with r | r
      · exact Or.inl r
      · exact Or.inr (Ends.congr (fun x t he => by rw [step]; exact he) r)
    · right
      refine Ends.congr ?_ e
      intro x t he
      simp only [List.map_cons, runSegments, bind, EStateM.bind, he]

/-- If every clause ends once selected and the tail ends, the run of segments ends. -/
public theorem segments_ends (tail : SailM Unit) (word : BitVec 32) (s : State)
    (blocks : List (List Arm)) (good : ∀ arms ∈ blocks, ∀ a ∈ arms, ArmEnds word s a)
    (ht : Ends tail s) : Ends (runSegments tail (blocks.map (runSegment word))) s := by
  rcases segments_first tail word s blocks good with h | h
  · exact Ends.congr (fun x t he => by rw [h]; exact he) ht
  · exact h

end IsaWitness.ModelIface.Decode.Raise
