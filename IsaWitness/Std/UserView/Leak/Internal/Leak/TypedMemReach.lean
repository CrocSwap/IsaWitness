module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemDefs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.Base.Run.Defs

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
public section

variable {s u t : State}

theorem Unchanged.refl (s : State) : Unchanged s s := ⟨rfl,rfl,rfl⟩

theorem Unchanged.trans (a : Unchanged s u) (b : Unchanged u t) : Unchanged s t :=
  ⟨b.mem.trans a.mem,b.tags.trans a.tags,b.events.trans a.events⟩

theorem Unchanged.delta (a : Unchanged s t) : eventDelta s t = [] :=
  eventDelta_of_append (by rw [a.events, List.append_nil])

theorem Reach.one (h : Step s t) : Reach s t := .step h (.refl _)

theorem Reach.trans (a : Reach s u) (b : Reach u t) : Reach s t := by
  induction a with
  | refl => exact b
  | step h _ ih => exact .step h (ih b)

theorem Reach.single (h : SingleStep s t) : Reach s t := .one (.single h)

theorem Reach.bump (s : State) (n : Nat) : Reach s (bumpState n s) :=
  .one (.pure ⟨rfl,rfl,rfl⟩ rfl)

theorem Reach.skip (s : State) (ks : List Nat) : Reach s (skipState ks s) := by
  induction ks generalizing s with
  | nil => exact .refl _
  | cons k ks ih => exact (Reach.bump s k).trans (ih (bumpState k s))

theorem Reach.user (s : State) (fp : Footprint) (g : Regs → Regs)
    (hf : fp.Frames g) (hu : ∀ l ∈ fp, isUserContentFootprintLoc l = true) :
    Reach s {s with regs := g s.regs} :=
  .one (.user ⟨rfl,rfl,rfl⟩ fp g hf hu rfl)

theorem Reach.see (s : State) (k : Int) : Reach s {s with regs := Register.SEE.set k s.regs} :=
  .one (.see ⟨rfl,rfl,rfl⟩ k rfl)

/-- Fold only at reached states. This permits control facts tied to the initial state. -/
theorem Reach.fold (path : Reach s t) {I : State → Prop} (start : I s)
    (next : ∀ {a b}, Reach s a → I a → Step a b → I b) : I t := by
  suffices ∀ {a b}, Reach a b → Reach s a → I a → I b from this path (.refl _) start
  intro a b h
  induction h with
  | refl => exact fun _ h => h
  | step step _ ih => exact fun pre ha => ih (pre.trans (.one step)) (next pre ha step)

/-- Only the actual memory and monitor operations require an event and tag summary.
All three bookkeeping cases are discharged directly. -/
theorem Reach.frame (path : Reach s t)
    (single : ∀ {a b}, Reach s a → SingleStep a b → EventsPrefix a b ∧ b.tags = a.tags)
    (setMon : ∀ {a b va} {n : Nat}, Reach s a → SizeOK n →
      AArch64_SetExclusiveMonitors va (n : Int) a = .ok () b → EventsPrefix a b ∧ b.tags = a.tags)
    (passMon : ∀ {a b va pass} {n : Nat}, Reach s a → SizeOK n →
      AArch64_ExclusiveMonitorsPass va (n : Int) a = .ok pass b → EventsPrefix a b ∧ b.tags = a.tags) :
    EventsPrefix s t ∧ t.tags = s.tags := by
  refine path.fold (I := fun u => EventsPrefix s u ∧ u.tags = s.tags) ⟨.refl _,rfl⟩ ?_
  intro a b pre prev step
  have cur : EventsPrefix a b ∧ b.tags = a.tags := by
    cases step with
    | single h => exact single pre h
    | setExclusive w h => exact setMon pre w h
    | exclusivePass w h => exact passMon pre w h
    | pure h _ | user h _ _ _ _ _ | see h _ _ => exact ⟨.of_eq h.events,h.tags⟩
  exact ⟨prev.1.trans cur.1,cur.2.trans prev.2⟩

/-- The register arms are inhabited, and even two SEE writes cannot insert events. -/
theorem see_chain_sat (s : State) (k l : Int) :
    ∃ u t, Step s u ∧ Step u t ∧ Reach s t ∧ Unchanged s t ∧ eventDelta s t = [] ∧
      t.regs = Register.SEE.set l (Register.SEE.set k s.regs) := by
  let u := {s with regs := Register.SEE.set k s.regs}
  let t := {u with regs := Register.SEE.set l u.regs}
  have a : Step s u := .see ⟨rfl,rfl,rfl⟩ k rfl
  have b : Step u t := .see ⟨rfl,rfl,rfl⟩ l rfl
  have stable : Unchanged s t := ⟨rfl,rfl,rfl⟩
  exact ⟨u,t,a,b,.step a (.one b),stable,stable.delta,rfl⟩

end
end IsaWitness.Std.Leak.TypedMem
