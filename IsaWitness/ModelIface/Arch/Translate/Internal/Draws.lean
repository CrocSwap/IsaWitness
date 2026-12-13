module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.Draws
import IsaWitness.ModelIface.Arch.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Translate.Internal.Bytes

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

theorem Quiet.pure {α : Type} (v : α) : Quiet (Pure.pure v : SailM α) := fun _ => ⟨v, rfl⟩

theorem Quiet.bind {α β : Type} {x : SailM α} {f : α → SailM β} (hx : Quiet x) (hf : ∀ a, Quiet (f
    a)) :
    Quiet (x >>= f) := by
  intro t
  obtain ⟨a, ha⟩ := hx t
  obtain ⟨b, hb⟩ := hf a t
  exact ⟨b, by simp only [Bind.bind, EStateM.bind, ha, hb]⟩

theorem Quiet.chooseAt (p : Primitive) (l : ChoiceLabel) :
    Quiet (PreSail.chooseAt p l : SailM p.reflect) := by
  intro t
  refine ⟨oracleChoiceSource.chooseAt p l t.choiceState, ?_⟩
  simp only [PreSail.chooseAt, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    Pure.pure, EStateM.pure]

theorem Quiet.pick {α : Type} (l : ChoiceLabel) (a : α) (as : List α) :
    Quiet (PreSail.internal_pick_at l (a :: as) : SailM α) := by
  simp only [PreSail.internal_pick_at]
  exact Quiet.bind (Quiet.chooseAt _ _) fun _ => Quiet.pure _

theorem Quiet.bv (l : ChoiceLabel) (n : Nat) : Quiet (undefined_bitvector_at l n : SailM (BitVec n))
    := by
  simp only [undefined_bitvector_at, PreSail.undefined_bitvector_at]
  exact Quiet.chooseAt _ _

theorem Quiet.physMemRetStatus (l : ChoiceLabel) : Quiet (undefined_PhysMemRetStatus l ()) := by
  unfold undefined_PhysMemRetStatus undefined_Fault undefined_ErrorState
  exact Quiet.bind (Quiet.pick _ _ _) fun _ => Quiet.bind (Quiet.bv _ _) fun _ =>
    Quiet.bind (Quiet.pick _ _ _) fun _ => Quiet.bind (Quiet.bv _ _) fun _ => Quiet.pure _

theorem Quiet.intAt (l : ChoiceLabel) : Quiet (undefined_int_at l () : SailM Int) := by
  simp only [undefined_int_at, PreSail.undefined_int_at]
  exact Quiet.chooseAt _ _

theorem Quiet.fullAddress (l : ChoiceLabel) : Quiet (undefined_FullAddress l ()) := by
  unfold undefined_FullAddress undefined_PASpace
  exact Quiet.bind (Quiet.pick _ _ _) fun _ => Quiet.bind (Quiet.bv _ _) fun _ => Quiet.pure _

theorem Quiet.boolAt (l : ChoiceLabel) : Quiet (undefined_bool_at l () : SailM Bool) := by
  simp only [undefined_bool_at, PreSail.undefined_bool_at]
  exact Quiet.chooseAt _ _

/-- Composes `Quiet` through binds of oracle draws. -/
macro "quiet_tac" : tactic => `(tactic| repeat (first
  | exact Quiet.pure
      _ | exact Quiet.bv _ _ | exact Quiet.intAt _ | exact Quiet.boolAt _ | exact Quiet.pick _ _ _
  | exact Quiet.fullAddress _ | exact Quiet.chooseAt _ _ | refine Quiet.bind ?_ (fun _ => ?_)))

theorem Quiet.ttwState (l : ChoiceLabel) : Quiet (undefined_TTWState l ()) := by
  unfold undefined_TTWState
  quiet_tac

theorem Quiet.eq {α : Type} {m : SailM α} (h : Quiet m) (t : State) : m t = .ok (h.val t) t :=
  Classical.choose_spec (h t)

end IsaWitness.Std.Translate.Proof
