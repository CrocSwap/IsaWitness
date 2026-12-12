module
import all IsaWitness.Std.Cycle.Proof.S3PartSeeRetryV2
import all IsaWitness.Std.Cycle.Defs.Defs
public import IsaWitness.Std.Cycle.AllForms
public import IsaWitness.Std.Cycle.Proof.S3PartSeeRetryV2
public import IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Cycle.Proof.S7Complete
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Base.Inventory.Defs

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- The only unsupported form is disjoint from every other form. It cannot
match the same word at a strictly higher SEE index than the first match. -/
public theorem retryTarget_full {w : BitVec 32} {f₀ f : Form}
    (first : classifyForm w = some f₀)
    (above : classifyFormAbove f₀.seeIndex w = some f) :
    (fullInventory f).isSome = true := by
  apply fullInventory_total
  intro hex
  have he : f = fsqrtForm := by simpa [excludedForms, fsqrtForm] using hex
  subst f
  have hm := List.find?_some first
  have ha := List.find?_some above
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  have hd := List.all_eq_true.mp fsqrt_disjoint_all f₀ (allForms_mem f₀)
  simp only [Bool.or_eq_true] at hd
  rcases hd with h | h
  · have eq := eq_fsqrt_of_isFsqrt h
    subst f₀
    exact (Int.lt_irrefl _ ha.1)
  · exact formsDisjoint_sound h w ⟨ha.2,hm⟩

/-- Every existing retry target has a witness, independently of the fetch path.
An absent target needs no inventory entry. -/
public theorem witnessedRetry_full (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) :
    WitnessedRetry fullInventory s c acc := by
  intro alt _ pa a g p _ f₀ f first above
  exact retryTarget_full first above

end IsaWitness.Std.Cycle.Proof
