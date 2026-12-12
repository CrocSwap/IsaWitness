module
public import IsaWitness.Std.Cycle.Proof.ZeroPhysicalImage
public import IsaWitness.Std.Release.Premises.AsyncWrites
import all IsaWitness.Std.Release.Premises.AsyncCode
import all IsaWitness.Std.Release.Premises.AsyncRun
import all IsaWitness.Std.Release.Premises.DefsV2357S
import all IsaWitness.Std.Release.Premises.Defs
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section



variable {s t : State} {base : BitVec 56} {n : Nat} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (z : Leak.ZeroImage base n s t)
include z

theorem WalkBytesKept.of_zero
    (desc : ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads,
      ∀ i < 8, ∀ j < n, a + i ≠ (base + BitVec.ofNat 56 j).toNat) :
    WalkBytesKept s t va acc c := by
  intro a ha i hi
  simp only [Std.ExtHashMap.get?_eq_getElem?]
  exact z.2.1 _ (desc a ha i hi)

theorem CodeBytesKept.of_zero
    (code : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ∀ i < 4, ∀ j < n, pa + i ≠ (base + BitVec.ofNat 56 j).toNat) :
    CodeBytesKept s t c acc := by
  intro alt ha pa a g p ok i hi
  simp only [Std.ExtHashMap.get?_eq_getElem?]
  exact z.2.1 _ (code alt ha pa a g p ok i hi)

variable (desc : ∀ a ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).reads,
      ∀ i < 8, ∀ j < n, a + i ≠ (base + BitVec.ofNat 56 j).toNat)
    (code : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ∀ i < 4, ∀ j < n, pa + i ≠ (base + BitVec.ofNat 56 j).toNat)
include desc code

theorem RunPremises.of_zero (h : RunPremises s c acc) :
    ∃ a, accessOf a true = accessOf acc true ∧ RunPremises t c a :=
  h.of_local_change z.2.2.1 (.of_zero z desc) (.of_zero z code)

theorem L1CycleStartPremises357S.of_zero {inv : InventoryWitnesses}
    (h : L1CycleStartPremises357S inv s c acc) (dbg : Debug.Off t) (ram : DataMemoryBacked t) :
    ∃ a, accessOf a true = accessOf acc true ∧ L1CycleStartPremises357S inv t c a :=
  h.of_local_memory z.2.2.1 (.of_zero z desc) (.of_zero z code) dbg ram

end
end IsaWitness.Std.Release
