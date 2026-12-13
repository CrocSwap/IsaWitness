module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.StoreLocal

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
theorem applyUpdate_get?_congr' (ee : Bool) (a b : Std.ExtHashMap Nat (BitVec 8))
    (update : Option LeafUpdate) (pa : Nat) (agree : a[pa]? = b[pa]?) :
    (applyUpdate ee a update)[pa]? = (applyUpdate ee b update)[pa]? := by
  cases update with
  | none => exact agree
  | some u =>
    unfold applyUpdate
    generalize List.range 8 = l
    induction l generalizing a b with
    | nil => exact agree
    | cons i l ih =>
      simp only [List.foldl_cons]
      apply ih
      simp only [Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · exact agree

end IsaWitness.Std.Mem.Store
