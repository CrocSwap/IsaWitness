module
public import IsaWitness.Std.Arch.Memory.Defs.CallPlan
public import IsaWitness.Std.Arch.Memory.Defs.PlanLocality
public import IsaWitness.Std.Arch.L1.BaseStatus

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.L1` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.L1`). -/

public section

namespace IsaWitness.Std.Mem.Store
open ArmFull IsaWitness.Std IsaWitness.Std.Translate

/-- L1 evidence for the scoped plain and ordered data-memory calls. -/
def MemoryL1 : Prop :=
  SingleStore ∧ SingleLoad ∧ MemSet2Plan ∧ MemRead2Plan ∧
    WriteCallPlan ∧ ReadCallPlan ∧ StoreLocality' ∧ StorePlanLocality ∧ TranslateMemCongr ∧
    (∀ (ee : Bool) (plan : List (Nat × Option LeafUpdate)) (n key : Nat)
      (mem : Std.ExtHashMap Nat (BitVec 8)),
      (∀ u ∈ plan.filterMap Prod.snd, ∀ i < 8, key ≠ u.addr + i) →
      (planUpd ee plan mem n).get? key = mem.get? key)

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std

end IsaWitness.Std
