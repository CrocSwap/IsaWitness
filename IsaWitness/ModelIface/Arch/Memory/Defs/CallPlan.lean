module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.MemReadCrossPlan
public import IsaWitness.ModelIface.Arch.Memory.Internal.MemSet2D

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.CallPlan` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.CallPlan`). -/

@[expose] public noncomputable section

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate

/-- The generic read plan applies to both load constructors of the schema's memory vocabulary. -/
def ReadCallPlan : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair : Bool) (c : Cfg)
    (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc c → DataLoadAcc acc → MemPremises s →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) → (pair = true → n = 8 ∨ n = 16) →
    (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c) →
    readPlan s va n = some plan → PlanOk s va acc n plan →
    (∀ i < n, ((planUpd c.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome) →
    runVal (BigEndian acc.acctype) s = some false →
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true) →
    ∃ v t, (IsaWitness.Std.Call.mem (Mem.Call.readP va n acc pair)).run s = .ok v t ∧
      (pair = false → (IsaWitness.Std.Call.mem (Mem.Call.read va n acc)).run s = .ok v t) ∧
      (∀ l : {l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false},
        CallFootprintFrames.memOutside t l = CallFootprintFrames.memOutside s l) ∧
      t.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt t x = cfgAt s x) ∧
      (∀ i < n, v.extractLsb' (8 * i) 8 = planByte c.ee plan s.mem i) ∧
      t.mem = planUpd c.ee plan s.mem n ∧
      t.choiceState = s.choiceState ∧ t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput

/-- The generic write plan applies to the three store constructors of the schema's memory
  vocabulary. -/
def WriteCallPlan : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair hi : Bool)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc c → DataStoreAcc acc → MemPremises s →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) → (pair = true → (n = 8 ∨ n = 16) ∧ hi = false) →
    (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c) →
    writePlan s va n = some plan → PlanOk s va acc n plan →
    runVal (BigEndian acc.acctype) s = some false →
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true) →
    ∃ t, (IsaWitness.Std.Call.mem (Mem.Call.writePO va n acc pair hi v)).run s = .ok () t ∧
      (hi = false → (IsaWitness.Std.Call.mem (Mem.Call.writeP va n acc pair v)).run s = .ok () t) ∧
      (pair = false → hi = false → (IsaWitness.Std.Call.mem (Mem.Call.write va n acc v)).run s = .ok
          () t) ∧
      (∀ l : {l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false},
        CallFootprintFrames.memOutside t l = CallFootprintFrames.memOutside s l) ∧
      t.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt t x = cfgAt s x) ∧
      t.mem = plan.zipIdx.foldl (fun base entry =>
        (applyUpdate c.ee base entry.1.2).insert entry.1.1
          ((v.cast (Nat.mul_comm n 8)).extractLsb' (8 * entry.2) 8)) s.mem ∧
      t.choiceState = s.choiceState ∧ t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput

end IsaWitness.Std.Mem.Store
