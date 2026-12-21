module
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.Atomic
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Roots

/-! [F] definitions of `Memory/Internal/Atomic` cited by ArchFacts (D694). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Mem.Store.Atomic
open IsaWitness.Std.Translate
namespace IsaWitness.Std.Mem.Store.Atomic

/-- Contents and observable frame of the atomic data phase. -/
def DataPost {n : Nat} (op : MemAtomicOp) (compare operand : BitVec (8 * n))
    (s : State) (pa : Nat) (old : BitVec (8 * n)) (t : State) : Prop :=
  let update := result op old compare operand
  (∀ i < n, s.mem.get? (pa + i) = some (old.extractLsb' (8 * i) 8)) ∧
  t.mem = (if update.1 then s.mem else storeBytes s.mem pa update.2) ∧
  t.regs = s.regs ∧ t.choiceState = s.choiceState ∧
  t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput ∧
  ∃ evs, t.events.toList = s.events.toList ++ evs ∧
    memAccesses evs = (false, pa, n) :: (if update.1 then [] else [(true, pa, n)])

end IsaWitness.Std.Mem.Store.Atomic
