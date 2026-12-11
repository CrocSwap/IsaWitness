module
public import IsaWitness.Std.Arch.Memory.Defs.StoreProof
public import IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.Atomic` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.Atomic`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

set_option autoImplicit false

namespace IsaWitness.Std.Mem.Store.Atomic

/-- The read-write descriptor produced by the EL0 LSE atomic builder. -/
structure AtomicAcc (acc : AccessDescriptor) : Prop where
  gpr : acc.acctype = .AccessType_GPR
  read : acc.read = true
  write : acc.write = true
  atomic : acc.atomicop = true
  plain : acc.exclusive = false ∧ acc.rcw = false

/-- Given the loaded word, the proposed new word and whether the compare failed. -/
def result {bits : Nat} (op : MemAtomicOp) (old compare operand : BitVec bits) :
    Bool × BitVec bits :=
  match op with
  | .MemAtomicOp_ADD => (false, old + operand)
  | .MemAtomicOp_BIC => (false, old &&& (Complement.complement operand))
  | .MemAtomicOp_EOR => (false, old ^^^ operand)
  | .MemAtomicOp_ORR => (false, old ||| operand)
  | .MemAtomicOp_SMAX =>
    (false, Sail.BitVec.castWidth (integer_subrange (max old.toInt operand.toInt) ((bits : Int) - 1) 0))
  | .MemAtomicOp_SMIN =>
    (false, Sail.BitVec.castWidth (integer_subrange (min old.toInt operand.toInt) ((bits : Int) - 1) 0))
  | .MemAtomicOp_UMAX =>
    (false, Sail.BitVec.castWidth (integer_subrange (max old.toNat operand.toNat) ((bits : Int) - 1) 0))
  | .MemAtomicOp_UMIN =>
    (false, Sail.BitVec.castWidth (integer_subrange (min old.toNat operand.toNat) ((bits : Int) - 1) 0))
  | .MemAtomicOp_SWP => (false, operand)
  | .MemAtomicOp_CAS | .MemAtomicOp_GCSSS1 => (compare != old, operand)

-- The independent operation table and the frozen Sail matcher have identical branches.
/-- Shape of a successful chunk in ordinary memory after one translation. -/
def DataChunk (m : Std.ExtHashMap Nat (BitVec 8)) (pa n : Nat) : Prop :=
  (∀ i < n, isMMIO (pa + i) = false) ∧
  (∀ i < n, ∃ byte, m.get? (pa + i) = some byte)

/-- Contents and effect order for the model's successful, naturally aligned atomic path. -/
def AtomicPost {n : Nat} (c : Cfg) (va : BitVec 64) (acc : AccessDescriptor)
    (compare operand : BitVec (8 * n)) (s : State) (old : BitVec (8 * n)) (t : State) : Prop :=
  let walk := translate c (memOf s) (accessOf acc true) va
  ∃ alt ∈ walk.alts, ∃ pa attrs ng gp,
    alt.outcome = .ok pa attrs ng gp ∧
    (∀ i < n, (applyUpdate c.ee s.mem alt.update).get? (pa + i) = some (old.extractLsb' (8 * i) 8)) ∧
    t.mem = (if (result acc.modop old compare operand).1 then applyUpdate c.ee s.mem alt.update else
      storeBytes (applyUpdate c.ee s.mem alt.update) pa (result acc.modop old compare operand).2) ∧
    t.regs = s.regs ∧ t.choiceState = s.choiceState ∧
    t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput ∧
    ∃ evs, t.events.toList = s.events.toList ++ evs ∧
      memAccesses evs = accessesOf walk alt.update ++
        ((false, pa, n) :: (if (result acc.modop old compare operand).1 then [] else [(true, pa, n)]))


end IsaWitness.Std.Mem.Store.Atomic
