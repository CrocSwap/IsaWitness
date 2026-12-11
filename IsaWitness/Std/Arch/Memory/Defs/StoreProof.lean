module
public import IsaWitness.Std.Arch.Memory.Defs.StoreStmt
public import IsaWitness.Std.Arch.Memory.Internal.CallFootprintFrames.MemReadP
public import IsaWitness.Std.Arch.Memory.Internal.CallFootprintFrames.MemSet2
public import IsaWitness.Std.Arch.Translate.Internal.L2.TopAddr
public import IsaWitness.Std.Arch.Exception.Feat
public import IsaWitness.Std.Kit.RangeFold
public import IsaWitness.Std.Arch.Fetch.FetchTransport
public import IsaWitness.Std.Arch.Fetch.FetchWord
public import IsaWitness.Std.Arch.Fetch.FetchLocal
public import IsaWitness.Std.Arch.LoadStore.Pair
public import IsaWitness.Std.Kit.LoadStore.BigEndian

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.StoreProof` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.StoreProof`). -/

@[expose] public section

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

set_option maxHeartbeats 400000

/-- The S3 single-access conclusion: some alternative of the translation is a success at `pa`; registers are
unchanged; memory is the leaf update (AF); byte `i` of the value is the updated memory's byte at `pa + i`.
AMENDMENT (signed by Doug 2026-12-10): read-side tags. Tags are unchanged (`s'.tags = s.tags`), mirroring the
store-side `StorePost`/`PairPost` amendment. -/
def ReadPost (s : State) (r : Result) (ee : Bool) (n : Nat) (v : BitVec (n * 8)) (s' : State) : Prop :=
  ∃ alt ∈ r.alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ s'.regs = s.regs ∧
    s'.mem = applyUpdate ee s.mem alt.update ∧
    (∀ i < n, (applyUpdate ee s.mem alt.update).get? (pa + i) = some (v.extractLsb' (8 * i) 8)) ∧
    s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput ∧
    s'.tags = s.tags

def pageAlt' (bits : Nat) (alt : Alt) : Alt :=
  match alt.outcome with
  | .ok pa attrs nG gp => { alt with outcome := .ok (pa >>> bits) attrs nG gp }
  | _ => alt

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate

/-- Byte `i` of a leaf update's new descriptor, in the walk's byte order. -/
def ub (ee : Bool) (u : LeafUpdate) (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (u.new.toNat >>> (8 * (if ee then 7 - i else i)))

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

end IsaWitness.Std.Mem.Store
