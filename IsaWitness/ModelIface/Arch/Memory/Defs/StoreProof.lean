module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreStmt
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.MemReadP
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.MemSet2
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
import IsaWitness.ModelIface.Arch.Translate.Internal.WpProj
import IsaWitness.ModelIface.Arch.Translate.Internal.Facts
import IsaWitness.ModelIface.Arch.Translate.Internal.S1Walk
import IsaWitness.ModelIface.Arch.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.DecodeLocal
import IsaWitness.ModelIface.Arch.Translate.Internal.Arith
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr
import IsaWitness.ModelIface.Arch.Translate.Internal.L4.AccTTW
public import IsaWitness.ModelIface.Arch.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.CAS
import IsaWitness.ModelIface.Arch.Translate.Internal.Loop.StageLoopBodies
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.Arch.Interface.Translate.Equiv
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsUpd
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.CAS
import IsaWitness.ModelIface.Arch.Translate.Internal.Loop.StageTail
public import IsaWitness.ModelIface.Arch.Fetch.FetchStmt
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Arch.Fetch.V22
public import IsaWitness.ModelIface.Arch.Fetch.FetchWordCfg
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Arch.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.LoadStore.Pair

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.StoreProof` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.StoreProof`). -/

@[expose] public noncomputable section

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

set_option maxHeartbeats 400000


def pageAlt' (bits : Nat) (alt : Alt) : Alt :=
  match alt.outcome with
  | .ok pa attrs nG gp => { alt with outcome := .ok (pa >>> bits) attrs nG gp }
  | _ => alt

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate

/-- Byte `i` of a leaf update's new descriptor, in the walk's byte order. -/
def ub (ee : Bool) (u : LeafUpdate) (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (u.new.toNat >>> (8 * (if ee then 7 - i else i)))

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

end IsaWitness.Std.Mem.Store
