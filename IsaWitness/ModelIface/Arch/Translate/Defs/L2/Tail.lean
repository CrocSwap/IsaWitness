module
public import IsaWitness.ModelIface.Arch.Translate.Defs.StageTail
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Translate.Internal.Loop.StageTail
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.Perms
import IsaWitness.ModelIface.Arch.Translate.Internal.L4.Disch

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.L2.Tail` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.L2.Tail`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

-- CORE: compose the exact post-walk continuation with the walk invariants,
-- including the cache overrides and output descriptor relation.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

omit hMF in
/-- The actual continuation after the stage-1 translation loop. A clean leaf
supplies the address and raw attributes; an incoming fault is carried out. -/
def StS1Tail : Prop :=
  ∀ {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams},
    L4Hyp s s0 va c wp0 w →
    ∀ (acc : AccessDescriptor), InScope s va acc c →
    ∀ (aligned : Bool) (L : Nat) (d : BitVec 64) (ws : TTWState)
      (da : AccessDescriptor) (ipa : AddressDescriptor) (descriptor : BitVec 128)
      (f : FaultRecord) (memDesc newDesc : BitVec 128) (a64 aligned2 : Bool),
    (f.statuscode = Fault.Fault_None →
      (L = 3 ∨ c.blockOK L = true) ∧ ws.level = (L : Int) ∧
      ws.baseaddress.address.toNat = c.leafBase L d.toNat ∧ ws.baseaddress.paspace =
          PASpace.PAS_NonSecure ∧
      (ws.contiguous == 1#1) = c.contiguous L d.toNat ∧
      (let attrs := c.attrs (accessOf acc aligned) d.toNat
       maRel attrs.mairByte (BitVec.ofNat 2 attrs.sh) ws.memattrs)) →
    ∀ t : State, t.regs = s0.regs →
    RunsE (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1Tail c.regime va acc w
        (da, ipa, descriptor, f, memDesc, newDesc, a64, aligned2, ws)) t
      (fun result u => Frame t u ∧ result.1 = f ∧
        (f.statuscode = Fault.Fault_None →
          Agrees s va acc c
            (.ok (c.outputAddr L (c.leafBase L d.toNat) d.toNat va)
              (c.attrs (accessOf acc aligned) d.toNat) (d.getLsbD 11) (d.getLsbD 50)) result.2))
      (fun _ _ => False)

end IsaWitness.Std.Translate.Proof
