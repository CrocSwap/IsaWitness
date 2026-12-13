/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.SveTail

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- `StS1Tail` over the V2 scope (decision 274). -/
def StS1TailClass : Prop :=
  ∀ {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams},
    L4Hyp s s0 va c wp0 w →
    ∀ (acc : AccessDescriptor), InScopeV2 s va acc c →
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
              (c.attrs (accessOf acc aligned) d.toNat) (d.getLsbD 11) (d.getLsbD 50)) result.2 ∧
          ((c.attrs (accessOf acc aligned) d.toNat).forceNC = false →
            Proof.classRel (c.attrs (accessOf acc aligned) d.toNat).mairByte result.2.memattrs)))
      (fun _ _ => False)

end IsaWitness.Std.Translate.Proof
end
