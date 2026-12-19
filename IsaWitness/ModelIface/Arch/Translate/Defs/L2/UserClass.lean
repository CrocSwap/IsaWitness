/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.Tail
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.S1Top
public import IsaWitness.ModelIface.Arch.Translate.Defs.L4.MA

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Translate.Proof.User
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- Preserve the decoded MAIR class when the cache policy did not override it.
No address descriptor memory type is required on a translation fault. -/
def classAt (o : Outcome) (ad : AddressDescriptor) : Prop :=
  match o with
  | .ok _ a _ _ => a.forceNC = false → Proof.classRel a.mairByte ad.memattrs
  | .fault .. => True

def StS1TailClass : Prop :=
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
              (c.attrs (accessOf acc aligned) d.toNat) (d.getLsbD 11) (d.getLsbD 50)) result.2 ∧
          ((c.attrs (accessOf acc aligned) d.toNat).forceNC = false →
            Proof.classRel (c.attrs (accessOf acc aligned) d.toNat).mairByte result.2.memattrs)))
      (fun _ _ => False)

def S1PostClass (s : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (c : Cfg) (f
    : FaultRecord)
    (t : State) (r : FaultRecord × AddressDescriptor) (u : State) : Prop :=
  let R := translate c (memOf s) (accessOf acc aligned) va
  ∃ alt ∈ R.alts, ∃ evs, S1Out s va acc c f alt.outcome r ∧ classAt alt.outcome r.2 ∧
    FrameUpd c.ee (leafBase acc R t) u evs alt.update ∧
    memAccesses evs = accessesOf R alt.update

end IsaWitness.Std.Translate.Proof.User
