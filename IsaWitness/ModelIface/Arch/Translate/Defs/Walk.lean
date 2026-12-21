module
public import IsaWitness.ModelIface.Arch.Translate.Defs.Pre
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.Loop1
import IsaWitness.ModelIface.Arch.Translate.Internal.Pre

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.Walk` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.Walk`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Loop.WalkLoopBodies

/-- The model's fault status code for a spec fault kind. -/
def faultCode : FaultKind → Fault
  | .translation => .Fault_Translation
  | .addressSize => .Fault_AddressSize
  | .accessFlag => .Fault_AccessFlag
  | .permission => .Fault_Permission
  | .alignment => .Fault_Alignment

/-- The events log one descriptor read per address, in order. -/
def ReadsLog : List Nat → List Event → Prop
  | [], [] => True
  | a :: rs, e :: es => IsDescRead a e ∧ ReadsLog rs es
  | _, _ => False

/-- The walk state the model's loop leaves at a leaf descriptor `d` at level `L`. -/
structure LeafState {c : Cfg} {wp : S1TTWParams} {regime : Regime} {s0 : State} (env : WalkEnv c wp
    regime s0)
    (L : Nat) (d : BitVec 64) (ns : TTWState) : Prop where
  level : ns.level = (L : Int)
  base : ns.baseaddress.address.toNat = c.leafBase L d.toNat
  pas : ns.baseaddress.paspace = PASpace.PAS_NonSecure
  memattrs : env.MA (env.mairF ((BitVec.append (0#1 : BitVec 1) (Sail.BitVec.extractLsb d 4
      2)).toNat : Int))
    (Sail.BitVec.extractLsb d 9 8) ns.memattrs
  contiguous : ns.contiguous = env.cbF d (L : Int)
  nG : ns.nG = BitVec.ofBool (d.getLsbD 11)
  gp : ns.guardedpage = BitVec.ofBool (d.getLsbD 50)
  /-- A leaf is a page (level 3) or an allowed block. -/
  leaf : L = 3 ∨ c.blockOK L = true

/-- The outer walk loop from level `L` (spec fuel `k + 1`, model fuel `N + 1`) against `walkPre`. -/
def Loop1Spec (c : Cfg) (wp : S1TTWParams) (regime : Regime) (accdesc : AccessDescriptor) (va :
    BitVec 64)
    (ws0 : TTWState) (s0 : State) (env : WalkEnv c wp regime s0) (PR : Permissions → TablePerms →
        Prop)
    (Pok : L1 → State → Prop) (Pth : FaultRecord × AddressDescriptor × TTWState × BitVec 64 → State
        → Prop)
    (k : Nat) : Prop :=
  ∀ (N : Nat), k ≤ N → ∀ (L : Nat) (base : Nat) (t : TablePerms) (s : State)
    (al : Bool) (fa : FullAddress) (d0 : BitVec 64) (dt : DescriptorType) (f0 : FaultRecord) (b mro
        : Bool)
    (skl : BitVec 2) (ad : AddressDescriptor) (ws : TTWState),
    s.regs = s0.regs → L ≤ 3 → 3 ≤ k + L → c.startLevel ≤ L → ws.level = (L : Int) →
    ws.baseaddress.address.toNat = base → ws.baseaddress.paspace = PASpace.PAS_NonSecure → ws.disch
        = 0#1 →
    fa.address.toNat = c.descAddr L base va → c.oaOutOfRange fa.address.toNat = false →
    f0.statuscode = Fault.Fault_None → PR ws.permissions t →
    (∀ a ∈ (walkPre c (memOf s) va (k + 1) L base t).1, DescPresent s a) →
    (∀ kd l, (walkPre c (memOf s) va (k + 1) L base t).2 = .error (kd, l) →
      ∀ e t' evs, FrameEv s t' evs → ReadsLog (walkPre c (memOf s) va (k + 1) L base t).1 evs →
        e.1 = { f0 with statuscode := faultCode kd, level := (l : Int) } → Pth e t') →
    (∀ lvl a d tp, (walkPre c (memOf s) va (k + 1) L base t).2 = .ok (lvl, a, d, tp) →
      ∀ t' evs, FrameEv s t' evs → ReadsLog (walkPre c (memOf s) va (k + 1) L base t).1 evs →
      ∀ al' (fa' : FullAddress) b' mro' skl' (wa : AddressDescriptor) (ns : TTWState),
          fa'.address.toNat = a →
        wa.paddress = fa' → LeafState env lvl d ns →
        (∃ p, PR p tp ∧ env.OP p d ns.permissions) →
        Pok (al', fa', d, .DescriptorType_Leaf, { f0 with level := (lvl : Int) }, b', mro', skl',
            wa, ns) t') →
    RunsE (sailUntilFuelM (N + 1) (s1_loop1_condition 64) (al, fa, d0, dt, f0, b, mro, skl, ad, ws)
      (s1_loop1_body wp va regime accdesc 64 ws0)) s Pok Pth

end IsaWitness.Std.Translate.Proof
