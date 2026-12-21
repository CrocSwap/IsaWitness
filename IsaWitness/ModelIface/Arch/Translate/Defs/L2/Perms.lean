module
public import IsaWitness.ModelIface.Arch.Translate.Defs.TabPerms
public import IsaWitness.ModelIface.Arch.Translate.Defs.L4Hyp
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.L4.OP
public import IsaWitness.ModelIface.Arch.Translate.Defs.L4.MA
import IsaWitness.ModelIface.Arch.Translate.Internal.Assemble

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.L2.Perms` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.L2.Perms`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

omit hMF in
/-- The result of the check before the cacheability override and descriptor update. -/
def permissionResult (c : Cfg) (access : Access) (d : BitVec 64) (t : TablePerms)
    (initial result : FaultRecord) : Prop :=
  let p := c.el0Perms t d.toNat
  let attrs := c.attrs access d.toNat
  let denied := if access.fetch then !p.x else (access.read && !p.r) || (access.write && !p.w)
  let instrDevice := access.fetch && attrs.device && p.x
  result.level = initial.level ∧ result.access = initial.access ∧
    result.secondstage = initial.secondstage ∧ result.gpcf.gpf = initial.gpcf.gpf ∧
    if denied then result.statuscode = Fault.Fault_Permission
    else if instrDevice then result = initial ∨ result.statuscode = Fault.Fault_Permission
    else result = initial

omit hMF in
/-- A stage-1 permission check consumes a leaf's raw walk attributes and direct
EL0 permission fields. Device execute is the remaining architectural choice. -/
def StCheckPerms : Prop :=
  ∀ {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (_hyp : L4Hyp s s0 va c wp0 w) (acc : AccessDescriptor) (_scope : InScope s va acc c)
    (aligned : Bool) (fault : FaultRecord) (ws : TTWState) (p : Permissions) (d : BitVec 64) (t :
        TablePerms),
    permRel p t →
    opRel c p d ws.permissions →
    (let attrs := c.attrs (accessOf acc aligned) d.toNat
     maRel attrs.mairByte (BitVec.ofNat 2 attrs.sh) ws.memattrs) →
    RegsRuns (AArch64_S1CheckPermissions fault c.regime ws w acc) s0
      (permissionResult c (accessOf acc aligned) d t fault)

end IsaWitness.Std.Translate.Proof
