/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.Translate.Internal.SveScope
public import IsaWitness.Std.Arch.Translate.Defs.L2.Perms

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- `StCheckPerms` over the V2 scope (decision 274). -/
def StCheckPermsV2 : Prop :=
  ∀ {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (_hyp : L4Hyp s s0 va c wp0 w) (acc : AccessDescriptor) (_scope : InScopeV2 s va acc c)
    (aligned : Bool) (fault : FaultRecord) (ws : TTWState) (p : Permissions) (d : BitVec 64) (t : TablePerms),
    permRel p t →
    opRel c p d ws.permissions →
    (let attrs := c.attrs (accessOf acc aligned) d.toNat
     maRel attrs.mairByte (BitVec.ofNat 2 attrs.sh) ws.memattrs) →
    RegsRuns (AArch64_S1CheckPermissions fault c.regime ws w acc) s0
      (permissionResult c (accessOf acc aligned) d t fault)

end IsaWitness.Std.Translate.Proof
end
