module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcScope

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-- A normal, readable and writable leaf. The witness records the actual table walk. -/
def DcMapped (c : Cfg) (m : PhysMem) (ac : Access) (va : BitVec 64) (pa : Nat) : Prop :=
  (c.epd || c.vaOutOfRange ac va || c.e0pd) = false ∧
  ∃ lvl a d tp, (c.walkFrom m va 4 c.startLevel c.tableBase0 {}).2 = .ok (lvl,a,d,tp) ∧
    (c.el0Perms tp d.toNat).r = true ∧ (c.el0Perms tp d.toNat).w = true ∧
    (c.attrs ac d.toNat).device = false ∧ c.outputAddr lvl (c.leafBase lvl d.toNat) d.toNat va = pa

def mappedPermission (c : Cfg) (d : BitVec 64) (tp : TablePerms) (f g : FaultRecord) : Prop :=
  (c.el0Perms tp d.toNat).r = true → (c.el0Perms tp d.toNat).w = true → g = f

def StMappedPerms : Prop :=
  ∀ {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (_hyp : L4Hyp s s0 va c wp0 w) (acc : AccessDescriptor) (_scope : DcScope s va acc c)
    (fault : FaultRecord) (ws : TTWState) (p : Permissions) (d : BitVec 64) (t : TablePerms),
    permRel p t →
    opRel c p d ws.permissions →
    (let attrs := c.attrs (accessOf acc true) d.toNat
     maRel attrs.mairByte (BitVec.ofNat 2 attrs.sh) ws.memattrs) →
    RegsRuns (AArch64_S1CheckPermissions fault c.regime ws w acc) s0
      (mappedPermission c d t fault)

end IsaWitness.Std.Translate.Proof
