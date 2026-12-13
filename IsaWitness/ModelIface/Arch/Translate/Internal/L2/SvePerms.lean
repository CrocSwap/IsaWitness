/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.SvePerms
public import IsaWitness.ModelIface.Arch.KitTranslate.Internal.SveScope
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Perms
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Perms
import IsaWitness.ModelIface.Arch.Translate.Defs.L2.Perms

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem checkPerms_okV2 : StCheckPermsV2 := by
  intro s s0 va c wp0 w hyp acc scope aligned fault ws p d tab relTable relLeaf attrs s1 hs1
  let a := accessOf acc aligned
  let expected := c.el0Perms tab d.toNat
  have projected := perms_from_leaf relTable relLeaf
  have controls := compute_source hyp ws acc scope.el0 scope.nonsecure
  dsimp only at projected controls
  rw [← projected] at controls
  have isDevice : (ws.memattrs.memtype == MemType.MemType_Device) = (c.attrs a d.toNat).device :=
    maRel_device attrs
  change Runs _ s1 (fun f t => Frame s1 t ∧ permissionResult c a d tab fault f)
  unfold AArch64_S1CheckPermissions
  refine Runs.bind (Runs.regsRuns controls hs1 fun p' s2 frame facts => ?_)
  obtain ⟨rd, wr, exe, overlay⟩ := facts
  have nr : (p'.r == 0#1) = !expected.r := by rw [rd, zeroOfBool]
  have nw : (p'.w == 0#1) = !expected.w := by rw [wr, zeroOfBool]
  have nx : (p'.x == 0#1) = !expected.x := by rw [exe, zeroOfBool]
  have noTags := scope.plain.2.2.2.2.1
  rcases scope.kind with data | fetch | data | data
  · have which : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [data]; rfl
    have whichDC : (acc.acctype == AccessType.AccessType_DC) = false := by rw [data]; rfl
    have whichIC : (acc.acctype == AccessType.AccessType_IC) = false := by rw [data]; rfl
    have whichGCS : (acc.acctype == AccessType.AccessType_GCS) = false := by rw [data]; rfl
    have gcsRun : HaveGCS () s2 = .ok (featureAt s2.regs .FEAT_GCS) s2 := by
        rw [HaveGCS, feature_run]
    simp only [which, whichDC, whichIC, whichGCS, overlay, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ite_false, nr, nw, noTags]
    refine Runs.bind (Runs.bind ⟨_, s2, gcsRun, Runs.pure ?_⟩)
    refine Runs.pure ⟨frame, ?_⟩
    have afetch : a.fetch = false := which
    by_cases r : (acc.read && !expected.r) = true <;>
      by_cases wrt : (acc.write && !expected.w) = true <;>
      simp [permissionResult, a, accessOf, which, expected, r, wrt, hyp.zero.2.2.1]
  · have which : (acc.acctype == AccessType.AccessType_IFETCH) = true := by rw [fetch]; rfl
    have afetch : a.fetch = true := which
    simp only [which, overlay, Bool.false_and, Bool.false_eq_true, ite_true, ite_false, nx,
        isDevice]
    refine Runs.bind (Runs.ite ?_ ?_)
    · intro dev
      refine Runs.frameOk instrDevice_check fun b v f => ?_
      exact Runs.pure ⟨frame.trans f, fetchPermissionResult c a d tab fault b afetch (fun _ => dev)⟩
    · intro _
      exact Runs.pure (Runs.pure ⟨frame, fetchPermissionResult c a d tab fault false afetch (fun
          h => Bool.noConfusion h)⟩)
  · have which : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [data]; rfl
    have whichDC : (acc.acctype == AccessType.AccessType_DC) = false := by rw [data]; rfl
    have whichIC : (acc.acctype == AccessType.AccessType_IC) = false := by rw [data]; rfl
    have whichGCS : (acc.acctype == AccessType.AccessType_GCS) = false := by rw [data]; rfl
    have gcsRun : HaveGCS () s2 = .ok (featureAt s2.regs .FEAT_GCS) s2 := by
        rw [HaveGCS, feature_run]
    simp only [which, whichDC, whichIC, whichGCS, overlay, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ite_false, nr, nw, noTags]
    refine Runs.bind (Runs.bind ⟨_, s2, gcsRun, Runs.pure ?_⟩)
    refine Runs.pure ⟨frame, ?_⟩
    have afetch : a.fetch = false := which
    by_cases r : (acc.read && !expected.r) = true <;>
      by_cases wrt : (acc.write && !expected.w) = true <;>
      simp [permissionResult, a, accessOf, which, expected, r, wrt, hyp.zero.2.2.1]
  · have which : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [data]; rfl
    have whichDC : (acc.acctype == AccessType.AccessType_DC) = false := by rw [data]; rfl
    have whichIC : (acc.acctype == AccessType.AccessType_IC) = false := by rw [data]; rfl
    have whichGCS : (acc.acctype == AccessType.AccessType_GCS) = false := by rw [data]; rfl
    have gcsRun : HaveGCS () s2 = .ok (featureAt s2.regs .FEAT_GCS) s2 := by
        rw [HaveGCS, feature_run]
    simp only [which, whichDC, whichIC, whichGCS, overlay, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ite_false, nr, nw, noTags]
    refine Runs.bind (Runs.bind ⟨_, s2, gcsRun, Runs.pure ?_⟩)
    refine Runs.pure ⟨frame, ?_⟩
    have afetch : a.fetch = false := which
    by_cases r : (acc.read && !expected.r) = true <;>
      by_cases wrt : (acc.write && !expected.w) = true <;>
      simp [permissionResult, a, accessOf, which, expected, r, wrt, hyp.zero.2.2.1]

theorem alignment_okV2 {s s0 : State} {va : BitVec 64} {c : Cfg} {w : S1TTWParams}
    {acc : AccessDescriptor} (scope : InScopeV2 s va acc c) (aligned : Bool)
    (d : BitVec 64) (m : MemoryAttributes)
    (attrs : let a := c.attrs (accessOf acc aligned) d.toNat
             maRel a.mairByte (BitVec.ofNat 2 a.sh) m) :
    let a := accessOf acc aligned
    RegsVal (AArch64_S1HasAlignmentFault acc aligned w.ntlsmd m) s0
      (!a.fetch && (c.attrs a d.toNat).device && !a.aligned) := by
  dsimp only
  intro t _
  have dev := maRel_device attrs
  rcases scope.kind with kind | kind | kind | kind
  · have fetch : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [kind]; rfl
    have zero : (acc.acctype == AccessType.AccessType_DCZero) = false := by rw [kind]; rfl
    obtain ⟨_, _, _, _, noTag, noLdSm⟩ := scope.plain
    simp [AArch64_S1HasAlignmentFault, fetch, zero, noTag, noLdSm,
      HaveMTEExt, feature_run, bind, EStateM.bind, pure, EStateM.pure, accessOf, dev, Attrs.device]
  · have fetch : (acc.acctype == AccessType.AccessType_IFETCH) = true := by rw [kind]; rfl
    simp [AArch64_S1HasAlignmentFault, fetch, accessOf]
    rfl
  · have fetch : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [kind]; rfl
    have zero : (acc.acctype == AccessType.AccessType_DCZero) = false := by rw [kind]; rfl
    obtain ⟨_, _, _, _, noTag, noLdSm⟩ := scope.plain
    simp [AArch64_S1HasAlignmentFault, fetch, zero, noTag, noLdSm,
      HaveMTEExt, feature_run, bind, EStateM.bind, pure, EStateM.pure, accessOf, dev, Attrs.device]
  · have fetch : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [kind]; rfl
    have zero : (acc.acctype == AccessType.AccessType_DCZero) = false := by rw [kind]; rfl
    obtain ⟨_, _, _, _, noTag, noLdSm⟩ := scope.plain
    simp [AArch64_S1HasAlignmentFault, fetch, zero, noTag, noLdSm,
      HaveMTEExt, feature_run, bind, EStateM.bind, pure, EStateM.pure, accessOf, dev, Attrs.device]

end IsaWitness.Std.Translate.Proof
end
