module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcScope
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Perms
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.Perms
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
set_option linter.unusedSectionVars false
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option autoImplicit false

set_option maxRecDepth 8192 in
private theorem dc_ic_choice (s : State) :
    ∃ b, __IMPDEF_boolean "Permission fault on EL0 IC_IVAU execution" s = .ok b s := ⟨_, rfl⟩

-- CORE: with overlay disabled, maintenance can only set the permission status.
-- DCZero also needs the precise relation between the leaf write bit and denial.
public theorem dc_checkPerms_ok : StDcPerms := by
  intro s s0 va c wp0 w hyp acc scope fault ws p d tab relTable relLeaf _ s1 hs1
  let expected := c.el0Perms tab d.toNat
  have projected := perms_from_leaf relTable relLeaf
  have controls := compute_source hyp ws acc scope.el0 scope.nonsecure
  dsimp only at projected controls
  rw [← projected] at controls
  change Runs _ s1 (fun f t => Frame s1 t ∧ dcPermissionResult c acc d tab fault f)
  unfold AArch64_S1CheckPermissions
  refine Runs.bind (Runs.regsRuns controls hs1 fun p' s2 frame facts => ?_)
  obtain ⟨_, wr, _, overlay⟩ := facts
  have nw : (p'.w == 0#1) = !expected.w := by rw [wr, zeroOfBool]
  have e0 : (acc.el == EL0) = true := by rw [scope.el0]; rfl
  have nf : (acc.acctype == AccessType.AccessType_IFETCH) = false := by
    rcases scope.kind.2 with ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ <;> rw [k] <;> rfl
  simp only [nf, overlay, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, e0,
      ite_true]
  rcases scope.kind.2 with ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, write⟩
  · have dc : (acc.acctype == AccessType.AccessType_DC) = true := by rw [k]; rfl
    simp only [dc, ite_true]
    refine Runs.pure ⟨frame, ?_⟩
    repeat' first | split | simp [dcPermissionResult, k]
  · have dc : (acc.acctype == AccessType.AccessType_DC) = false := by rw [k]; rfl
    have ic : (acc.acctype == AccessType.AccessType_IC) = true := by rw [k]; rfl
    simp only [dc, ic, Bool.false_eq_true, ite_false, ite_true]
    refine Runs.bind (Runs.pure ?_)
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨b, answer⟩ := dc_ic_choice s2
    refine Runs.bind (Runs.ite (fun _ => ⟨_, _, answer, ?_⟩) (fun _ => Runs.pure ?_))
    all_goals
      refine Runs.pure ⟨frame, ?_⟩
      repeat' first | split | simp [dcPermissionResult, k]
  · have dc : (acc.acctype == AccessType.AccessType_DC) = false := by rw [k]; rfl
    have ic : (acc.acctype == AccessType.AccessType_IC) = false := by rw [k]; rfl
    have gc : (acc.acctype == AccessType.AccessType_GCS) = false := by rw [k]; rfl
    have gcsRun : HaveGCS () s2 = .ok (featureAt s2.regs .FEAT_GCS) s2 := by
        rw [HaveGCS, feature_run]
    simp only [dc, ic, gc, Bool.false_eq_true, ite_false, Bool.false_and, Bool.and_false,
      scope.kind.1, write, scope.plain.2.2.2.2.1, nw]
    refine Runs.bind (Runs.bind ⟨_, s2, gcsRun, Runs.pure ?_⟩)
    refine Runs.pure ⟨frame, ?_⟩
    cases hw : (c.el0Perms tab d.toNat).w <;>
      simp [dcPermissionResult, permissionResult, accessOf, nf, hw, write, scope.kind.1,
          hyp.zero.2.2.1]

end IsaWitness.Std.Translate.Proof

