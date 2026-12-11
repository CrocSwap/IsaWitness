/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Translate.Internal.L2.Perms
import all IsaWitness.Std.Arch.Translate.Internal.L2.Perms

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

private theorem deviceTagStoreChoice :
    FrameOk (ConstrainUnpredictable .Unpredictable_DEVICETAGSTORE) := by
  unfold ConstrainUnpredictable
  change FrameOk (C47PickDEVICETAGSTORE ())
  unfold C47PickDEVICETAGSTORE
  refine FrameOk.bind (FrameOk.bind (FrameOk.occ _) fun label => FrameOk.map _ ?_) fun _ => ?_
  · apply FrameOk.ofQuiet
    unfold undefined_range_at
    exact Quiet.bind (Quiet.chooseAt _ _) fun _ => Quiet.pure _
  · exact FrameOk.ofQuiet (Quiet.pure _)

/-- Access-kind-specific alignment checks are total on the cache paths, including
the device-tag-store choice used by tag-zero operations. -/
theorem cacheAlignment_runs (acc : AccessDescriptor) (aligned : Bool) (ntlsmd : BitVec 1)
    (attrs : MemoryAttributes) (s : State) (noFetch : (acc.acctype == .AccessType_IFETCH) = false) :
    Runs (AArch64_S1HasAlignmentFault acc aligned ntlsmd attrs) s (fun _ t => Frame s t) := by
  unfold AArch64_S1HasAlignmentFault
  simp only [noFetch, Bool.false_eq_true, ↓reduceIte]
  have feature : HaveMTEExt () s = .ok (featureAt s.regs .FEAT_MTE) s := by
    rw [HaveMTEExt, feature_run]
  simp only [bind_assoc, pure_bind]
  refine Runs.bind (⟨_, s, feature, ?_⟩ : Runs _ s _)
  split
  · split
    · exact Runs.bind (Runs.frameOk deviceTagStoreChoice (fun _ _ g => Runs.pure g))
    · exact Runs.pure (Frame.refl s)
  · exact Runs.pure (Frame.refl s)

/-- Once the existing host permission computation succeeds, each of the
actual DC, IC and DC-zero leaves yields a fault record without a model error. -/
theorem cachePermissions_runs {s s0 t : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (H : L4Hyp s s0 va c wp0 w) (acc : AccessDescriptor) (fault : FaultRecord) (ws : TTWState)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (kind : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC ∨ acc.acctype = .AccessType_DCZero)
    (same : t.regs = s0.regs) :
    Runs (AArch64_S1CheckPermissions fault c.regime ws w acc) t (fun _ u => Frame t u) := by
  unfold AArch64_S1CheckPermissions
  refine Runs.bind (Runs.regsRuns (compute_source H ws acc el ns) same fun p u frame _ => ?_)
  have icFallback : __IMPDEF_boolean "Permission fault on EL0 IC_IVAU execution" = (pure false : SailM Bool) := rfl
  rcases kind with dc | ic | dz
  · simp only [dc, show (AccessType.AccessType_DC == .AccessType_IFETCH) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    exact Runs.pure frame
  · simp only [ic, el, show (AccessType.AccessType_IC == .AccessType_IFETCH) = false from rfl,
      show (AccessType.AccessType_IC == .AccessType_DC) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, icFallback, ite_self, pure_bind]
    repeat first | (split <;> skip) | exact Runs.pure frame
  · simp only [dz, show (AccessType.AccessType_DCZero == .AccessType_IFETCH) = false from rfl,
      show (AccessType.AccessType_DCZero == .AccessType_DC) = false from rfl,
      show (AccessType.AccessType_DCZero == .AccessType_IC) = false from rfl,
      show (AccessType.AccessType_DCZero == .AccessType_GCS) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Bool.and_false, bind_assoc, pure_bind]
    have gcs : HaveGCS () u = .ok (featureAt u.regs .FEAT_GCS) u := by rw [HaveGCS, feature_run]
    exact Runs.bind ⟨_, u, gcs, Runs.pure frame⟩

end IsaWitness.Chip.GB10.CacheMaintenance
end
