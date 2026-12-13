module
public import IsaWitness.Forms.SimdStructure.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.SimdStructure.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.SimdStructure.St2LanePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St2LanePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld1ReplicatePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld1ReplicatePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld1Replicate.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld1Replicate.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld1Lane.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld1Lane.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld2Replicate.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld2Replicate.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld4LanePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld4LanePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld3ReplicatePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld3ReplicatePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld4Replicate.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld4Replicate.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.St4Lane.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St4Lane.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.St3MultiplePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St3MultiplePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.St1LanePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St1LanePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.St4MultiplePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St4MultiplePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
