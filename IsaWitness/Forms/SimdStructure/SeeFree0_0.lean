module
public import IsaWitness.Forms.SimdStructure.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.SimdStructure.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.SimdStructure.St4LanePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St4LanePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.St1Lane.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St1Lane.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.St2MultiplePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St2MultiplePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.St1MultiplePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St1MultiplePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.St3.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St3.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld4ReplicatePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld4ReplicatePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld2ReplicatePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld2ReplicatePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld2LanePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld2LanePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld3Lane.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld3Lane.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld3MultiplePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld3MultiplePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld2.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld2.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.St3Lane.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St3Lane.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
