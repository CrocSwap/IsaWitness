module
public import IsaWitness.Forms.SimdStructure.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.SimdStructure.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.SimdStructure.Ld2Lane.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld2Lane.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld4.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld4.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.St1.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St1.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld4Lane.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld4Lane.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.St2.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St2.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.St2Lane.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St2Lane.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.St3LanePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St3LanePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.St4.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.St4.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld1.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld1.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld2MultiplePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld2MultiplePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld4MultiplePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld4MultiplePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld3Replicate.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld3Replicate.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
