module
public import IsaWitness.Forms.SimdStructure.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.SimdStructure.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.SimdStructure.Ld1LanePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld1LanePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld3.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld3.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld1MultiplePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld1MultiplePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.SimdStructure.Ld3LanePost.raiseKinds_seeFree :
    ∀ k ∈ Forms.SimdStructure.Ld3LanePost.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
