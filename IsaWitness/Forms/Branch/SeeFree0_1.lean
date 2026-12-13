module
public import IsaWitness.Forms.Branch.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.Branch.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.Branch.TBZ.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.TBZ.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.GCSB.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.GCSB.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.BRA.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.BRA.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.BTI.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.BTI.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.BCCond.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.BCCond.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.DRPS.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.DRPS.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.BLR.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.BLR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
