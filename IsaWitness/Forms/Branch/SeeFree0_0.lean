module
public import IsaWitness.Forms.Branch.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.Branch.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.Branch.B.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.B.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.ERETA.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.ERETA.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.RETA.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.RETA.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.BL.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.BL.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.BLRA.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.BLRA.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.TBNZ.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.TBNZ.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.CBNZ.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.CBNZ.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.ERET.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.ERET.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.BR.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.BR.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.CBZ.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.CBZ.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.BCond.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.BCond.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Branch.RET.raiseKinds_seeFree :
    ∀ k ∈ Forms.Branch.RET.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
