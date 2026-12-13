module
public import IsaWitness.Forms.FlagManipulate.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.FlagManipulate.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.FlagManipulate.Cfinv.raiseKinds_seeFree :
    ∀ k ∈ Forms.FlagManipulate.Cfinv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.FlagManipulate.Setf.raiseKinds_seeFree :
    ∀ k ∈ Forms.FlagManipulate.Setf.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.FlagManipulate.Xaflag.raiseKinds_seeFree :
    ∀ k ∈ Forms.FlagManipulate.Xaflag.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.FlagManipulate.Axflag.raiseKinds_seeFree :
    ∀ k ∈ Forms.FlagManipulate.Axflag.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.FlagManipulate.Rmif.raiseKinds_seeFree :
    ∀ k ∈ Forms.FlagManipulate.Rmif.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
