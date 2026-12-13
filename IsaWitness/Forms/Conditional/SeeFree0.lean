module
public import IsaWitness.Forms.Conditional.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.Conditional.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.Conditional.CcmpReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.Conditional.CcmpReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Conditional.CcmnImm.raiseKinds_seeFree :
    ∀ k ∈ Forms.Conditional.CcmnImm.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Conditional.Csinv.raiseKinds_seeFree :
    ∀ k ∈ Forms.Conditional.Csinv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Conditional.Csneg.raiseKinds_seeFree :
    ∀ k ∈ Forms.Conditional.Csneg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Conditional.Csinc.raiseKinds_seeFree :
    ∀ k ∈ Forms.Conditional.Csinc.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Conditional.Csel.raiseKinds_seeFree :
    ∀ k ∈ Forms.Conditional.Csel.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Conditional.CcmpImm.raiseKinds_seeFree :
    ∀ k ∈ Forms.Conditional.CcmpImm.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.Conditional.CcmnReg.raiseKinds_seeFree :
    ∀ k ∈ Forms.Conditional.CcmnReg.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
