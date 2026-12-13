module
public import IsaWitness.Forms.System.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.System.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.System.Wfe.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Wfe.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Sev.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Sev.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Udf.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Udf.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Psb.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Psb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Brk.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Brk.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Isb.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Isb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Hvc.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Hvc.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Esb.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Esb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Dgh.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Dgh.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
