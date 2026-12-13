module
public import IsaWitness.Forms.System.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.System.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.System.Sevl.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Sevl.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Tsb.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Tsb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Smc.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Smc.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Hlt.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Hlt.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Yield.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Yield.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Svc.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Svc.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Sb.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Sb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Wfi.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Wfi.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Chkfeat.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Chkfeat.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.System.Nop.raiseKinds_seeFree :
    ∀ k ∈ Forms.System.Nop.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
