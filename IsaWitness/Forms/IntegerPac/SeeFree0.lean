module
public import IsaWitness.Forms.IntegerPac.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.IntegerPac.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.IntegerPac.Pacga.raiseKinds_seeFree :
    ∀ k ∈ Forms.IntegerPac.Pacga.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.IntegerPac.Pacib.raiseKinds_seeFree :
    ∀ k ∈ Forms.IntegerPac.Pacib.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.IntegerPac.Xpac.raiseKinds_seeFree :
    ∀ k ∈ Forms.IntegerPac.Xpac.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.IntegerPac.Autia.raiseKinds_seeFree :
    ∀ k ∈ Forms.IntegerPac.Autia.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.IntegerPac.Pacda.raiseKinds_seeFree :
    ∀ k ∈ Forms.IntegerPac.Pacda.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.IntegerPac.Autda.raiseKinds_seeFree :
    ∀ k ∈ Forms.IntegerPac.Autda.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.IntegerPac.Autdb.raiseKinds_seeFree :
    ∀ k ∈ Forms.IntegerPac.Autdb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.IntegerPac.Pacia.raiseKinds_seeFree :
    ∀ k ∈ Forms.IntegerPac.Pacia.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.IntegerPac.Pacdb.raiseKinds_seeFree :
    ∀ k ∈ Forms.IntegerPac.Pacdb.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.IntegerPac.Autib.raiseKinds_seeFree :
    ∀ k ∈ Forms.IntegerPac.Autib.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
