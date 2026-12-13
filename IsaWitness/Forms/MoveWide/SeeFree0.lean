module
public import IsaWitness.Forms.MoveWide.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.MoveWide.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.MoveWide.Movz.raiseKinds_seeFree :
    ∀ k ∈ Forms.MoveWide.Movz.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.MoveWide.Movk.raiseKinds_seeFree :
    ∀ k ∈ Forms.MoveWide.Movk.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.MoveWide.Movn.raiseKinds_seeFree :
    ∀ k ∈ Forms.MoveWide.Movn.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
