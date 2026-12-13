module
public import IsaWitness.Forms.AddSubExtend.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.AddSubExtend.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.AddSubExtend.Sub.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubExtend.Sub.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.AddSubExtend.Subs.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubExtend.Subs.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.AddSubExtend.Adds.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubExtend.Adds.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.AddSubExtend.Add.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubExtend.Add.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
