module
public import IsaWitness.Forms.VariableShift.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.VariableShift.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.VariableShift.Asrv.raiseKinds_seeFree :
    ∀ k ∈ Forms.VariableShift.Asrv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VariableShift.Lsrv.raiseKinds_seeFree :
    ∀ k ∈ Forms.VariableShift.Lsrv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VariableShift.Lslv.raiseKinds_seeFree :
    ∀ k ∈ Forms.VariableShift.Lslv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.VariableShift.Rorv.raiseKinds_seeFree :
    ∀ k ∈ Forms.VariableShift.Rorv.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
