module
public import IsaWitness.Forms.AddSubCarry.Table0

/-! See-free raise kinds of the forms in `IsaWitness.Forms.AddSubCarry.Table0` (gen_seefree.py): the `hk` premise of
Cycle `CensusSee.form_seeFree` (`seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable]`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.AddSubCarry.Adcs.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubCarry.Adcs.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.AddSubCarry.Adc.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubCarry.Adc.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.AddSubCarry.Sbcs.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubCarry.Sbcs.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

theorem Forms.AddSubCarry.Sbc.raiseKinds_seeFree :
    ∀ k ∈ Forms.AddSubCarry.Sbc.data.raiseKinds,
      k ∈ ([.undefined, .exceptionTaken, .unpredictable] : List RaiseKind) := by
  decide

end IsaWitness.Forms.Impl
