module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64z.raiseKinds_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.AllProgs
      (·.Raises Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.raiseKinds) := by
  rk_walk

end IsaWitness.Forms.Impl
