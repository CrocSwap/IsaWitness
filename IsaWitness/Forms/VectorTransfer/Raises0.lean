module
public import IsaWitness.Forms.VectorTransfer.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorTransfer.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorTransfer.InsGeneral.raiseKinds_ok :
    Forms.VectorTransfer.InsGeneral.data.AllProgs
      (·.Raises Forms.VectorTransfer.InsGeneral.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.Umov.raiseKinds_ok :
    Forms.VectorTransfer.Umov.data.AllProgs
      (·.Raises Forms.VectorTransfer.Umov.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.Tbl.raiseKinds_ok :
    Forms.VectorTransfer.Tbl.data.AllProgs
      (·.Raises Forms.VectorTransfer.Tbl.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.Smov.raiseKinds_ok :
    Forms.VectorTransfer.Smov.data.AllProgs
      (·.Raises Forms.VectorTransfer.Smov.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.InsVector.raiseKinds_ok :
    Forms.VectorTransfer.InsVector.data.AllProgs
      (·.Raises Forms.VectorTransfer.InsVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.DupGeneral.raiseKinds_ok :
    Forms.VectorTransfer.DupGeneral.data.AllProgs
      (·.Raises Forms.VectorTransfer.DupGeneral.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.DupScalar.raiseKinds_ok :
    Forms.VectorTransfer.DupScalar.data.AllProgs
      (·.Raises Forms.VectorTransfer.DupScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.Tbx.raiseKinds_ok :
    Forms.VectorTransfer.Tbx.data.AllProgs
      (·.Raises Forms.VectorTransfer.Tbx.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.DupVector.raiseKinds_ok :
    Forms.VectorTransfer.DupVector.data.AllProgs
      (·.Raises Forms.VectorTransfer.DupVector.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
