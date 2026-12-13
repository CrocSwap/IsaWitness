module
public import IsaWitness.Forms.VectorTransfer.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorTransfer.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorTransfer.InsGeneral.writes_ok :
    Forms.VectorTransfer.InsGeneral.data.AllProgs
      (·.Writes Forms.VectorTransfer.InsGeneral.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.Umov.writes_ok :
    Forms.VectorTransfer.Umov.data.AllProgs (·.Writes Forms.VectorTransfer.Umov.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.Tbl.writes_ok :
    Forms.VectorTransfer.Tbl.data.AllProgs (·.Writes Forms.VectorTransfer.Tbl.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.Smov.writes_ok :
    Forms.VectorTransfer.Smov.data.AllProgs (·.Writes Forms.VectorTransfer.Smov.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.InsVector.writes_ok :
    Forms.VectorTransfer.InsVector.data.AllProgs
      (·.Writes Forms.VectorTransfer.InsVector.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.DupGeneral.writes_ok :
    Forms.VectorTransfer.DupGeneral.data.AllProgs
      (·.Writes Forms.VectorTransfer.DupGeneral.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.DupScalar.writes_ok :
    Forms.VectorTransfer.DupScalar.data.AllProgs
      (·.Writes Forms.VectorTransfer.DupScalar.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.Tbx.writes_ok :
    Forms.VectorTransfer.Tbx.data.AllProgs (·.Writes Forms.VectorTransfer.Tbx.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.DupVector.writes_ok :
    Forms.VectorTransfer.DupVector.data.AllProgs
      (·.Writes Forms.VectorTransfer.DupVector.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
