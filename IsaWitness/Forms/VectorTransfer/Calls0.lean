module
public import IsaWitness.Forms.VectorTransfer.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorTransfer.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorTransfer.InsGeneral.calls_ok :
    Forms.VectorTransfer.InsGeneral.data.AllProgs
      (·.Calls Forms.VectorTransfer.InsGeneral.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.Umov.calls_ok :
    Forms.VectorTransfer.Umov.data.AllProgs (·.Calls Forms.VectorTransfer.Umov.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.Tbl.calls_ok :
    Forms.VectorTransfer.Tbl.data.AllProgs (·.Calls Forms.VectorTransfer.Tbl.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.Smov.calls_ok :
    Forms.VectorTransfer.Smov.data.AllProgs (·.Calls Forms.VectorTransfer.Smov.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.InsVector.calls_ok :
    Forms.VectorTransfer.InsVector.data.AllProgs
      (·.Calls Forms.VectorTransfer.InsVector.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.DupGeneral.calls_ok :
    Forms.VectorTransfer.DupGeneral.data.AllProgs
      (·.Calls Forms.VectorTransfer.DupGeneral.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.DupScalar.calls_ok :
    Forms.VectorTransfer.DupScalar.data.AllProgs
      (·.Calls Forms.VectorTransfer.DupScalar.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.Tbx.calls_ok :
    Forms.VectorTransfer.Tbx.data.AllProgs (·.Calls Forms.VectorTransfer.Tbx.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.DupVector.calls_ok :
    Forms.VectorTransfer.DupVector.data.AllProgs
      (·.Calls Forms.VectorTransfer.DupVector.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
