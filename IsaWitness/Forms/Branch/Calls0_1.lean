module
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.Branch.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Branch.TBZ.calls_ok :
    Forms.Branch.TBZ.data.AllProgs (·.Calls Forms.Branch.TBZ.data.calls) := by
  ck_walk

theorem Forms.Branch.GCSB.calls_ok :
    Forms.Branch.GCSB.data.AllProgs (·.Calls Forms.Branch.GCSB.data.calls) := by
  ck_walk

theorem Forms.Branch.BRA.calls_ok :
    Forms.Branch.BRA.data.AllProgs (·.Calls Forms.Branch.BRA.data.calls) := by
  ck_walk

theorem Forms.Branch.BTI.calls_ok :
    Forms.Branch.BTI.data.AllProgs (·.Calls Forms.Branch.BTI.data.calls) := by
  ck_walk

theorem Forms.Branch.BCCond.calls_ok :
    Forms.Branch.BCCond.data.AllProgs (·.Calls Forms.Branch.BCCond.data.calls) := by
  ck_walk

theorem Forms.Branch.DRPS.calls_ok :
    Forms.Branch.DRPS.data.AllProgs (·.Calls Forms.Branch.DRPS.data.calls) := by
  ck_walk

theorem Forms.Branch.BLR.calls_ok :
    Forms.Branch.BLR.data.AllProgs (·.Calls Forms.Branch.BLR.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
