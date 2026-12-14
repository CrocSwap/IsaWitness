module
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Coalesced Calls facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.Branch.B.calls_ok :
    Forms.Branch.B.data.AllProgs (·.Calls Forms.Branch.B.data.calls) := by
  ck_walk

theorem Forms.Branch.ERETA.calls_ok :
    Forms.Branch.ERETA.data.AllProgs (·.Calls Forms.Branch.ERETA.data.calls) := by
  ck_walk

theorem Forms.Branch.RETA.calls_ok :
    Forms.Branch.RETA.data.AllProgs (·.Calls Forms.Branch.RETA.data.calls) := by
  ck_walk

theorem Forms.Branch.BL.calls_ok :
    Forms.Branch.BL.data.AllProgs (·.Calls Forms.Branch.BL.data.calls) := by
  ck_walk

theorem Forms.Branch.BLRA.calls_ok :
    Forms.Branch.BLRA.data.AllProgs (·.Calls Forms.Branch.BLRA.data.calls) := by
  ck_walk

theorem Forms.Branch.TBNZ.calls_ok :
    Forms.Branch.TBNZ.data.AllProgs (·.Calls Forms.Branch.TBNZ.data.calls) := by
  ck_walk

theorem Forms.Branch.CBNZ.calls_ok :
    Forms.Branch.CBNZ.data.AllProgs (·.Calls Forms.Branch.CBNZ.data.calls) := by
  ck_walk

theorem Forms.Branch.ERET.calls_ok :
    Forms.Branch.ERET.data.AllProgs (·.Calls Forms.Branch.ERET.data.calls) := by
  ck_walk

theorem Forms.Branch.BR.calls_ok :
    Forms.Branch.BR.data.AllProgs (·.Calls Forms.Branch.BR.data.calls) := by
  ck_walk

theorem Forms.Branch.CBZ.calls_ok :
    Forms.Branch.CBZ.data.AllProgs (·.Calls Forms.Branch.CBZ.data.calls) := by
  ck_walk

theorem Forms.Branch.BCond.calls_ok :
    Forms.Branch.BCond.data.AllProgs (·.Calls Forms.Branch.BCond.data.calls) := by
  ck_walk

theorem Forms.Branch.RET.calls_ok :
    Forms.Branch.RET.data.AllProgs (·.Calls Forms.Branch.RET.data.calls) := by
  ck_walk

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
