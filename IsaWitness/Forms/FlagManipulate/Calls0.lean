module
public import IsaWitness.Forms.FlagManipulate.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.FlagManipulate.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.FlagManipulate.Cfinv.calls_ok :
    Forms.FlagManipulate.Cfinv.data.AllProgs (·.Calls Forms.FlagManipulate.Cfinv.data.calls) := by
  ck_walk

theorem Forms.FlagManipulate.Setf.calls_ok :
    Forms.FlagManipulate.Setf.data.AllProgs (·.Calls Forms.FlagManipulate.Setf.data.calls) := by
  ck_walk

theorem Forms.FlagManipulate.Xaflag.calls_ok :
    Forms.FlagManipulate.Xaflag.data.AllProgs (·.Calls Forms.FlagManipulate.Xaflag.data.calls) := by
  ck_walk

theorem Forms.FlagManipulate.Axflag.calls_ok :
    Forms.FlagManipulate.Axflag.data.AllProgs (·.Calls Forms.FlagManipulate.Axflag.data.calls) := by
  ck_walk

theorem Forms.FlagManipulate.Rmif.calls_ok :
    Forms.FlagManipulate.Rmif.data.AllProgs (·.Calls Forms.FlagManipulate.Rmif.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
