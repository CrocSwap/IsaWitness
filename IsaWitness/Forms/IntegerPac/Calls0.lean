module
public import IsaWitness.Forms.IntegerPac.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.IntegerPac.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.IntegerPac.Pacga.calls_ok :
    Forms.IntegerPac.Pacga.data.AllProgs (·.Calls Forms.IntegerPac.Pacga.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Pacib.calls_ok :
    Forms.IntegerPac.Pacib.data.AllProgs (·.Calls Forms.IntegerPac.Pacib.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Xpac.calls_ok :
    Forms.IntegerPac.Xpac.data.AllProgs (·.Calls Forms.IntegerPac.Xpac.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Autia.calls_ok :
    Forms.IntegerPac.Autia.data.AllProgs (·.Calls Forms.IntegerPac.Autia.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Pacda.calls_ok :
    Forms.IntegerPac.Pacda.data.AllProgs (·.Calls Forms.IntegerPac.Pacda.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Autda.calls_ok :
    Forms.IntegerPac.Autda.data.AllProgs (·.Calls Forms.IntegerPac.Autda.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Autdb.calls_ok :
    Forms.IntegerPac.Autdb.data.AllProgs (·.Calls Forms.IntegerPac.Autdb.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Pacia.calls_ok :
    Forms.IntegerPac.Pacia.data.AllProgs (·.Calls Forms.IntegerPac.Pacia.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Pacdb.calls_ok :
    Forms.IntegerPac.Pacdb.data.AllProgs (·.Calls Forms.IntegerPac.Pacdb.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Autib.calls_ok :
    Forms.IntegerPac.Autib.data.AllProgs (·.Calls Forms.IntegerPac.Autib.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
