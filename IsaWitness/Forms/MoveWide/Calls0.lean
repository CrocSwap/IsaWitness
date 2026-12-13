module
public import IsaWitness.Forms.MoveWide.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.MoveWide.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.MoveWide.Movz.calls_ok :
    Forms.MoveWide.Movz.data.AllProgs (·.Calls Forms.MoveWide.Movz.data.calls) := by
  ck_walk

theorem Forms.MoveWide.Movk.calls_ok :
    Forms.MoveWide.Movk.data.AllProgs (·.Calls Forms.MoveWide.Movk.data.calls) := by
  ck_walk

theorem Forms.MoveWide.Movn.calls_ok :
    Forms.MoveWide.Movn.data.AllProgs (·.Calls Forms.MoveWide.Movn.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
