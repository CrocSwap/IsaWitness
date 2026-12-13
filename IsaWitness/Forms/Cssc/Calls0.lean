module
public import IsaWitness.Forms.Cssc.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.Cssc.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Cssc.Umin.calls_ok :
    Forms.Cssc.Umin.data.AllProgs (·.Calls Forms.Cssc.Umin.data.calls) := by
  ck_walk

theorem Forms.Cssc.Smax.calls_ok :
    Forms.Cssc.Smax.data.AllProgs (·.Calls Forms.Cssc.Smax.data.calls) := by
  ck_walk

theorem Forms.Cssc.Smin.calls_ok :
    Forms.Cssc.Smin.data.AllProgs (·.Calls Forms.Cssc.Smin.data.calls) := by
  ck_walk

theorem Forms.Cssc.Abs.calls_ok :
    Forms.Cssc.Abs.data.AllProgs (·.Calls Forms.Cssc.Abs.data.calls) := by
  ck_walk

theorem Forms.Cssc.Cnt.calls_ok :
    Forms.Cssc.Cnt.data.AllProgs (·.Calls Forms.Cssc.Cnt.data.calls) := by
  ck_walk

theorem Forms.Cssc.Ctz.calls_ok :
    Forms.Cssc.Ctz.data.AllProgs (·.Calls Forms.Cssc.Ctz.data.calls) := by
  ck_walk

theorem Forms.Cssc.Umax.calls_ok :
    Forms.Cssc.Umax.data.AllProgs (·.Calls Forms.Cssc.Umax.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
