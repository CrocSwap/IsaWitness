module
public import IsaWitness.Forms.VectorPermute.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorPermute.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorPermute.Zip1.calls_ok :
    Forms.VectorPermute.Zip1.data.AllProgs (·.Calls Forms.VectorPermute.Zip1.data.calls) := by
  ck_walk

theorem Forms.VectorPermute.Trn2.calls_ok :
    Forms.VectorPermute.Trn2.data.AllProgs (·.Calls Forms.VectorPermute.Trn2.data.calls) := by
  ck_walk

theorem Forms.VectorPermute.Trn1.calls_ok :
    Forms.VectorPermute.Trn1.data.AllProgs (·.Calls Forms.VectorPermute.Trn1.data.calls) := by
  ck_walk

theorem Forms.VectorPermute.Uzp1.calls_ok :
    Forms.VectorPermute.Uzp1.data.AllProgs (·.Calls Forms.VectorPermute.Uzp1.data.calls) := by
  ck_walk

theorem Forms.VectorPermute.Zip2.calls_ok :
    Forms.VectorPermute.Zip2.data.AllProgs (·.Calls Forms.VectorPermute.Zip2.data.calls) := by
  ck_walk

theorem Forms.VectorPermute.Ext.calls_ok :
    Forms.VectorPermute.Ext.data.AllProgs (·.Calls Forms.VectorPermute.Ext.data.calls) := by
  ck_walk

theorem Forms.VectorPermute.Uzp2.calls_ok :
    Forms.VectorPermute.Uzp2.data.AllProgs (·.Calls Forms.VectorPermute.Uzp2.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
