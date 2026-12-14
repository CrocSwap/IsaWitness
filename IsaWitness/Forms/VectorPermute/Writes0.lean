module
public import IsaWitness.Forms.VectorPermute.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorPermute.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorPermute.Zip1.writes_ok :
    Forms.VectorPermute.Zip1.data.AllProgs (·.Writes Forms.VectorPermute.Zip1.data.writes) := by
  wk_walk

theorem Forms.VectorPermute.Trn2.writes_ok :
    Forms.VectorPermute.Trn2.data.AllProgs (·.Writes Forms.VectorPermute.Trn2.data.writes) := by
  wk_walk

theorem Forms.VectorPermute.Trn1.writes_ok :
    Forms.VectorPermute.Trn1.data.AllProgs (·.Writes Forms.VectorPermute.Trn1.data.writes) := by
  wk_walk

theorem Forms.VectorPermute.Uzp1.writes_ok :
    Forms.VectorPermute.Uzp1.data.AllProgs (·.Writes Forms.VectorPermute.Uzp1.data.writes) := by
  wk_walk

theorem Forms.VectorPermute.Zip2.writes_ok :
    Forms.VectorPermute.Zip2.data.AllProgs (·.Writes Forms.VectorPermute.Zip2.data.writes) := by
  wk_walk

theorem Forms.VectorPermute.Ext.writes_ok :
    Forms.VectorPermute.Ext.data.AllProgs (·.Writes Forms.VectorPermute.Ext.data.writes) := by
  wk_walk

theorem Forms.VectorPermute.Uzp2.writes_ok :
    Forms.VectorPermute.Uzp2.data.AllProgs (·.Writes Forms.VectorPermute.Uzp2.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
