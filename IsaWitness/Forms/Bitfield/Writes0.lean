module
public import IsaWitness.Forms.Bitfield.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.Bitfield.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Bitfield.Bfm.writes_ok :
    Forms.Bitfield.Bfm.data.AllProgs (·.Writes Forms.Bitfield.Bfm.data.writes) := by
  wk_walk

theorem Forms.Bitfield.Sbfm.writes_ok :
    Forms.Bitfield.Sbfm.data.AllProgs (·.Writes Forms.Bitfield.Sbfm.data.writes) := by
  wk_walk

theorem Forms.Bitfield.Ubfm.writes_ok :
    Forms.Bitfield.Ubfm.data.AllProgs (·.Writes Forms.Bitfield.Ubfm.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
