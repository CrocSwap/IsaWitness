module
public import IsaWitness.Forms.VectorLogical.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorLogical.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorLogical.BicImm.writes_ok :
    Forms.VectorLogical.BicImm.data.AllProgs (·.Writes Forms.VectorLogical.BicImm.data.writes) := by
  wk_walk

theorem Forms.VectorLogical.Movi.writes_ok :
    Forms.VectorLogical.Movi.data.AllProgs (·.Writes Forms.VectorLogical.Movi.data.writes) := by
  wk_walk

theorem Forms.VectorLogical.Bsl.writes_ok :
    Forms.VectorLogical.Bsl.data.AllProgs (·.Writes Forms.VectorLogical.Bsl.data.writes) := by
  wk_walk

theorem Forms.VectorLogical.Not.writes_ok :
    Forms.VectorLogical.Not.data.AllProgs (·.Writes Forms.VectorLogical.Not.data.writes) := by
  wk_walk

theorem Forms.VectorLogical.Eor.writes_ok :
    Forms.VectorLogical.Eor.data.AllProgs (·.Writes Forms.VectorLogical.Eor.data.writes) := by
  wk_walk

theorem Forms.VectorLogical.Mvni.writes_ok :
    Forms.VectorLogical.Mvni.data.AllProgs (·.Writes Forms.VectorLogical.Mvni.data.writes) := by
  wk_walk

theorem Forms.VectorLogical.BicReg.writes_ok :
    Forms.VectorLogical.BicReg.data.AllProgs (·.Writes Forms.VectorLogical.BicReg.data.writes) := by
  wk_walk

theorem Forms.VectorLogical.Orn.writes_ok :
    Forms.VectorLogical.Orn.data.AllProgs (·.Writes Forms.VectorLogical.Orn.data.writes) := by
  wk_walk

theorem Forms.VectorLogical.Bif.writes_ok :
    Forms.VectorLogical.Bif.data.AllProgs (·.Writes Forms.VectorLogical.Bif.data.writes) := by
  wk_walk

theorem Forms.VectorLogical.Bit.writes_ok :
    Forms.VectorLogical.Bit.data.AllProgs (·.Writes Forms.VectorLogical.Bit.data.writes) := by
  wk_walk

theorem Forms.VectorLogical.OrrReg.writes_ok :
    Forms.VectorLogical.OrrReg.data.AllProgs (·.Writes Forms.VectorLogical.OrrReg.data.writes) := by
  wk_walk

theorem Forms.VectorLogical.And.writes_ok :
    Forms.VectorLogical.And.data.AllProgs (·.Writes Forms.VectorLogical.And.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
