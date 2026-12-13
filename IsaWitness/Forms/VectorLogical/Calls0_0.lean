module
public import IsaWitness.Forms.VectorLogical.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorLogical.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorLogical.BicImm.calls_ok :
    Forms.VectorLogical.BicImm.data.AllProgs (·.Calls Forms.VectorLogical.BicImm.data.calls) := by
  ck_walk

theorem Forms.VectorLogical.Movi.calls_ok :
    Forms.VectorLogical.Movi.data.AllProgs (·.Calls Forms.VectorLogical.Movi.data.calls) := by
  ck_walk

theorem Forms.VectorLogical.Bsl.calls_ok :
    Forms.VectorLogical.Bsl.data.AllProgs (·.Calls Forms.VectorLogical.Bsl.data.calls) := by
  ck_walk

theorem Forms.VectorLogical.Not.calls_ok :
    Forms.VectorLogical.Not.data.AllProgs (·.Calls Forms.VectorLogical.Not.data.calls) := by
  ck_walk

theorem Forms.VectorLogical.Eor.calls_ok :
    Forms.VectorLogical.Eor.data.AllProgs (·.Calls Forms.VectorLogical.Eor.data.calls) := by
  ck_walk

theorem Forms.VectorLogical.Mvni.calls_ok :
    Forms.VectorLogical.Mvni.data.AllProgs (·.Calls Forms.VectorLogical.Mvni.data.calls) := by
  ck_walk

theorem Forms.VectorLogical.BicReg.calls_ok :
    Forms.VectorLogical.BicReg.data.AllProgs (·.Calls Forms.VectorLogical.BicReg.data.calls) := by
  ck_walk

theorem Forms.VectorLogical.Orn.calls_ok :
    Forms.VectorLogical.Orn.data.AllProgs (·.Calls Forms.VectorLogical.Orn.data.calls) := by
  ck_walk

theorem Forms.VectorLogical.Bif.calls_ok :
    Forms.VectorLogical.Bif.data.AllProgs (·.Calls Forms.VectorLogical.Bif.data.calls) := by
  ck_walk

theorem Forms.VectorLogical.Bit.calls_ok :
    Forms.VectorLogical.Bit.data.AllProgs (·.Calls Forms.VectorLogical.Bit.data.calls) := by
  ck_walk

theorem Forms.VectorLogical.OrrReg.calls_ok :
    Forms.VectorLogical.OrrReg.data.AllProgs (·.Calls Forms.VectorLogical.OrrReg.data.calls) := by
  ck_walk

theorem Forms.VectorLogical.And.calls_ok :
    Forms.VectorLogical.And.data.AllProgs (·.Calls Forms.VectorLogical.And.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
