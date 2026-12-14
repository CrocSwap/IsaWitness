module
public import IsaWitness.Forms.VectorLogical.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Coalesced Raises facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.VectorLogical.BicImm.raiseKinds_ok :
    Forms.VectorLogical.BicImm.data.AllProgs
      (·.Raises Forms.VectorLogical.BicImm.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.Movi.raiseKinds_ok :
    Forms.VectorLogical.Movi.data.AllProgs
      (·.Raises Forms.VectorLogical.Movi.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.Bsl.raiseKinds_ok :
    Forms.VectorLogical.Bsl.data.AllProgs
      (·.Raises Forms.VectorLogical.Bsl.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.Not.raiseKinds_ok :
    Forms.VectorLogical.Not.data.AllProgs
      (·.Raises Forms.VectorLogical.Not.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.Eor.raiseKinds_ok :
    Forms.VectorLogical.Eor.data.AllProgs
      (·.Raises Forms.VectorLogical.Eor.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.Mvni.raiseKinds_ok :
    Forms.VectorLogical.Mvni.data.AllProgs
      (·.Raises Forms.VectorLogical.Mvni.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.BicReg.raiseKinds_ok :
    Forms.VectorLogical.BicReg.data.AllProgs
      (·.Raises Forms.VectorLogical.BicReg.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.Orn.raiseKinds_ok :
    Forms.VectorLogical.Orn.data.AllProgs
      (·.Raises Forms.VectorLogical.Orn.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.Bif.raiseKinds_ok :
    Forms.VectorLogical.Bif.data.AllProgs
      (·.Raises Forms.VectorLogical.Bif.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.Bit.raiseKinds_ok :
    Forms.VectorLogical.Bit.data.AllProgs
      (·.Raises Forms.VectorLogical.Bit.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.OrrReg.raiseKinds_ok :
    Forms.VectorLogical.OrrReg.data.AllProgs
      (·.Raises Forms.VectorLogical.OrrReg.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.And.raiseKinds_ok :
    Forms.VectorLogical.And.data.AllProgs
      (·.Raises Forms.VectorLogical.And.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.FmovImmediate.raiseKinds_ok :
    Forms.VectorLogical.FmovImmediate.data.AllProgs
      (·.Raises Forms.VectorLogical.FmovImmediate.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.FmovHalfImmediate.raiseKinds_ok :
    Forms.VectorLogical.FmovHalfImmediate.data.AllProgs
      (·.Raises Forms.VectorLogical.FmovHalfImmediate.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorLogical.OrrImm.raiseKinds_ok :
    Forms.VectorLogical.OrrImm.data.AllProgs
      (·.Raises Forms.VectorLogical.OrrImm.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
