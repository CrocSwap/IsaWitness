module
public import IsaWitness.Forms.VectorLogical.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Coalesced Frames facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.VectorLogical.BicImm.framesOk :
    Forms.VectorLogical.BicImm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.Movi.framesOk :
    Forms.VectorLogical.Movi.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.Bsl.framesOk :
    Forms.VectorLogical.Bsl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.Not.framesOk :
    Forms.VectorLogical.Not.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.Eor.framesOk :
    Forms.VectorLogical.Eor.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.Mvni.framesOk :
    Forms.VectorLogical.Mvni.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.BicReg.framesOk :
    Forms.VectorLogical.BicReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.Orn.framesOk :
    Forms.VectorLogical.Orn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.Bif.framesOk :
    Forms.VectorLogical.Bif.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.Bit.framesOk :
    Forms.VectorLogical.Bit.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.OrrReg.framesOk :
    Forms.VectorLogical.OrrReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.And.framesOk :
    Forms.VectorLogical.And.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.FmovImmediate.framesOk :
    Forms.VectorLogical.FmovImmediate.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.FmovHalfImmediate.framesOk :
    Forms.VectorLogical.FmovHalfImmediate.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorLogical.OrrImm.framesOk :
    Forms.VectorLogical.OrrImm.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
