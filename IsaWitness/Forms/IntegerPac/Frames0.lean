module
public import IsaWitness.Forms.IntegerPac.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.IntegerPac.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.IntegerPac.Pacga.framesOk :
    Forms.IntegerPac.Pacga.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Pacib.framesOk :
    Forms.IntegerPac.Pacib.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Xpac.framesOk :
    Forms.IntegerPac.Xpac.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Autia.framesOk :
    Forms.IntegerPac.Autia.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Pacda.framesOk :
    Forms.IntegerPac.Pacda.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Autda.framesOk :
    Forms.IntegerPac.Autda.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Autdb.framesOk :
    Forms.IntegerPac.Autdb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Pacia.framesOk :
    Forms.IntegerPac.Pacia.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Pacdb.framesOk :
    Forms.IntegerPac.Pacdb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Autib.framesOk :
    Forms.IntegerPac.Autib.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
