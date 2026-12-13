module
public import IsaWitness.Forms.FlagManipulate.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.FlagManipulate.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame Forms.FlagManipulate.Axflag.write_frame
fk_frame Forms.FlagManipulate.Cfinv.write_frame
fk_frame Forms.FlagManipulate.Xaflag.write_frame
fk_frame Forms.FlagManipulate.frames

theorem Forms.FlagManipulate.Cfinv.framesOk :
    Forms.FlagManipulate.Cfinv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.FlagManipulate.Setf.framesOk :
    Forms.FlagManipulate.Setf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.FlagManipulate.Xaflag.framesOk :
    Forms.FlagManipulate.Xaflag.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.FlagManipulate.Axflag.framesOk :
    Forms.FlagManipulate.Axflag.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.FlagManipulate.Rmif.framesOk :
    Forms.FlagManipulate.Rmif.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
