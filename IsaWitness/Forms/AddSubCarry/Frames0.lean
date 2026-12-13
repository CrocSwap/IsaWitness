module
public import IsaWitness.Forms.AddSubCarry.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.AddSubCarry.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

fk_frame Forms.AddSubCarry.resultFrames

theorem Forms.AddSubCarry.Adcs.framesOk :
    Forms.AddSubCarry.Adcs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubCarry.Adc.framesOk :
    Forms.AddSubCarry.Adc.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubCarry.Sbcs.framesOk :
    Forms.AddSubCarry.Sbcs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubCarry.Sbc.framesOk :
    Forms.AddSubCarry.Sbc.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
