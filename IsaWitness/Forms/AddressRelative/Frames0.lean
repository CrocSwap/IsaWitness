module
public import IsaWitness.Forms.AddressRelative.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.AddressRelative.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddressRelative.Adrp.framesOk :
    Forms.AddressRelative.Adrp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddressRelative.Adr.framesOk :
    Forms.AddressRelative.Adr.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
