module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.Crypto.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Crypto.SM3PARTW2.framesOk :
    Forms.Crypto.SM3PARTW2.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SM4EKEY.framesOk :
    Forms.Crypto.SM4EKEY.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.AESMC.framesOk :
    Forms.Crypto.AESMC.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SHA256SU1.framesOk :
    Forms.Crypto.SHA256SU1.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SHA256H.framesOk :
    Forms.Crypto.SHA256H.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SHA1H.framesOk :
    Forms.Crypto.SHA1H.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SHA512H2.framesOk :
    Forms.Crypto.SHA512H2.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.XAR.framesOk :
    Forms.Crypto.XAR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.AESD.framesOk :
    Forms.Crypto.AESD.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SM3TT1B.framesOk :
    Forms.Crypto.SM3TT1B.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SM3TT2B.framesOk :
    Forms.Crypto.SM3TT2B.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SHA256SU0.framesOk :
    Forms.Crypto.SHA256SU0.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
