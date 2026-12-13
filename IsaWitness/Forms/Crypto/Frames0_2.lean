module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.Crypto.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Crypto.SHA1M.framesOk :
    Forms.Crypto.SHA1M.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.PMULL.framesOk :
    Forms.Crypto.PMULL.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SM3TT2A.framesOk :
    Forms.Crypto.SM3TT2A.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SM4E.framesOk :
    Forms.Crypto.SM4E.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SHA512H.framesOk :
    Forms.Crypto.SHA512H.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SM3PARTW1.framesOk :
    Forms.Crypto.SM3PARTW1.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SHA1C.framesOk :
    Forms.Crypto.SHA1C.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SHA1SU1.framesOk :
    Forms.Crypto.SHA1SU1.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
