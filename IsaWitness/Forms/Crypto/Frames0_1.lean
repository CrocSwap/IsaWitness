module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Frame-preservation facts (`framesOk`) of the forms in `IsaWitness.Forms.Crypto.Table0`
(gen_frames.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Crypto.SHA512SU0.framesOk :
    Forms.Crypto.SHA512SU0.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SM3SS1.framesOk :
    Forms.Crypto.SM3SS1.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.AESE.framesOk :
    Forms.Crypto.AESE.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.AESIMC.framesOk :
    Forms.Crypto.AESIMC.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SHA256H2.framesOk :
    Forms.Crypto.SHA256H2.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SHA1P.framesOk :
    Forms.Crypto.SHA1P.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SHA512SU1.framesOk :
    Forms.Crypto.SHA512SU1.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.EOR3.framesOk :
    Forms.Crypto.EOR3.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SM3TT1A.framesOk :
    Forms.Crypto.SM3TT1A.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.SHA1SU0.framesOk :
    Forms.Crypto.SHA1SU0.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.BCAX.framesOk :
    Forms.Crypto.BCAX.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crypto.RAX1.framesOk :
    Forms.Crypto.RAX1.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
