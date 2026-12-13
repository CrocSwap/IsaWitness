module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.Crypto.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Crypto.SM3PARTW2.raiseKinds_ok :
    Forms.Crypto.SM3PARTW2.data.AllProgs
      (·.Raises Forms.Crypto.SM3PARTW2.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SM4EKEY.raiseKinds_ok :
    Forms.Crypto.SM4EKEY.data.AllProgs
      (·.Raises Forms.Crypto.SM4EKEY.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.AESMC.raiseKinds_ok :
    Forms.Crypto.AESMC.data.AllProgs
      (·.Raises Forms.Crypto.AESMC.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SHA256SU1.raiseKinds_ok :
    Forms.Crypto.SHA256SU1.data.AllProgs
      (·.Raises Forms.Crypto.SHA256SU1.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SHA256H.raiseKinds_ok :
    Forms.Crypto.SHA256H.data.AllProgs
      (·.Raises Forms.Crypto.SHA256H.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SHA1H.raiseKinds_ok :
    Forms.Crypto.SHA1H.data.AllProgs
      (·.Raises Forms.Crypto.SHA1H.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SHA512H2.raiseKinds_ok :
    Forms.Crypto.SHA512H2.data.AllProgs
      (·.Raises Forms.Crypto.SHA512H2.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.XAR.raiseKinds_ok :
    Forms.Crypto.XAR.data.AllProgs
      (·.Raises Forms.Crypto.XAR.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.AESD.raiseKinds_ok :
    Forms.Crypto.AESD.data.AllProgs
      (·.Raises Forms.Crypto.AESD.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SM3TT1B.raiseKinds_ok :
    Forms.Crypto.SM3TT1B.data.AllProgs
      (·.Raises Forms.Crypto.SM3TT1B.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SM3TT2B.raiseKinds_ok :
    Forms.Crypto.SM3TT2B.data.AllProgs
      (·.Raises Forms.Crypto.SM3TT2B.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SHA256SU0.raiseKinds_ok :
    Forms.Crypto.SHA256SU0.data.AllProgs
      (·.Raises Forms.Crypto.SHA256SU0.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
