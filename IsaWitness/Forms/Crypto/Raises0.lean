module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Coalesced Raises facts (D907). -/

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

theorem Forms.Crypto.SHA512SU0.raiseKinds_ok :
    Forms.Crypto.SHA512SU0.data.AllProgs
      (·.Raises Forms.Crypto.SHA512SU0.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SM3SS1.raiseKinds_ok :
    Forms.Crypto.SM3SS1.data.AllProgs
      (·.Raises Forms.Crypto.SM3SS1.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.AESE.raiseKinds_ok :
    Forms.Crypto.AESE.data.AllProgs
      (·.Raises Forms.Crypto.AESE.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.AESIMC.raiseKinds_ok :
    Forms.Crypto.AESIMC.data.AllProgs
      (·.Raises Forms.Crypto.AESIMC.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SHA256H2.raiseKinds_ok :
    Forms.Crypto.SHA256H2.data.AllProgs
      (·.Raises Forms.Crypto.SHA256H2.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SHA1P.raiseKinds_ok :
    Forms.Crypto.SHA1P.data.AllProgs
      (·.Raises Forms.Crypto.SHA1P.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SHA512SU1.raiseKinds_ok :
    Forms.Crypto.SHA512SU1.data.AllProgs
      (·.Raises Forms.Crypto.SHA512SU1.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.EOR3.raiseKinds_ok :
    Forms.Crypto.EOR3.data.AllProgs
      (·.Raises Forms.Crypto.EOR3.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SM3TT1A.raiseKinds_ok :
    Forms.Crypto.SM3TT1A.data.AllProgs
      (·.Raises Forms.Crypto.SM3TT1A.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SHA1SU0.raiseKinds_ok :
    Forms.Crypto.SHA1SU0.data.AllProgs
      (·.Raises Forms.Crypto.SHA1SU0.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.BCAX.raiseKinds_ok :
    Forms.Crypto.BCAX.data.AllProgs
      (·.Raises Forms.Crypto.BCAX.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.RAX1.raiseKinds_ok :
    Forms.Crypto.RAX1.data.AllProgs
      (·.Raises Forms.Crypto.RAX1.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SHA1M.raiseKinds_ok :
    Forms.Crypto.SHA1M.data.AllProgs
      (·.Raises Forms.Crypto.SHA1M.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.PMULL.raiseKinds_ok :
    Forms.Crypto.PMULL.data.AllProgs
      (·.Raises Forms.Crypto.PMULL.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SM3TT2A.raiseKinds_ok :
    Forms.Crypto.SM3TT2A.data.AllProgs
      (·.Raises Forms.Crypto.SM3TT2A.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SM4E.raiseKinds_ok :
    Forms.Crypto.SM4E.data.AllProgs
      (·.Raises Forms.Crypto.SM4E.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SHA512H.raiseKinds_ok :
    Forms.Crypto.SHA512H.data.AllProgs
      (·.Raises Forms.Crypto.SHA512H.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SM3PARTW1.raiseKinds_ok :
    Forms.Crypto.SM3PARTW1.data.AllProgs
      (·.Raises Forms.Crypto.SM3PARTW1.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SHA1C.raiseKinds_ok :
    Forms.Crypto.SHA1C.data.AllProgs
      (·.Raises Forms.Crypto.SHA1C.data.raiseKinds) := by
  rk_walk

theorem Forms.Crypto.SHA1SU1.raiseKinds_ok :
    Forms.Crypto.SHA1SU1.data.AllProgs
      (·.Raises Forms.Crypto.SHA1SU1.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
