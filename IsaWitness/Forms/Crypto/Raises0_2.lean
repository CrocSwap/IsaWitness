module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.Crypto.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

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
