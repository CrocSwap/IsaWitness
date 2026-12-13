module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.Crypto.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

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

end
end IsaWitness.Forms.Impl
