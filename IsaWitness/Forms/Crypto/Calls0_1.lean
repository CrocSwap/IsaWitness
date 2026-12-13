module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.Crypto.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Crypto.SHA512SU0.calls_ok :
    Forms.Crypto.SHA512SU0.data.AllProgs (·.Calls Forms.Crypto.SHA512SU0.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM3SS1.calls_ok :
    Forms.Crypto.SM3SS1.data.AllProgs (·.Calls Forms.Crypto.SM3SS1.data.calls) := by
  ck_walk

theorem Forms.Crypto.AESE.calls_ok :
    Forms.Crypto.AESE.data.AllProgs (·.Calls Forms.Crypto.AESE.data.calls) := by
  ck_walk

theorem Forms.Crypto.AESIMC.calls_ok :
    Forms.Crypto.AESIMC.data.AllProgs (·.Calls Forms.Crypto.AESIMC.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA256H2.calls_ok :
    Forms.Crypto.SHA256H2.data.AllProgs (·.Calls Forms.Crypto.SHA256H2.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA1P.calls_ok :
    Forms.Crypto.SHA1P.data.AllProgs (·.Calls Forms.Crypto.SHA1P.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA512SU1.calls_ok :
    Forms.Crypto.SHA512SU1.data.AllProgs (·.Calls Forms.Crypto.SHA512SU1.data.calls) := by
  ck_walk

theorem Forms.Crypto.EOR3.calls_ok :
    Forms.Crypto.EOR3.data.AllProgs (·.Calls Forms.Crypto.EOR3.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM3TT1A.calls_ok :
    Forms.Crypto.SM3TT1A.data.AllProgs (·.Calls Forms.Crypto.SM3TT1A.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA1SU0.calls_ok :
    Forms.Crypto.SHA1SU0.data.AllProgs (·.Calls Forms.Crypto.SHA1SU0.data.calls) := by
  ck_walk

theorem Forms.Crypto.BCAX.calls_ok :
    Forms.Crypto.BCAX.data.AllProgs (·.Calls Forms.Crypto.BCAX.data.calls) := by
  ck_walk

theorem Forms.Crypto.RAX1.calls_ok :
    Forms.Crypto.RAX1.data.AllProgs (·.Calls Forms.Crypto.RAX1.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
