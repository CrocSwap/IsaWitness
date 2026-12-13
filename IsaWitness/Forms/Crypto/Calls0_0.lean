module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.Crypto.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Crypto.SM3PARTW2.calls_ok :
    Forms.Crypto.SM3PARTW2.data.AllProgs (·.Calls Forms.Crypto.SM3PARTW2.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM4EKEY.calls_ok :
    Forms.Crypto.SM4EKEY.data.AllProgs (·.Calls Forms.Crypto.SM4EKEY.data.calls) := by
  ck_walk

theorem Forms.Crypto.AESMC.calls_ok :
    Forms.Crypto.AESMC.data.AllProgs (·.Calls Forms.Crypto.AESMC.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA256SU1.calls_ok :
    Forms.Crypto.SHA256SU1.data.AllProgs (·.Calls Forms.Crypto.SHA256SU1.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA256H.calls_ok :
    Forms.Crypto.SHA256H.data.AllProgs (·.Calls Forms.Crypto.SHA256H.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA1H.calls_ok :
    Forms.Crypto.SHA1H.data.AllProgs (·.Calls Forms.Crypto.SHA1H.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA512H2.calls_ok :
    Forms.Crypto.SHA512H2.data.AllProgs (·.Calls Forms.Crypto.SHA512H2.data.calls) := by
  ck_walk

theorem Forms.Crypto.XAR.calls_ok :
    Forms.Crypto.XAR.data.AllProgs (·.Calls Forms.Crypto.XAR.data.calls) := by
  ck_walk

theorem Forms.Crypto.AESD.calls_ok :
    Forms.Crypto.AESD.data.AllProgs (·.Calls Forms.Crypto.AESD.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM3TT1B.calls_ok :
    Forms.Crypto.SM3TT1B.data.AllProgs (·.Calls Forms.Crypto.SM3TT1B.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM3TT2B.calls_ok :
    Forms.Crypto.SM3TT2B.data.AllProgs (·.Calls Forms.Crypto.SM3TT2B.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA256SU0.calls_ok :
    Forms.Crypto.SHA256SU0.data.AllProgs (·.Calls Forms.Crypto.SHA256SU0.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
