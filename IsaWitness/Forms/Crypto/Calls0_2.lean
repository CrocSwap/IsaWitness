module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.Crypto.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Crypto.SHA1M.calls_ok :
    Forms.Crypto.SHA1M.data.AllProgs (·.Calls Forms.Crypto.SHA1M.data.calls) := by
  ck_walk

theorem Forms.Crypto.PMULL.calls_ok :
    Forms.Crypto.PMULL.data.AllProgs (·.Calls Forms.Crypto.PMULL.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM3TT2A.calls_ok :
    Forms.Crypto.SM3TT2A.data.AllProgs (·.Calls Forms.Crypto.SM3TT2A.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM4E.calls_ok :
    Forms.Crypto.SM4E.data.AllProgs (·.Calls Forms.Crypto.SM4E.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA512H.calls_ok :
    Forms.Crypto.SHA512H.data.AllProgs (·.Calls Forms.Crypto.SHA512H.data.calls) := by
  ck_walk

theorem Forms.Crypto.SM3PARTW1.calls_ok :
    Forms.Crypto.SM3PARTW1.data.AllProgs (·.Calls Forms.Crypto.SM3PARTW1.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA1C.calls_ok :
    Forms.Crypto.SHA1C.data.AllProgs (·.Calls Forms.Crypto.SHA1C.data.calls) := by
  ck_walk

theorem Forms.Crypto.SHA1SU1.calls_ok :
    Forms.Crypto.SHA1SU1.data.AllProgs (·.Calls Forms.Crypto.SHA1SU1.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
