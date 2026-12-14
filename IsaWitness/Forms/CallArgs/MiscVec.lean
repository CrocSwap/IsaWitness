module
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.IntegerPac.Table0
public import IsaWitness.Forms.VectorLogical.Table0
public import IsaWitness.Forms.VectorPermute.Table0
public import IsaWitness.Forms.VectorTransfer.Table0
public import IsaWitness.Forms.Kit.CallArgs.Table

/-! Consolidated `callArgs_ok` for Crypto and remaining vector/misc families (D906 cheap shape). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Forms.Kit.CallArgs.Rules
open IsaWitness.Forms.Kit.CallArgs.Walk
public section

theorem Forms.Crypto.SM3PARTW2.callArgs_ok :
    Forms.Crypto.SM3PARTW2.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SM4EKEY.callArgs_ok :
    Forms.Crypto.SM4EKEY.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.AESMC.callArgs_ok :
    Forms.Crypto.AESMC.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SHA256SU1.callArgs_ok :
    Forms.Crypto.SHA256SU1.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SHA256H.callArgs_ok :
    Forms.Crypto.SHA256H.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SHA1H.callArgs_ok :
    Forms.Crypto.SHA1H.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SHA512H2.callArgs_ok :
    Forms.Crypto.SHA512H2.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.XAR.callArgs_ok :
    Forms.Crypto.XAR.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.AESD.callArgs_ok :
    Forms.Crypto.AESD.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SM3TT1B.callArgs_ok :
    Forms.Crypto.SM3TT1B.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SM3TT2B.callArgs_ok :
    Forms.Crypto.SM3TT2B.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SHA256SU0.callArgs_ok :
    Forms.Crypto.SHA256SU0.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SHA512SU0.callArgs_ok :
    Forms.Crypto.SHA512SU0.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SM3SS1.callArgs_ok :
    Forms.Crypto.SM3SS1.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.AESE.callArgs_ok :
    Forms.Crypto.AESE.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.AESIMC.callArgs_ok :
    Forms.Crypto.AESIMC.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SHA256H2.callArgs_ok :
    Forms.Crypto.SHA256H2.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SHA1P.callArgs_ok :
    Forms.Crypto.SHA1P.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SHA512SU1.callArgs_ok :
    Forms.Crypto.SHA512SU1.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.EOR3.callArgs_ok :
    Forms.Crypto.EOR3.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SM3TT1A.callArgs_ok :
    Forms.Crypto.SM3TT1A.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SHA1SU0.callArgs_ok :
    Forms.Crypto.SHA1SU0.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.BCAX.callArgs_ok :
    Forms.Crypto.BCAX.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.RAX1.callArgs_ok :
    Forms.Crypto.RAX1.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SHA1M.callArgs_ok :
    Forms.Crypto.SHA1M.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.PMULL.callArgs_ok :
    Forms.Crypto.PMULL.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SM3TT2A.callArgs_ok :
    Forms.Crypto.SM3TT2A.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SM4E.callArgs_ok :
    Forms.Crypto.SM4E.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SHA512H.callArgs_ok :
    Forms.Crypto.SHA512H.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SM3PARTW1.callArgs_ok :
    Forms.Crypto.SM3PARTW1.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SHA1C.callArgs_ok :
    Forms.Crypto.SHA1C.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Crypto.SHA1SU1.callArgs_ok :
    Forms.Crypto.SHA1SU1.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.IntegerPac.Pacga.callArgs_ok :
    Forms.IntegerPac.Pacga.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.IntegerPac.Pacib.callArgs_ok :
    Forms.IntegerPac.Pacib.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.IntegerPac.Xpac.callArgs_ok :
    Forms.IntegerPac.Xpac.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.IntegerPac.Autia.callArgs_ok :
    Forms.IntegerPac.Autia.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.IntegerPac.Pacda.callArgs_ok :
    Forms.IntegerPac.Pacda.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.IntegerPac.Autda.callArgs_ok :
    Forms.IntegerPac.Autda.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.IntegerPac.Autdb.callArgs_ok :
    Forms.IntegerPac.Autdb.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.IntegerPac.Pacia.callArgs_ok :
    Forms.IntegerPac.Pacia.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.IntegerPac.Pacdb.callArgs_ok :
    Forms.IntegerPac.Pacdb.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.IntegerPac.Autib.callArgs_ok :
    Forms.IntegerPac.Autib.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorLogical.BicImm.callArgs_ok :
    Forms.VectorLogical.BicImm.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorLogical.Movi.callArgs_ok :
    Forms.VectorLogical.Movi.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorLogical.Bsl.callArgs_ok :
    Forms.VectorLogical.Bsl.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorLogical.Not.callArgs_ok :
    Forms.VectorLogical.Not.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorLogical.Eor.callArgs_ok :
    Forms.VectorLogical.Eor.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorLogical.Mvni.callArgs_ok :
    Forms.VectorLogical.Mvni.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorLogical.BicReg.callArgs_ok :
    Forms.VectorLogical.BicReg.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorLogical.Orn.callArgs_ok :
    Forms.VectorLogical.Orn.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorLogical.Bif.callArgs_ok :
    Forms.VectorLogical.Bif.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorLogical.Bit.callArgs_ok :
    Forms.VectorLogical.Bit.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorLogical.OrrReg.callArgs_ok :
    Forms.VectorLogical.OrrReg.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorLogical.And.callArgs_ok :
    Forms.VectorLogical.And.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorLogical.FmovImmediate.callArgs_ok :
    Forms.VectorLogical.FmovImmediate.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorLogical.FmovHalfImmediate.callArgs_ok :
    Forms.VectorLogical.FmovHalfImmediate.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorLogical.OrrImm.callArgs_ok :
    Forms.VectorLogical.OrrImm.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorPermute.Zip1.callArgs_ok :
    Forms.VectorPermute.Zip1.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorPermute.Trn2.callArgs_ok :
    Forms.VectorPermute.Trn2.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorPermute.Trn1.callArgs_ok :
    Forms.VectorPermute.Trn1.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorPermute.Uzp1.callArgs_ok :
    Forms.VectorPermute.Uzp1.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorPermute.Zip2.callArgs_ok :
    Forms.VectorPermute.Zip2.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorPermute.Ext.callArgs_ok :
    Forms.VectorPermute.Ext.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorPermute.Uzp2.callArgs_ok :
    Forms.VectorPermute.Uzp2.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorTransfer.InsGeneral.callArgs_ok :
    Forms.VectorTransfer.InsGeneral.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorTransfer.Umov.callArgs_ok :
    Forms.VectorTransfer.Umov.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorTransfer.Tbl.callArgs_ok :
    Forms.VectorTransfer.Tbl.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorTransfer.Smov.callArgs_ok :
    Forms.VectorTransfer.Smov.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorTransfer.InsVector.callArgs_ok :
    Forms.VectorTransfer.InsVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorTransfer.DupGeneral.callArgs_ok :
    Forms.VectorTransfer.DupGeneral.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorTransfer.DupScalar.callArgs_ok :
    Forms.VectorTransfer.DupScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorTransfer.Tbx.callArgs_ok :
    Forms.VectorTransfer.Tbx.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorTransfer.DupVector.callArgs_ok :
    Forms.VectorTransfer.DupVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

end
end IsaWitness.Forms.Impl
