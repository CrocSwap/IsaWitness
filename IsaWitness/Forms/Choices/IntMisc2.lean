module
public import IsaWitness.Forms.AddSubCarry.Table0
public import IsaWitness.Forms.AddSubExtend.Table0
public import IsaWitness.Forms.AddSubImm.Table0
public import IsaWitness.Forms.AddSubShift.Table0
public import IsaWitness.Forms.AddressRelative.Table0
public import IsaWitness.Forms.Bitfield.Table0
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Conditional.Table0
public import IsaWitness.Forms.Crc.Table0
public import IsaWitness.Forms.Crypto.Table0
public import IsaWitness.Forms.Cssc.Table0
public import IsaWitness.Forms.Divide.Table0
public import IsaWitness.Forms.Extract.Table0
public import IsaWitness.Forms.FlagManipulate.Table0
public import IsaWitness.Forms.IntegerPac.Table0
public import IsaWitness.Forms.LeadingCount.Table0
public import IsaWitness.Forms.LogicalImm.Table0
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.MoveWide.Table0
public import IsaWitness.Forms.Multiply.Table0
public import IsaWitness.Forms.MultiplySubLong.Table0
public import IsaWitness.Forms.Reversal.Table0
public import IsaWitness.Forms.SubtractPointer.Table0
public import IsaWitness.Forms.Sve.Table0
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.VariableShift.Table0
public import IsaWitness.Forms.VectorLogical.Table0
public import IsaWitness.Forms.VectorPermute.Table0
public import IsaWitness.Forms.VectorTransfer.Table0
public import IsaWitness.Forms.Kit.Choices.Table

/-! Consolidated `choices_ok` for misc chunk 2 (D924). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubCarry.Sbcs.choices_ok :
    Forms.AddSubCarry.Sbcs.data.AllProgs
      (·.ChoiceSites Forms.AddSubCarry.Sbcs.data.choices) := by
  ch_walk

theorem Forms.AddSubExtend.Subs.choices_ok :
    Forms.AddSubExtend.Subs.data.AllProgs
      (·.ChoiceSites Forms.AddSubExtend.Subs.data.choices) := by
  ch_walk

theorem Forms.AddSubImm.Sub.choices_ok :
    Forms.AddSubImm.Sub.data.AllProgs
      (·.ChoiceSites Forms.AddSubImm.Sub.data.choices) := by
  ch_walk

theorem Forms.AddSubImm.Subs.choices_ok :
    Forms.AddSubImm.Subs.data.AllProgs
      (·.ChoiceSites Forms.AddSubImm.Subs.data.choices) := by
  ch_walk

theorem Forms.AddSubShift.Sub.choices_ok :
    Forms.AddSubShift.Sub.data.AllProgs
      (·.ChoiceSites Forms.AddSubShift.Sub.data.choices) := by
  ch_walk

theorem Forms.AddressRelative.Adr.choices_ok :
    Forms.AddressRelative.Adr.data.AllProgs
      (·.ChoiceSites Forms.AddressRelative.Adr.data.choices) := by
  ch_walk

theorem Forms.Bitfield.Ubfm.choices_ok :
    Forms.Bitfield.Ubfm.data.AllProgs
      (·.ChoiceSites Forms.Bitfield.Ubfm.data.choices) := by
  ch_walk

theorem Forms.Branch.RETA.choices_ok :
    Forms.Branch.RETA.data.AllProgs
      (·.ChoiceSites Forms.Branch.RETA.data.choices) := by
  ch_walk

theorem Forms.Branch.TBNZ.choices_ok :
    Forms.Branch.TBNZ.data.AllProgs
      (·.ChoiceSites Forms.Branch.TBNZ.data.choices) := by
  ch_walk

theorem Forms.Branch.BR.choices_ok :
    Forms.Branch.BR.data.AllProgs
      (·.ChoiceSites Forms.Branch.BR.data.choices) := by
  ch_walk

theorem Forms.Branch.RET.choices_ok :
    Forms.Branch.RET.data.AllProgs
      (·.ChoiceSites Forms.Branch.RET.data.choices) := by
  ch_walk

theorem Forms.Branch.BRA.choices_ok :
    Forms.Branch.BRA.data.AllProgs
      (·.ChoiceSites Forms.Branch.BRA.data.choices) := by
  ch_walk

theorem Forms.Branch.DRPS.choices_ok :
    Forms.Branch.DRPS.data.AllProgs
      (·.ChoiceSites Forms.Branch.DRPS.data.choices) := by
  ch_walk

theorem Forms.Conditional.CcmnImm.choices_ok :
    Forms.Conditional.CcmnImm.data.AllProgs
      (·.ChoiceSites Forms.Conditional.CcmnImm.data.choices) := by
  ch_walk

theorem Forms.Conditional.Csinc.choices_ok :
    Forms.Conditional.Csinc.data.AllProgs
      (·.ChoiceSites Forms.Conditional.Csinc.data.choices) := by
  ch_walk

theorem Forms.Conditional.CcmnReg.choices_ok :
    Forms.Conditional.CcmnReg.data.AllProgs
      (·.ChoiceSites Forms.Conditional.CcmnReg.data.choices) := by
  ch_walk

theorem Forms.Crypto.SM3PARTW2.choices_ok :
    Forms.Crypto.SM3PARTW2.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SM3PARTW2.data.choices) := by
  ch_walk

theorem Forms.Crypto.SHA256SU1.choices_ok :
    Forms.Crypto.SHA256SU1.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SHA256SU1.data.choices) := by
  ch_walk

theorem Forms.Crypto.SHA512H2.choices_ok :
    Forms.Crypto.SHA512H2.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SHA512H2.data.choices) := by
  ch_walk

theorem Forms.Crypto.SM3TT1B.choices_ok :
    Forms.Crypto.SM3TT1B.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SM3TT1B.data.choices) := by
  ch_walk

theorem Forms.Crypto.SHA512SU0.choices_ok :
    Forms.Crypto.SHA512SU0.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SHA512SU0.data.choices) := by
  ch_walk

theorem Forms.Crypto.AESIMC.choices_ok :
    Forms.Crypto.AESIMC.data.AllProgs
      (·.ChoiceSites Forms.Crypto.AESIMC.data.choices) := by
  ch_walk

theorem Forms.Crypto.SHA512SU1.choices_ok :
    Forms.Crypto.SHA512SU1.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SHA512SU1.data.choices) := by
  ch_walk

theorem Forms.Crypto.SHA1SU0.choices_ok :
    Forms.Crypto.SHA1SU0.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SHA1SU0.data.choices) := by
  ch_walk

theorem Forms.Crypto.SHA1M.choices_ok :
    Forms.Crypto.SHA1M.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SHA1M.data.choices) := by
  ch_walk

theorem Forms.Crypto.SM4E.choices_ok :
    Forms.Crypto.SM4E.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SM4E.data.choices) := by
  ch_walk

theorem Forms.Crypto.SHA1C.choices_ok :
    Forms.Crypto.SHA1C.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SHA1C.data.choices) := by
  ch_walk

theorem Forms.Cssc.Smax.choices_ok :
    Forms.Cssc.Smax.data.AllProgs
      (·.ChoiceSites Forms.Cssc.Smax.data.choices) := by
  ch_walk

theorem Forms.Cssc.Cnt.choices_ok :
    Forms.Cssc.Cnt.data.AllProgs
      (·.ChoiceSites Forms.Cssc.Cnt.data.choices) := by
  ch_walk

theorem Forms.Divide.Udiv.choices_ok :
    Forms.Divide.Udiv.data.AllProgs
      (·.ChoiceSites Forms.Divide.Udiv.data.choices) := by
  ch_walk

theorem Forms.FlagManipulate.Cfinv.choices_ok :
    Forms.FlagManipulate.Cfinv.data.AllProgs
      (·.ChoiceSites Forms.FlagManipulate.Cfinv.data.choices) := by
  ch_walk

theorem Forms.FlagManipulate.Axflag.choices_ok :
    Forms.FlagManipulate.Axflag.data.AllProgs
      (·.ChoiceSites Forms.FlagManipulate.Axflag.data.choices) := by
  ch_walk

theorem Forms.IntegerPac.Pacib.choices_ok :
    Forms.IntegerPac.Pacib.data.AllProgs
      (·.ChoiceSites Forms.IntegerPac.Pacib.data.choices) := by
  ch_walk

theorem Forms.IntegerPac.Pacda.choices_ok :
    Forms.IntegerPac.Pacda.data.AllProgs
      (·.ChoiceSites Forms.IntegerPac.Pacda.data.choices) := by
  ch_walk

theorem Forms.IntegerPac.Pacia.choices_ok :
    Forms.IntegerPac.Pacia.data.AllProgs
      (·.ChoiceSites Forms.IntegerPac.Pacia.data.choices) := by
  ch_walk

theorem Forms.LeadingCount.Clz.choices_ok :
    Forms.LeadingCount.Clz.data.AllProgs
      (·.ChoiceSites Forms.LeadingCount.Clz.data.choices) := by
  ch_walk

theorem Forms.LogicalImm.And.choices_ok :
    Forms.LogicalImm.And.data.AllProgs
      (·.ChoiceSites Forms.LogicalImm.And.data.choices) := by
  ch_walk

theorem Forms.LogicalShift.Orn.choices_ok :
    Forms.LogicalShift.Orn.data.AllProgs
      (·.ChoiceSites Forms.LogicalShift.Orn.data.choices) := by
  ch_walk

theorem Forms.LogicalShift.Bics.choices_ok :
    Forms.LogicalShift.Bics.data.AllProgs
      (·.ChoiceSites Forms.LogicalShift.Bics.data.choices) := by
  ch_walk

theorem Forms.LogicalShift.Eor.choices_ok :
    Forms.LogicalShift.Eor.data.AllProgs
      (·.ChoiceSites Forms.LogicalShift.Eor.data.choices) := by
  ch_walk

theorem Forms.MoveWide.Movk.choices_ok :
    Forms.MoveWide.Movk.data.AllProgs
      (·.ChoiceSites Forms.MoveWide.Movk.data.choices) := by
  ch_walk

theorem Forms.Multiply.Umaddl.choices_ok :
    Forms.Multiply.Umaddl.data.AllProgs
      (·.ChoiceSites Forms.Multiply.Umaddl.data.choices) := by
  ch_walk

theorem Forms.Multiply.Smulh.choices_ok :
    Forms.Multiply.Smulh.data.AllProgs
      (·.ChoiceSites Forms.Multiply.Smulh.data.choices) := by
  ch_walk

theorem Forms.MultiplySubLong.Smsubl.choices_ok :
    Forms.MultiplySubLong.Smsubl.data.AllProgs
      (·.ChoiceSites Forms.MultiplySubLong.Smsubl.data.choices) := by
  ch_walk

theorem Forms.Reversal.Rbit.choices_ok :
    Forms.Reversal.Rbit.data.AllProgs
      (·.ChoiceSites Forms.Reversal.Rbit.data.choices) := by
  ch_walk

theorem Forms.SubtractPointer.Subp.choices_ok :
    Forms.SubtractPointer.Subp.data.AllProgs
      (·.ChoiceSites Forms.SubtractPointer.Subp.data.choices) := by
  ch_walk

theorem Forms.System.Autib.choices_ok :
    Forms.System.Autib.data.AllProgs
      (·.ChoiceSites Forms.System.Autib.data.choices) := by
  ch_walk

theorem Forms.System.Udf.choices_ok :
    Forms.System.Udf.data.AllProgs
      (·.ChoiceSites Forms.System.Udf.data.choices) := by
  ch_walk

theorem Forms.System.Isb.choices_ok :
    Forms.System.Isb.data.AllProgs
      (·.ChoiceSites Forms.System.Isb.data.choices) := by
  ch_walk

theorem Forms.System.Esb.choices_ok :
    Forms.System.Esb.data.AllProgs
      (·.ChoiceSites Forms.System.Esb.data.choices) := by
  ch_walk

theorem Forms.System.Tsb.choices_ok :
    Forms.System.Tsb.data.AllProgs
      (·.ChoiceSites Forms.System.Tsb.data.choices) := by
  ch_walk

theorem Forms.System.Yield.choices_ok :
    Forms.System.Yield.data.AllProgs
      (·.ChoiceSites Forms.System.Yield.data.choices) := by
  ch_walk

theorem Forms.System.Sb.choices_ok :
    Forms.System.Sb.data.AllProgs
      (·.ChoiceSites Forms.System.Sb.data.choices) := by
  ch_walk

theorem Forms.System.Hint.choices_ok :
    Forms.System.Hint.data.AllProgs
      (·.ChoiceSites Forms.System.Hint.data.choices) := by
  ch_walk

theorem Forms.System.Clrbhb.choices_ok :
    Forms.System.Clrbhb.data.AllProgs
      (·.ChoiceSites Forms.System.Clrbhb.data.choices) := by
  ch_walk

theorem Forms.System.DsbNxs.choices_ok :
    Forms.System.DsbNxs.data.AllProgs
      (·.ChoiceSites Forms.System.DsbNxs.data.choices) := by
  ch_walk

theorem Forms.VariableShift.Lsrv.choices_ok :
    Forms.VariableShift.Lsrv.data.AllProgs
      (·.ChoiceSites Forms.VariableShift.Lsrv.data.choices) := by
  ch_walk

theorem Forms.VectorLogical.BicImm.choices_ok :
    Forms.VectorLogical.BicImm.data.AllProgs
      (·.ChoiceSites Forms.VectorLogical.BicImm.data.choices) := by
  ch_walk

theorem Forms.VectorLogical.Not.choices_ok :
    Forms.VectorLogical.Not.data.AllProgs
      (·.ChoiceSites Forms.VectorLogical.Not.data.choices) := by
  ch_walk

theorem Forms.VectorLogical.BicReg.choices_ok :
    Forms.VectorLogical.BicReg.data.AllProgs
      (·.ChoiceSites Forms.VectorLogical.BicReg.data.choices) := by
  ch_walk

theorem Forms.VectorLogical.Bit.choices_ok :
    Forms.VectorLogical.Bit.data.AllProgs
      (·.ChoiceSites Forms.VectorLogical.Bit.data.choices) := by
  ch_walk

theorem Forms.VectorLogical.FmovImmediate.choices_ok :
    Forms.VectorLogical.FmovImmediate.data.AllProgs
      (·.ChoiceSites Forms.VectorLogical.FmovImmediate.data.choices) := by
  ch_walk

theorem Forms.VectorPermute.Zip1.choices_ok :
    Forms.VectorPermute.Zip1.data.AllProgs
      (·.ChoiceSites Forms.VectorPermute.Zip1.data.choices) := by
  ch_walk

theorem Forms.VectorPermute.Uzp1.choices_ok :
    Forms.VectorPermute.Uzp1.data.AllProgs
      (·.ChoiceSites Forms.VectorPermute.Uzp1.data.choices) := by
  ch_walk

theorem Forms.VectorPermute.Uzp2.choices_ok :
    Forms.VectorPermute.Uzp2.data.AllProgs
      (·.ChoiceSites Forms.VectorPermute.Uzp2.data.choices) := by
  ch_walk

theorem Forms.VectorTransfer.Tbl.choices_ok :
    Forms.VectorTransfer.Tbl.data.AllProgs
      (·.ChoiceSites Forms.VectorTransfer.Tbl.data.choices) := by
  ch_walk

theorem Forms.VectorTransfer.DupGeneral.choices_ok :
    Forms.VectorTransfer.DupGeneral.data.AllProgs
      (·.ChoiceSites Forms.VectorTransfer.DupGeneral.data.choices) := by
  ch_walk

theorem Forms.VectorTransfer.DupVector.choices_ok :
    Forms.VectorTransfer.DupVector.data.AllProgs
      (·.ChoiceSites Forms.VectorTransfer.DupVector.data.choices) := by
  ch_walk

end
end IsaWitness.Forms.Impl
