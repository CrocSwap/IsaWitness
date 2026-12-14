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

/-! Consolidated `choices_ok` for misc chunk 0 (D924). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubCarry.Adcs.choices_ok :
    Forms.AddSubCarry.Adcs.data.AllProgs
      (·.ChoiceSites Forms.AddSubCarry.Adcs.data.choices) := by
  ch_walk

theorem Forms.AddSubCarry.Sbc.choices_ok :
    Forms.AddSubCarry.Sbc.data.AllProgs
      (·.ChoiceSites Forms.AddSubCarry.Sbc.data.choices) := by
  ch_walk

theorem Forms.AddSubExtend.Adds.choices_ok :
    Forms.AddSubExtend.Adds.data.AllProgs
      (·.ChoiceSites Forms.AddSubExtend.Adds.data.choices) := by
  ch_walk

theorem Forms.AddSubImm.Add.choices_ok :
    Forms.AddSubImm.Add.data.AllProgs
      (·.ChoiceSites Forms.AddSubImm.Add.data.choices) := by
  ch_walk

theorem Forms.AddSubShift.Add.choices_ok :
    Forms.AddSubShift.Add.data.AllProgs
      (·.ChoiceSites Forms.AddSubShift.Add.data.choices) := by
  ch_walk

theorem Forms.AddSubShift.Subs.choices_ok :
    Forms.AddSubShift.Subs.data.AllProgs
      (·.ChoiceSites Forms.AddSubShift.Subs.data.choices) := by
  ch_walk

theorem Forms.Bitfield.Bfm.choices_ok :
    Forms.Bitfield.Bfm.data.AllProgs
      (·.ChoiceSites Forms.Bitfield.Bfm.data.choices) := by
  ch_walk

theorem Forms.Branch.B.choices_ok :
    Forms.Branch.B.data.AllProgs
      (·.ChoiceSites Forms.Branch.B.data.choices) := by
  ch_walk

theorem Forms.Branch.BL.choices_ok :
    Forms.Branch.BL.data.AllProgs
      (·.ChoiceSites Forms.Branch.BL.data.choices) := by
  ch_walk

theorem Forms.Branch.CBNZ.choices_ok :
    Forms.Branch.CBNZ.data.AllProgs
      (·.ChoiceSites Forms.Branch.CBNZ.data.choices) := by
  ch_walk

theorem Forms.Branch.CBZ.choices_ok :
    Forms.Branch.CBZ.data.AllProgs
      (·.ChoiceSites Forms.Branch.CBZ.data.choices) := by
  ch_walk

theorem Forms.Branch.TBZ.choices_ok :
    Forms.Branch.TBZ.data.AllProgs
      (·.ChoiceSites Forms.Branch.TBZ.data.choices) := by
  ch_walk

theorem Forms.Branch.BTI.choices_ok :
    Forms.Branch.BTI.data.AllProgs
      (·.ChoiceSites Forms.Branch.BTI.data.choices) := by
  ch_walk

theorem Forms.Branch.BLR.choices_ok :
    Forms.Branch.BLR.data.AllProgs
      (·.ChoiceSites Forms.Branch.BLR.data.choices) := by
  ch_walk

theorem Forms.Conditional.Csinv.choices_ok :
    Forms.Conditional.Csinv.data.AllProgs
      (·.ChoiceSites Forms.Conditional.Csinv.data.choices) := by
  ch_walk

theorem Forms.Conditional.Csel.choices_ok :
    Forms.Conditional.Csel.data.AllProgs
      (·.ChoiceSites Forms.Conditional.Csel.data.choices) := by
  ch_walk

theorem Forms.Crc.Crc32c.choices_ok :
    Forms.Crc.Crc32c.data.AllProgs
      (·.ChoiceSites Forms.Crc.Crc32c.data.choices) := by
  ch_walk

theorem Forms.Crypto.SM4EKEY.choices_ok :
    Forms.Crypto.SM4EKEY.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SM4EKEY.data.choices) := by
  ch_walk

theorem Forms.Crypto.SHA256H.choices_ok :
    Forms.Crypto.SHA256H.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SHA256H.data.choices) := by
  ch_walk

theorem Forms.Crypto.XAR.choices_ok :
    Forms.Crypto.XAR.data.AllProgs
      (·.ChoiceSites Forms.Crypto.XAR.data.choices) := by
  ch_walk

theorem Forms.Crypto.SM3TT2B.choices_ok :
    Forms.Crypto.SM3TT2B.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SM3TT2B.data.choices) := by
  ch_walk

theorem Forms.Crypto.SM3SS1.choices_ok :
    Forms.Crypto.SM3SS1.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SM3SS1.data.choices) := by
  ch_walk

theorem Forms.Crypto.SHA256H2.choices_ok :
    Forms.Crypto.SHA256H2.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SHA256H2.data.choices) := by
  ch_walk

theorem Forms.Crypto.EOR3.choices_ok :
    Forms.Crypto.EOR3.data.AllProgs
      (·.ChoiceSites Forms.Crypto.EOR3.data.choices) := by
  ch_walk

theorem Forms.Crypto.BCAX.choices_ok :
    Forms.Crypto.BCAX.data.AllProgs
      (·.ChoiceSites Forms.Crypto.BCAX.data.choices) := by
  ch_walk

theorem Forms.Crypto.PMULL.choices_ok :
    Forms.Crypto.PMULL.data.AllProgs
      (·.ChoiceSites Forms.Crypto.PMULL.data.choices) := by
  ch_walk

theorem Forms.Crypto.SHA512H.choices_ok :
    Forms.Crypto.SHA512H.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SHA512H.data.choices) := by
  ch_walk

theorem Forms.Crypto.SHA1SU1.choices_ok :
    Forms.Crypto.SHA1SU1.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SHA1SU1.data.choices) := by
  ch_walk

theorem Forms.Cssc.Smin.choices_ok :
    Forms.Cssc.Smin.data.AllProgs
      (·.ChoiceSites Forms.Cssc.Smin.data.choices) := by
  ch_walk

theorem Forms.Cssc.Ctz.choices_ok :
    Forms.Cssc.Ctz.data.AllProgs
      (·.ChoiceSites Forms.Cssc.Ctz.data.choices) := by
  ch_walk

theorem Forms.Divide.Sdiv.choices_ok :
    Forms.Divide.Sdiv.data.AllProgs
      (·.ChoiceSites Forms.Divide.Sdiv.data.choices) := by
  ch_walk

theorem Forms.FlagManipulate.Setf.choices_ok :
    Forms.FlagManipulate.Setf.data.AllProgs
      (·.ChoiceSites Forms.FlagManipulate.Setf.data.choices) := by
  ch_walk

theorem Forms.FlagManipulate.Rmif.choices_ok :
    Forms.FlagManipulate.Rmif.data.AllProgs
      (·.ChoiceSites Forms.FlagManipulate.Rmif.data.choices) := by
  ch_walk

theorem Forms.IntegerPac.Xpac.choices_ok :
    Forms.IntegerPac.Xpac.data.AllProgs
      (·.ChoiceSites Forms.IntegerPac.Xpac.data.choices) := by
  ch_walk

theorem Forms.IntegerPac.Autda.choices_ok :
    Forms.IntegerPac.Autda.data.AllProgs
      (·.ChoiceSites Forms.IntegerPac.Autda.data.choices) := by
  ch_walk

theorem Forms.IntegerPac.Pacdb.choices_ok :
    Forms.IntegerPac.Pacdb.data.AllProgs
      (·.ChoiceSites Forms.IntegerPac.Pacdb.data.choices) := by
  ch_walk

theorem Forms.LeadingCount.Cls.choices_ok :
    Forms.LeadingCount.Cls.data.AllProgs
      (·.ChoiceSites Forms.LeadingCount.Cls.data.choices) := by
  ch_walk

theorem Forms.LogicalImm.Orr.choices_ok :
    Forms.LogicalImm.Orr.data.AllProgs
      (·.ChoiceSites Forms.LogicalImm.Orr.data.choices) := by
  ch_walk

theorem Forms.LogicalShift.Eon.choices_ok :
    Forms.LogicalShift.Eon.data.AllProgs
      (·.ChoiceSites Forms.LogicalShift.Eon.data.choices) := by
  ch_walk

theorem Forms.LogicalShift.Bic.choices_ok :
    Forms.LogicalShift.Bic.data.AllProgs
      (·.ChoiceSites Forms.LogicalShift.Bic.data.choices) := by
  ch_walk

theorem Forms.LogicalShift.Orr.choices_ok :
    Forms.LogicalShift.Orr.data.AllProgs
      (·.ChoiceSites Forms.LogicalShift.Orr.data.choices) := by
  ch_walk

theorem Forms.MoveWide.Movn.choices_ok :
    Forms.MoveWide.Movn.data.AllProgs
      (·.ChoiceSites Forms.MoveWide.Movn.data.choices) := by
  ch_walk

theorem Forms.Multiply.Smaddl.choices_ok :
    Forms.Multiply.Smaddl.data.AllProgs
      (·.ChoiceSites Forms.Multiply.Smaddl.data.choices) := by
  ch_walk

theorem Forms.Multiply.Msub.choices_ok :
    Forms.Multiply.Msub.data.AllProgs
      (·.ChoiceSites Forms.Multiply.Msub.data.choices) := by
  ch_walk

theorem Forms.Reversal.Rev32.choices_ok :
    Forms.Reversal.Rev32.data.AllProgs
      (·.ChoiceSites Forms.Reversal.Rev32.data.choices) := by
  ch_walk

theorem Forms.Reversal.Rev.choices_ok :
    Forms.Reversal.Rev.data.AllProgs
      (·.ChoiceSites Forms.Reversal.Rev.data.choices) := by
  ch_walk

theorem Forms.Sve.Cntd.choices_ok :
    Forms.Sve.Cntd.data.AllProgs
      (·.ChoiceSites Forms.Sve.Cntd.data.choices) := by
  ch_walk

theorem Forms.System.Wfe.choices_ok :
    Forms.System.Wfe.data.AllProgs
      (·.ChoiceSites Forms.System.Wfe.data.choices) := by
  ch_walk

theorem Forms.System.Psb.choices_ok :
    Forms.System.Psb.data.AllProgs
      (·.ChoiceSites Forms.System.Psb.data.choices) := by
  ch_walk

theorem Forms.System.PaciaHint.choices_ok :
    Forms.System.PaciaHint.data.AllProgs
      (·.ChoiceSites Forms.System.PaciaHint.data.choices) := by
  ch_walk

theorem Forms.System.Dgh.choices_ok :
    Forms.System.Dgh.data.AllProgs
      (·.ChoiceSites Forms.System.Dgh.data.choices) := by
  ch_walk

theorem Forms.System.Smc.choices_ok :
    Forms.System.Smc.data.AllProgs
      (·.ChoiceSites Forms.System.Smc.data.choices) := by
  ch_walk

theorem Forms.System.Autia.choices_ok :
    Forms.System.Autia.data.AllProgs
      (·.ChoiceSites Forms.System.Autia.data.choices) := by
  ch_walk

theorem Forms.System.Wfi.choices_ok :
    Forms.System.Wfi.data.AllProgs
      (·.ChoiceSites Forms.System.Wfi.data.choices) := by
  ch_walk

theorem Forms.System.Nop.choices_ok :
    Forms.System.Nop.data.AllProgs
      (·.ChoiceSites Forms.System.Nop.data.choices) := by
  ch_walk

theorem Forms.System.Dsb.choices_ok :
    Forms.System.Dsb.data.AllProgs
      (·.ChoiceSites Forms.System.Dsb.data.choices) := by
  ch_walk

theorem Forms.System.XpacHint.choices_ok :
    Forms.System.XpacHint.data.AllProgs
      (·.ChoiceSites Forms.System.XpacHint.data.choices) := by
  ch_walk

theorem Forms.VariableShift.Lslv.choices_ok :
    Forms.VariableShift.Lslv.data.AllProgs
      (·.ChoiceSites Forms.VariableShift.Lslv.data.choices) := by
  ch_walk

theorem Forms.VectorLogical.Movi.choices_ok :
    Forms.VectorLogical.Movi.data.AllProgs
      (·.ChoiceSites Forms.VectorLogical.Movi.data.choices) := by
  ch_walk

theorem Forms.VectorLogical.Eor.choices_ok :
    Forms.VectorLogical.Eor.data.AllProgs
      (·.ChoiceSites Forms.VectorLogical.Eor.data.choices) := by
  ch_walk

theorem Forms.VectorLogical.Orn.choices_ok :
    Forms.VectorLogical.Orn.data.AllProgs
      (·.ChoiceSites Forms.VectorLogical.Orn.data.choices) := by
  ch_walk

theorem Forms.VectorLogical.OrrReg.choices_ok :
    Forms.VectorLogical.OrrReg.data.AllProgs
      (·.ChoiceSites Forms.VectorLogical.OrrReg.data.choices) := by
  ch_walk

theorem Forms.VectorLogical.FmovHalfImmediate.choices_ok :
    Forms.VectorLogical.FmovHalfImmediate.data.AllProgs
      (·.ChoiceSites Forms.VectorLogical.FmovHalfImmediate.data.choices) := by
  ch_walk

theorem Forms.VectorPermute.Trn2.choices_ok :
    Forms.VectorPermute.Trn2.data.AllProgs
      (·.ChoiceSites Forms.VectorPermute.Trn2.data.choices) := by
  ch_walk

theorem Forms.VectorPermute.Zip2.choices_ok :
    Forms.VectorPermute.Zip2.data.AllProgs
      (·.ChoiceSites Forms.VectorPermute.Zip2.data.choices) := by
  ch_walk

theorem Forms.VectorTransfer.InsGeneral.choices_ok :
    Forms.VectorTransfer.InsGeneral.data.AllProgs
      (·.ChoiceSites Forms.VectorTransfer.InsGeneral.data.choices) := by
  ch_walk

theorem Forms.VectorTransfer.Smov.choices_ok :
    Forms.VectorTransfer.Smov.data.AllProgs
      (·.ChoiceSites Forms.VectorTransfer.Smov.data.choices) := by
  ch_walk

theorem Forms.VectorTransfer.DupScalar.choices_ok :
    Forms.VectorTransfer.DupScalar.data.AllProgs
      (·.ChoiceSites Forms.VectorTransfer.DupScalar.data.choices) := by
  ch_walk

end
end IsaWitness.Forms.Impl
