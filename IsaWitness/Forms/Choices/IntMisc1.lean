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

/-! Consolidated `choices_ok` for misc chunk 1 (D924). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubCarry.Adc.choices_ok :
    Forms.AddSubCarry.Adc.data.AllProgs
      (·.ChoiceSites Forms.AddSubCarry.Adc.data.choices) := by
  ch_walk

theorem Forms.AddSubExtend.Sub.choices_ok :
    Forms.AddSubExtend.Sub.data.AllProgs
      (·.ChoiceSites Forms.AddSubExtend.Sub.data.choices) := by
  ch_walk

theorem Forms.AddSubExtend.Add.choices_ok :
    Forms.AddSubExtend.Add.data.AllProgs
      (·.ChoiceSites Forms.AddSubExtend.Add.data.choices) := by
  ch_walk

theorem Forms.AddSubImm.Adds.choices_ok :
    Forms.AddSubImm.Adds.data.AllProgs
      (·.ChoiceSites Forms.AddSubImm.Adds.data.choices) := by
  ch_walk

theorem Forms.AddSubShift.Adds.choices_ok :
    Forms.AddSubShift.Adds.data.AllProgs
      (·.ChoiceSites Forms.AddSubShift.Adds.data.choices) := by
  ch_walk

theorem Forms.AddressRelative.Adrp.choices_ok :
    Forms.AddressRelative.Adrp.data.AllProgs
      (·.ChoiceSites Forms.AddressRelative.Adrp.data.choices) := by
  ch_walk

theorem Forms.Bitfield.Sbfm.choices_ok :
    Forms.Bitfield.Sbfm.data.AllProgs
      (·.ChoiceSites Forms.Bitfield.Sbfm.data.choices) := by
  ch_walk

theorem Forms.Branch.ERETA.choices_ok :
    Forms.Branch.ERETA.data.AllProgs
      (·.ChoiceSites Forms.Branch.ERETA.data.choices) := by
  ch_walk

theorem Forms.Branch.BLRA.choices_ok :
    Forms.Branch.BLRA.data.AllProgs
      (·.ChoiceSites Forms.Branch.BLRA.data.choices) := by
  ch_walk

theorem Forms.Branch.ERET.choices_ok :
    Forms.Branch.ERET.data.AllProgs
      (·.ChoiceSites Forms.Branch.ERET.data.choices) := by
  ch_walk

theorem Forms.Branch.BCond.choices_ok :
    Forms.Branch.BCond.data.AllProgs
      (·.ChoiceSites Forms.Branch.BCond.data.choices) := by
  ch_walk

theorem Forms.Branch.GCSB.choices_ok :
    Forms.Branch.GCSB.data.AllProgs
      (·.ChoiceSites Forms.Branch.GCSB.data.choices) := by
  ch_walk

theorem Forms.Branch.BCCond.choices_ok :
    Forms.Branch.BCCond.data.AllProgs
      (·.ChoiceSites Forms.Branch.BCCond.data.choices) := by
  ch_walk

theorem Forms.Conditional.CcmpReg.choices_ok :
    Forms.Conditional.CcmpReg.data.AllProgs
      (·.ChoiceSites Forms.Conditional.CcmpReg.data.choices) := by
  ch_walk

theorem Forms.Conditional.Csneg.choices_ok :
    Forms.Conditional.Csneg.data.AllProgs
      (·.ChoiceSites Forms.Conditional.Csneg.data.choices) := by
  ch_walk

theorem Forms.Conditional.CcmpImm.choices_ok :
    Forms.Conditional.CcmpImm.data.AllProgs
      (·.ChoiceSites Forms.Conditional.CcmpImm.data.choices) := by
  ch_walk

theorem Forms.Crc.Crc32.choices_ok :
    Forms.Crc.Crc32.data.AllProgs
      (·.ChoiceSites Forms.Crc.Crc32.data.choices) := by
  ch_walk

theorem Forms.Crypto.AESMC.choices_ok :
    Forms.Crypto.AESMC.data.AllProgs
      (·.ChoiceSites Forms.Crypto.AESMC.data.choices) := by
  ch_walk

theorem Forms.Crypto.SHA1H.choices_ok :
    Forms.Crypto.SHA1H.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SHA1H.data.choices) := by
  ch_walk

theorem Forms.Crypto.AESD.choices_ok :
    Forms.Crypto.AESD.data.AllProgs
      (·.ChoiceSites Forms.Crypto.AESD.data.choices) := by
  ch_walk

theorem Forms.Crypto.SHA256SU0.choices_ok :
    Forms.Crypto.SHA256SU0.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SHA256SU0.data.choices) := by
  ch_walk

theorem Forms.Crypto.AESE.choices_ok :
    Forms.Crypto.AESE.data.AllProgs
      (·.ChoiceSites Forms.Crypto.AESE.data.choices) := by
  ch_walk

theorem Forms.Crypto.SHA1P.choices_ok :
    Forms.Crypto.SHA1P.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SHA1P.data.choices) := by
  ch_walk

theorem Forms.Crypto.SM3TT1A.choices_ok :
    Forms.Crypto.SM3TT1A.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SM3TT1A.data.choices) := by
  ch_walk

theorem Forms.Crypto.RAX1.choices_ok :
    Forms.Crypto.RAX1.data.AllProgs
      (·.ChoiceSites Forms.Crypto.RAX1.data.choices) := by
  ch_walk

theorem Forms.Crypto.SM3TT2A.choices_ok :
    Forms.Crypto.SM3TT2A.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SM3TT2A.data.choices) := by
  ch_walk

theorem Forms.Crypto.SM3PARTW1.choices_ok :
    Forms.Crypto.SM3PARTW1.data.AllProgs
      (·.ChoiceSites Forms.Crypto.SM3PARTW1.data.choices) := by
  ch_walk

theorem Forms.Cssc.Umin.choices_ok :
    Forms.Cssc.Umin.data.AllProgs
      (·.ChoiceSites Forms.Cssc.Umin.data.choices) := by
  ch_walk

theorem Forms.Cssc.Abs.choices_ok :
    Forms.Cssc.Abs.data.AllProgs
      (·.ChoiceSites Forms.Cssc.Abs.data.choices) := by
  ch_walk

theorem Forms.Cssc.Umax.choices_ok :
    Forms.Cssc.Umax.data.AllProgs
      (·.ChoiceSites Forms.Cssc.Umax.data.choices) := by
  ch_walk

theorem Forms.Extract.Extr.choices_ok :
    Forms.Extract.Extr.data.AllProgs
      (·.ChoiceSites Forms.Extract.Extr.data.choices) := by
  ch_walk

theorem Forms.FlagManipulate.Xaflag.choices_ok :
    Forms.FlagManipulate.Xaflag.data.AllProgs
      (·.ChoiceSites Forms.FlagManipulate.Xaflag.data.choices) := by
  ch_walk

theorem Forms.IntegerPac.Pacga.choices_ok :
    Forms.IntegerPac.Pacga.data.AllProgs
      (·.ChoiceSites Forms.IntegerPac.Pacga.data.choices) := by
  ch_walk

theorem Forms.IntegerPac.Autia.choices_ok :
    Forms.IntegerPac.Autia.data.AllProgs
      (·.ChoiceSites Forms.IntegerPac.Autia.data.choices) := by
  ch_walk

theorem Forms.IntegerPac.Autdb.choices_ok :
    Forms.IntegerPac.Autdb.data.AllProgs
      (·.ChoiceSites Forms.IntegerPac.Autdb.data.choices) := by
  ch_walk

theorem Forms.IntegerPac.Autib.choices_ok :
    Forms.IntegerPac.Autib.data.AllProgs
      (·.ChoiceSites Forms.IntegerPac.Autib.data.choices) := by
  ch_walk

theorem Forms.LogicalImm.Eor.choices_ok :
    Forms.LogicalImm.Eor.data.AllProgs
      (·.ChoiceSites Forms.LogicalImm.Eor.data.choices) := by
  ch_walk

theorem Forms.LogicalImm.Ands.choices_ok :
    Forms.LogicalImm.Ands.data.AllProgs
      (·.ChoiceSites Forms.LogicalImm.Ands.data.choices) := by
  ch_walk

theorem Forms.LogicalShift.Ands.choices_ok :
    Forms.LogicalShift.Ands.data.AllProgs
      (·.ChoiceSites Forms.LogicalShift.Ands.data.choices) := by
  ch_walk

theorem Forms.LogicalShift.And.choices_ok :
    Forms.LogicalShift.And.data.AllProgs
      (·.ChoiceSites Forms.LogicalShift.And.data.choices) := by
  ch_walk

theorem Forms.MoveWide.Movz.choices_ok :
    Forms.MoveWide.Movz.data.AllProgs
      (·.ChoiceSites Forms.MoveWide.Movz.data.choices) := by
  ch_walk

theorem Forms.Multiply.Madd.choices_ok :
    Forms.Multiply.Madd.data.AllProgs
      (·.ChoiceSites Forms.Multiply.Madd.data.choices) := by
  ch_walk

theorem Forms.Multiply.Umulh.choices_ok :
    Forms.Multiply.Umulh.data.AllProgs
      (·.ChoiceSites Forms.Multiply.Umulh.data.choices) := by
  ch_walk

theorem Forms.MultiplySubLong.Umsubl.choices_ok :
    Forms.MultiplySubLong.Umsubl.data.AllProgs
      (·.ChoiceSites Forms.MultiplySubLong.Umsubl.data.choices) := by
  ch_walk

theorem Forms.Reversal.Rev16.choices_ok :
    Forms.Reversal.Rev16.data.AllProgs
      (·.ChoiceSites Forms.Reversal.Rev16.data.choices) := by
  ch_walk

theorem Forms.SubtractPointer.Subps.choices_ok :
    Forms.SubtractPointer.Subps.data.AllProgs
      (·.ChoiceSites Forms.SubtractPointer.Subps.data.choices) := by
  ch_walk

theorem Forms.System.PacibHint.choices_ok :
    Forms.System.PacibHint.data.AllProgs
      (·.ChoiceSites Forms.System.PacibHint.data.choices) := by
  ch_walk

theorem Forms.System.Sev.choices_ok :
    Forms.System.Sev.data.AllProgs
      (·.ChoiceSites Forms.System.Sev.data.choices) := by
  ch_walk

theorem Forms.System.Brk.choices_ok :
    Forms.System.Brk.data.AllProgs
      (·.ChoiceSites Forms.System.Brk.data.choices) := by
  ch_walk

theorem Forms.System.Hvc.choices_ok :
    Forms.System.Hvc.data.AllProgs
      (·.ChoiceSites Forms.System.Hvc.data.choices) := by
  ch_walk

theorem Forms.System.Sevl.choices_ok :
    Forms.System.Sevl.data.AllProgs
      (·.ChoiceSites Forms.System.Sevl.data.choices) := by
  ch_walk

theorem Forms.System.Hlt.choices_ok :
    Forms.System.Hlt.data.AllProgs
      (·.ChoiceSites Forms.System.Hlt.data.choices) := by
  ch_walk

theorem Forms.System.Svc.choices_ok :
    Forms.System.Svc.data.AllProgs
      (·.ChoiceSites Forms.System.Svc.data.choices) := by
  ch_walk

theorem Forms.System.Chkfeat.choices_ok :
    Forms.System.Chkfeat.data.AllProgs
      (·.ChoiceSites Forms.System.Chkfeat.data.choices) := by
  ch_walk

theorem Forms.System.Csdb.choices_ok :
    Forms.System.Csdb.data.AllProgs
      (·.ChoiceSites Forms.System.Csdb.data.choices) := by
  ch_walk

theorem Forms.System.Dmb.choices_ok :
    Forms.System.Dmb.data.AllProgs
      (·.ChoiceSites Forms.System.Dmb.data.choices) := by
  ch_walk

theorem Forms.VariableShift.Asrv.choices_ok :
    Forms.VariableShift.Asrv.data.AllProgs
      (·.ChoiceSites Forms.VariableShift.Asrv.data.choices) := by
  ch_walk

theorem Forms.VariableShift.Rorv.choices_ok :
    Forms.VariableShift.Rorv.data.AllProgs
      (·.ChoiceSites Forms.VariableShift.Rorv.data.choices) := by
  ch_walk

theorem Forms.VectorLogical.Bsl.choices_ok :
    Forms.VectorLogical.Bsl.data.AllProgs
      (·.ChoiceSites Forms.VectorLogical.Bsl.data.choices) := by
  ch_walk

theorem Forms.VectorLogical.Mvni.choices_ok :
    Forms.VectorLogical.Mvni.data.AllProgs
      (·.ChoiceSites Forms.VectorLogical.Mvni.data.choices) := by
  ch_walk

theorem Forms.VectorLogical.Bif.choices_ok :
    Forms.VectorLogical.Bif.data.AllProgs
      (·.ChoiceSites Forms.VectorLogical.Bif.data.choices) := by
  ch_walk

theorem Forms.VectorLogical.And.choices_ok :
    Forms.VectorLogical.And.data.AllProgs
      (·.ChoiceSites Forms.VectorLogical.And.data.choices) := by
  ch_walk

theorem Forms.VectorLogical.OrrImm.choices_ok :
    Forms.VectorLogical.OrrImm.data.AllProgs
      (·.ChoiceSites Forms.VectorLogical.OrrImm.data.choices) := by
  ch_walk

theorem Forms.VectorPermute.Trn1.choices_ok :
    Forms.VectorPermute.Trn1.data.AllProgs
      (·.ChoiceSites Forms.VectorPermute.Trn1.data.choices) := by
  ch_walk

theorem Forms.VectorPermute.Ext.choices_ok :
    Forms.VectorPermute.Ext.data.AllProgs
      (·.ChoiceSites Forms.VectorPermute.Ext.data.choices) := by
  ch_walk

theorem Forms.VectorTransfer.Umov.choices_ok :
    Forms.VectorTransfer.Umov.data.AllProgs
      (·.ChoiceSites Forms.VectorTransfer.Umov.data.choices) := by
  ch_walk

theorem Forms.VectorTransfer.InsVector.choices_ok :
    Forms.VectorTransfer.InsVector.data.AllProgs
      (·.ChoiceSites Forms.VectorTransfer.InsVector.data.choices) := by
  ch_walk

theorem Forms.VectorTransfer.Tbx.choices_ok :
    Forms.VectorTransfer.Tbx.data.AllProgs
      (·.ChoiceSites Forms.VectorTransfer.Tbx.data.choices) := by
  ch_walk

end
end IsaWitness.Forms.Impl
