module
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.Kit.ViewQuiet.Table
public import IsaWitness.Forms.MoveWide.Table0
public import IsaWitness.Forms.Multiply.Table0
public import IsaWitness.Forms.MultiplySubLong.Table0
public import IsaWitness.Forms.Reversal.Table0
public import IsaWitness.Forms.SimdFpImmediate.Table0
public import IsaWitness.Forms.SimdFpLiteral.Table0
public import IsaWitness.Forms.SimdFpOrdered.Table0
public import IsaWitness.Forms.SimdFpPair.Table0
public import IsaWitness.Forms.SimdFpRegister.Table0
public import IsaWitness.Forms.SimdFpUnsigned.Table0
public import IsaWitness.Forms.SubtractPointer.Table0
public import IsaWitness.Forms.Sve.Table0
public import IsaWitness.Forms.VariableShift.Table0
public import IsaWitness.Forms.VectorPermute.Table0
public import IsaWitness.Forms.VectorTransfer.Table0

/-! Coalesced ViewQuiet facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section
theorem Forms.LogicalShift.Orn.viewQuiet_ok :
    Forms.LogicalShift.Orn.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalShift.Eon.viewQuiet_ok :
    Forms.LogicalShift.Eon.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalShift.Ands.viewQuiet_ok :
    Forms.LogicalShift.Ands.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalShift.Bics.viewQuiet_ok :
    Forms.LogicalShift.Bics.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalShift.Bic.viewQuiet_ok :
    Forms.LogicalShift.Bic.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalShift.And.viewQuiet_ok :
    Forms.LogicalShift.And.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalShift.Eor.viewQuiet_ok :
    Forms.LogicalShift.Eor.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.LogicalShift.Orr.viewQuiet_ok :
    Forms.LogicalShift.Orr.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.MoveWide.Movz.viewQuiet_ok :
    Forms.MoveWide.Movz.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.MoveWide.Movk.viewQuiet_ok :
    Forms.MoveWide.Movk.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.MoveWide.Movn.viewQuiet_ok :
    Forms.MoveWide.Movn.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Multiply.Madd.viewQuiet_ok :
    Forms.Multiply.Madd.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Multiply.Umaddl.viewQuiet_ok :
    Forms.Multiply.Umaddl.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Multiply.Smaddl.viewQuiet_ok :
    Forms.Multiply.Smaddl.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Multiply.Umulh.viewQuiet_ok :
    Forms.Multiply.Umulh.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Multiply.Smulh.viewQuiet_ok :
    Forms.Multiply.Smulh.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Multiply.Msub.viewQuiet_ok :
    Forms.Multiply.Msub.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.MultiplySubLong.Umsubl.viewQuiet_ok :
    Forms.MultiplySubLong.Umsubl.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.MultiplySubLong.Smsubl.viewQuiet_ok :
    Forms.MultiplySubLong.Smsubl.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Reversal.Rev32.viewQuiet_ok :
    Forms.Reversal.Rev32.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Reversal.Rev16.viewQuiet_ok :
    Forms.Reversal.Rev16.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Reversal.Rbit.viewQuiet_ok :
    Forms.Reversal.Rbit.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Reversal.Rev.viewQuiet_ok :
    Forms.Reversal.Rev.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpImmediate.Ldur.viewQuiet_ok :
    Forms.SimdFpImmediate.Ldur.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpImmediate.StrPre.viewQuiet_ok :
    Forms.SimdFpImmediate.StrPre.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpImmediate.LdrPre.viewQuiet_ok :
    Forms.SimdFpImmediate.LdrPre.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpImmediate.LdrPost.viewQuiet_ok :
    Forms.SimdFpImmediate.LdrPost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpImmediate.StrPost.viewQuiet_ok :
    Forms.SimdFpImmediate.StrPost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpImmediate.Stur.viewQuiet_ok :
    Forms.SimdFpImmediate.Stur.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpLiteral.viewQuiet_ok :
    Forms.SimdFpLiteral.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpOrdered.Stlur.viewQuiet_ok :
    Forms.SimdFpOrdered.Stlur.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpOrdered.Ldapur.viewQuiet_ok :
    Forms.SimdFpOrdered.Ldapur.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpPair.StpPost.viewQuiet_ok :
    Forms.SimdFpPair.StpPost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpPair.LdpPost.viewQuiet_ok :
    Forms.SimdFpPair.LdpPost.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpPair.LdpOffset.viewQuiet_ok :
    Forms.SimdFpPair.LdpOffset.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpPair.StpPre.viewQuiet_ok :
    Forms.SimdFpPair.StpPre.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpPair.LdpPre.viewQuiet_ok :
    Forms.SimdFpPair.LdpPre.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpPair.Stnp.viewQuiet_ok :
    Forms.SimdFpPair.Stnp.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpPair.StpOffset.viewQuiet_ok :
    Forms.SimdFpPair.StpOffset.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpPair.Ldnp.viewQuiet_ok :
    Forms.SimdFpPair.Ldnp.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpRegister.Ldr.viewQuiet_ok :
    Forms.SimdFpRegister.Ldr.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpRegister.Str.viewQuiet_ok :
    Forms.SimdFpRegister.Str.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpUnsigned.Ldr.viewQuiet_ok :
    Forms.SimdFpUnsigned.Ldr.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SimdFpUnsigned.Str.viewQuiet_ok :
    Forms.SimdFpUnsigned.Str.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SubtractPointer.Subps.viewQuiet_ok :
    Forms.SubtractPointer.Subps.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.SubtractPointer.Subp.viewQuiet_ok :
    Forms.SubtractPointer.Subp.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.Sve.Cntd.viewQuiet_ok :
    Forms.Sve.Cntd.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VariableShift.Asrv.viewQuiet_ok :
    Forms.VariableShift.Asrv.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VariableShift.Lsrv.viewQuiet_ok :
    Forms.VariableShift.Lsrv.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VariableShift.Lslv.viewQuiet_ok :
    Forms.VariableShift.Lslv.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VariableShift.Rorv.viewQuiet_ok :
    Forms.VariableShift.Rorv.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorPermute.Zip1.viewQuiet_ok :
    Forms.VectorPermute.Zip1.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorPermute.Trn2.viewQuiet_ok :
    Forms.VectorPermute.Trn2.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorPermute.Trn1.viewQuiet_ok :
    Forms.VectorPermute.Trn1.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorPermute.Uzp1.viewQuiet_ok :
    Forms.VectorPermute.Uzp1.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorPermute.Zip2.viewQuiet_ok :
    Forms.VectorPermute.Zip2.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorPermute.Ext.viewQuiet_ok :
    Forms.VectorPermute.Ext.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorPermute.Uzp2.viewQuiet_ok :
    Forms.VectorPermute.Uzp2.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.InsGeneral.viewQuiet_ok :
    Forms.VectorTransfer.InsGeneral.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.Umov.viewQuiet_ok :
    Forms.VectorTransfer.Umov.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.Tbl.viewQuiet_ok :
    Forms.VectorTransfer.Tbl.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.Smov.viewQuiet_ok :
    Forms.VectorTransfer.Smov.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.InsVector.viewQuiet_ok :
    Forms.VectorTransfer.InsVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.DupGeneral.viewQuiet_ok :
    Forms.VectorTransfer.DupGeneral.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.DupScalar.viewQuiet_ok :
    Forms.VectorTransfer.DupScalar.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.Tbx.viewQuiet_ok :
    Forms.VectorTransfer.Tbx.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

theorem Forms.VectorTransfer.DupVector.viewQuiet_ok :
    Forms.VectorTransfer.DupVector.data.AllProgs
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm) := by
  vq_walk

end
end IsaWitness.Forms.Impl
