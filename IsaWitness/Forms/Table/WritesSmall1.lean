module
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.Kit.Writes.Table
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

/-! Coalesced write-footprint facts (`writes_ok`, D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.LogicalShift.Orn.writes_ok :
    Forms.LogicalShift.Orn.data.AllProgs (·.Writes Forms.LogicalShift.Orn.data.writes) := by
  wk_walk

theorem Forms.LogicalShift.Eon.writes_ok :
    Forms.LogicalShift.Eon.data.AllProgs (·.Writes Forms.LogicalShift.Eon.data.writes) := by
  wk_walk

theorem Forms.LogicalShift.Ands.writes_ok :
    Forms.LogicalShift.Ands.data.AllProgs (·.Writes Forms.LogicalShift.Ands.data.writes) := by
  wk_walk

theorem Forms.LogicalShift.Bics.writes_ok :
    Forms.LogicalShift.Bics.data.AllProgs (·.Writes Forms.LogicalShift.Bics.data.writes) := by
  wk_walk

theorem Forms.LogicalShift.Bic.writes_ok :
    Forms.LogicalShift.Bic.data.AllProgs (·.Writes Forms.LogicalShift.Bic.data.writes) := by
  wk_walk

theorem Forms.LogicalShift.And.writes_ok :
    Forms.LogicalShift.And.data.AllProgs (·.Writes Forms.LogicalShift.And.data.writes) := by
  wk_walk

theorem Forms.LogicalShift.Eor.writes_ok :
    Forms.LogicalShift.Eor.data.AllProgs (·.Writes Forms.LogicalShift.Eor.data.writes) := by
  wk_walk

theorem Forms.LogicalShift.Orr.writes_ok :
    Forms.LogicalShift.Orr.data.AllProgs (·.Writes Forms.LogicalShift.Orr.data.writes) := by
  wk_walk


theorem Forms.MoveWide.Movz.writes_ok :
    Forms.MoveWide.Movz.data.AllProgs (·.Writes Forms.MoveWide.Movz.data.writes) := by
  wk_walk

theorem Forms.MoveWide.Movk.writes_ok :
    Forms.MoveWide.Movk.data.AllProgs (·.Writes Forms.MoveWide.Movk.data.writes) := by
  wk_walk

theorem Forms.MoveWide.Movn.writes_ok :
    Forms.MoveWide.Movn.data.AllProgs (·.Writes Forms.MoveWide.Movn.data.writes) := by
  wk_walk


theorem Forms.Multiply.Madd.writes_ok :
    Forms.Multiply.Madd.data.AllProgs (·.Writes Forms.Multiply.Madd.data.writes) := by
  wk_walk

theorem Forms.Multiply.Umaddl.writes_ok :
    Forms.Multiply.Umaddl.data.AllProgs (·.Writes Forms.Multiply.Umaddl.data.writes) := by
  wk_walk

theorem Forms.Multiply.Smaddl.writes_ok :
    Forms.Multiply.Smaddl.data.AllProgs (·.Writes Forms.Multiply.Smaddl.data.writes) := by
  wk_walk

theorem Forms.Multiply.Umulh.writes_ok :
    Forms.Multiply.Umulh.data.AllProgs (·.Writes Forms.Multiply.Umulh.data.writes) := by
  wk_walk

theorem Forms.Multiply.Smulh.writes_ok :
    Forms.Multiply.Smulh.data.AllProgs (·.Writes Forms.Multiply.Smulh.data.writes) := by
  wk_walk

theorem Forms.Multiply.Msub.writes_ok :
    Forms.Multiply.Msub.data.AllProgs (·.Writes Forms.Multiply.Msub.data.writes) := by
  wk_walk


theorem Forms.MultiplySubLong.Umsubl.writes_ok :
    Forms.MultiplySubLong.Umsubl.data.AllProgs
      (·.Writes Forms.MultiplySubLong.Umsubl.data.writes) := by
  wk_walk

theorem Forms.MultiplySubLong.Smsubl.writes_ok :
    Forms.MultiplySubLong.Smsubl.data.AllProgs
      (·.Writes Forms.MultiplySubLong.Smsubl.data.writes) := by
  wk_walk


theorem Forms.Reversal.Rev32.writes_ok :
    Forms.Reversal.Rev32.data.AllProgs (·.Writes Forms.Reversal.Rev32.data.writes) := by
  wk_walk

theorem Forms.Reversal.Rev16.writes_ok :
    Forms.Reversal.Rev16.data.AllProgs (·.Writes Forms.Reversal.Rev16.data.writes) := by
  wk_walk

theorem Forms.Reversal.Rbit.writes_ok :
    Forms.Reversal.Rbit.data.AllProgs (·.Writes Forms.Reversal.Rbit.data.writes) := by
  wk_walk

theorem Forms.Reversal.Rev.writes_ok :
    Forms.Reversal.Rev.data.AllProgs (·.Writes Forms.Reversal.Rev.data.writes) := by
  wk_walk


theorem Forms.SimdFpImmediate.Ldur.writes_ok :
    Forms.SimdFpImmediate.Ldur.data.AllProgs (·.Writes Forms.SimdFpImmediate.Ldur.data.writes) := by
  wk_walk

theorem Forms.SimdFpImmediate.StrPre.writes_ok :
    Forms.SimdFpImmediate.StrPre.data.AllProgs
      (·.Writes Forms.SimdFpImmediate.StrPre.data.writes) := by
  wk_walk

theorem Forms.SimdFpImmediate.LdrPre.writes_ok :
    Forms.SimdFpImmediate.LdrPre.data.AllProgs
      (·.Writes Forms.SimdFpImmediate.LdrPre.data.writes) := by
  wk_walk

theorem Forms.SimdFpImmediate.LdrPost.writes_ok :
    Forms.SimdFpImmediate.LdrPost.data.AllProgs
      (·.Writes Forms.SimdFpImmediate.LdrPost.data.writes) := by
  wk_walk

theorem Forms.SimdFpImmediate.StrPost.writes_ok :
    Forms.SimdFpImmediate.StrPost.data.AllProgs
      (·.Writes Forms.SimdFpImmediate.StrPost.data.writes) := by
  wk_walk

theorem Forms.SimdFpImmediate.Stur.writes_ok :
    Forms.SimdFpImmediate.Stur.data.AllProgs (·.Writes Forms.SimdFpImmediate.Stur.data.writes) := by
  wk_walk


theorem Forms.SimdFpLiteral.writes_ok :
    Forms.SimdFpLiteral.data.AllProgs (·.Writes Forms.SimdFpLiteral.data.writes) := by
  wk_walk


theorem Forms.SimdFpOrdered.Stlur.writes_ok :
    Forms.SimdFpOrdered.Stlur.data.AllProgs (·.Writes Forms.SimdFpOrdered.Stlur.data.writes) := by
  wk_walk

theorem Forms.SimdFpOrdered.Ldapur.writes_ok :
    Forms.SimdFpOrdered.Ldapur.data.AllProgs (·.Writes Forms.SimdFpOrdered.Ldapur.data.writes) := by
  wk_walk


theorem Forms.SimdFpPair.StpPost.writes_ok :
    Forms.SimdFpPair.StpPost.data.AllProgs (·.Writes Forms.SimdFpPair.StpPost.data.writes) := by
  wk_walk

theorem Forms.SimdFpPair.LdpPost.writes_ok :
    Forms.SimdFpPair.LdpPost.data.AllProgs (·.Writes Forms.SimdFpPair.LdpPost.data.writes) := by
  wk_walk

theorem Forms.SimdFpPair.LdpOffset.writes_ok :
    Forms.SimdFpPair.LdpOffset.data.AllProgs (·.Writes Forms.SimdFpPair.LdpOffset.data.writes) := by
  wk_walk

theorem Forms.SimdFpPair.StpPre.writes_ok :
    Forms.SimdFpPair.StpPre.data.AllProgs (·.Writes Forms.SimdFpPair.StpPre.data.writes) := by
  wk_walk

theorem Forms.SimdFpPair.LdpPre.writes_ok :
    Forms.SimdFpPair.LdpPre.data.AllProgs (·.Writes Forms.SimdFpPair.LdpPre.data.writes) := by
  wk_walk

theorem Forms.SimdFpPair.Stnp.writes_ok :
    Forms.SimdFpPair.Stnp.data.AllProgs (·.Writes Forms.SimdFpPair.Stnp.data.writes) := by
  wk_walk

theorem Forms.SimdFpPair.StpOffset.writes_ok :
    Forms.SimdFpPair.StpOffset.data.AllProgs (·.Writes Forms.SimdFpPair.StpOffset.data.writes) := by
  wk_walk

theorem Forms.SimdFpPair.Ldnp.writes_ok :
    Forms.SimdFpPair.Ldnp.data.AllProgs (·.Writes Forms.SimdFpPair.Ldnp.data.writes) := by
  wk_walk


theorem Forms.SimdFpRegister.Ldr.writes_ok :
    Forms.SimdFpRegister.Ldr.data.AllProgs (·.Writes Forms.SimdFpRegister.Ldr.data.writes) := by
  wk_walk

theorem Forms.SimdFpRegister.Str.writes_ok :
    Forms.SimdFpRegister.Str.data.AllProgs (·.Writes Forms.SimdFpRegister.Str.data.writes) := by
  wk_walk


theorem Forms.SimdFpUnsigned.Ldr.writes_ok :
    Forms.SimdFpUnsigned.Ldr.data.AllProgs (·.Writes Forms.SimdFpUnsigned.Ldr.data.writes) := by
  wk_walk

theorem Forms.SimdFpUnsigned.Str.writes_ok :
    Forms.SimdFpUnsigned.Str.data.AllProgs (·.Writes Forms.SimdFpUnsigned.Str.data.writes) := by
  wk_walk


theorem Forms.SubtractPointer.Subps.writes_ok :
    Forms.SubtractPointer.Subps.data.AllProgs
      (·.Writes Forms.SubtractPointer.Subps.data.writes) := by
  wk_walk

theorem Forms.SubtractPointer.Subp.writes_ok :
    Forms.SubtractPointer.Subp.data.AllProgs (·.Writes Forms.SubtractPointer.Subp.data.writes) := by
  wk_walk


theorem Forms.Sve.Cntd.writes_ok :
    Forms.Sve.Cntd.data.AllProgs (·.Writes Forms.Sve.Cntd.data.writes) := by
  wk_walk


theorem Forms.VariableShift.Asrv.writes_ok :
    Forms.VariableShift.Asrv.data.AllProgs (·.Writes Forms.VariableShift.Asrv.data.writes) := by
  wk_walk

theorem Forms.VariableShift.Lsrv.writes_ok :
    Forms.VariableShift.Lsrv.data.AllProgs (·.Writes Forms.VariableShift.Lsrv.data.writes) := by
  wk_walk

theorem Forms.VariableShift.Lslv.writes_ok :
    Forms.VariableShift.Lslv.data.AllProgs (·.Writes Forms.VariableShift.Lslv.data.writes) := by
  wk_walk

theorem Forms.VariableShift.Rorv.writes_ok :
    Forms.VariableShift.Rorv.data.AllProgs (·.Writes Forms.VariableShift.Rorv.data.writes) := by
  wk_walk


theorem Forms.VectorPermute.Zip1.writes_ok :
    Forms.VectorPermute.Zip1.data.AllProgs (·.Writes Forms.VectorPermute.Zip1.data.writes) := by
  wk_walk

theorem Forms.VectorPermute.Trn2.writes_ok :
    Forms.VectorPermute.Trn2.data.AllProgs (·.Writes Forms.VectorPermute.Trn2.data.writes) := by
  wk_walk

theorem Forms.VectorPermute.Trn1.writes_ok :
    Forms.VectorPermute.Trn1.data.AllProgs (·.Writes Forms.VectorPermute.Trn1.data.writes) := by
  wk_walk

theorem Forms.VectorPermute.Uzp1.writes_ok :
    Forms.VectorPermute.Uzp1.data.AllProgs (·.Writes Forms.VectorPermute.Uzp1.data.writes) := by
  wk_walk

theorem Forms.VectorPermute.Zip2.writes_ok :
    Forms.VectorPermute.Zip2.data.AllProgs (·.Writes Forms.VectorPermute.Zip2.data.writes) := by
  wk_walk

theorem Forms.VectorPermute.Ext.writes_ok :
    Forms.VectorPermute.Ext.data.AllProgs (·.Writes Forms.VectorPermute.Ext.data.writes) := by
  wk_walk

theorem Forms.VectorPermute.Uzp2.writes_ok :
    Forms.VectorPermute.Uzp2.data.AllProgs (·.Writes Forms.VectorPermute.Uzp2.data.writes) := by
  wk_walk


theorem Forms.VectorTransfer.InsGeneral.writes_ok :
    Forms.VectorTransfer.InsGeneral.data.AllProgs
      (·.Writes Forms.VectorTransfer.InsGeneral.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.Umov.writes_ok :
    Forms.VectorTransfer.Umov.data.AllProgs (·.Writes Forms.VectorTransfer.Umov.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.Tbl.writes_ok :
    Forms.VectorTransfer.Tbl.data.AllProgs (·.Writes Forms.VectorTransfer.Tbl.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.Smov.writes_ok :
    Forms.VectorTransfer.Smov.data.AllProgs (·.Writes Forms.VectorTransfer.Smov.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.InsVector.writes_ok :
    Forms.VectorTransfer.InsVector.data.AllProgs
      (·.Writes Forms.VectorTransfer.InsVector.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.DupGeneral.writes_ok :
    Forms.VectorTransfer.DupGeneral.data.AllProgs
      (·.Writes Forms.VectorTransfer.DupGeneral.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.DupScalar.writes_ok :
    Forms.VectorTransfer.DupScalar.data.AllProgs
      (·.Writes Forms.VectorTransfer.DupScalar.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.Tbx.writes_ok :
    Forms.VectorTransfer.Tbx.data.AllProgs (·.Writes Forms.VectorTransfer.Tbx.data.writes) := by
  wk_walk

theorem Forms.VectorTransfer.DupVector.writes_ok :
    Forms.VectorTransfer.DupVector.data.AllProgs
      (·.Writes Forms.VectorTransfer.DupVector.data.writes) := by
  wk_walk


end
end IsaWitness.Forms.Impl
