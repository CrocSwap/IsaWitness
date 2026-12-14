module
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.Kit.Raises.Table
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

/-! Coalesced Raises facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.LogicalShift.Orn.raiseKinds_ok :
    Forms.LogicalShift.Orn.data.AllProgs
      (·.Raises Forms.LogicalShift.Orn.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalShift.Eon.raiseKinds_ok :
    Forms.LogicalShift.Eon.data.AllProgs
      (·.Raises Forms.LogicalShift.Eon.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalShift.Ands.raiseKinds_ok :
    Forms.LogicalShift.Ands.data.AllProgs
      (·.Raises Forms.LogicalShift.Ands.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalShift.Bics.raiseKinds_ok :
    Forms.LogicalShift.Bics.data.AllProgs
      (·.Raises Forms.LogicalShift.Bics.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalShift.Bic.raiseKinds_ok :
    Forms.LogicalShift.Bic.data.AllProgs
      (·.Raises Forms.LogicalShift.Bic.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalShift.And.raiseKinds_ok :
    Forms.LogicalShift.And.data.AllProgs
      (·.Raises Forms.LogicalShift.And.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalShift.Eor.raiseKinds_ok :
    Forms.LogicalShift.Eor.data.AllProgs
      (·.Raises Forms.LogicalShift.Eor.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalShift.Orr.raiseKinds_ok :
    Forms.LogicalShift.Orr.data.AllProgs
      (·.Raises Forms.LogicalShift.Orr.data.raiseKinds) := by
  rk_walk

theorem Forms.MoveWide.Movz.raiseKinds_ok :
    Forms.MoveWide.Movz.data.AllProgs
      (·.Raises Forms.MoveWide.Movz.data.raiseKinds) := by
  rk_walk

theorem Forms.MoveWide.Movk.raiseKinds_ok :
    Forms.MoveWide.Movk.data.AllProgs
      (·.Raises Forms.MoveWide.Movk.data.raiseKinds) := by
  rk_walk

theorem Forms.MoveWide.Movn.raiseKinds_ok :
    Forms.MoveWide.Movn.data.AllProgs
      (·.Raises Forms.MoveWide.Movn.data.raiseKinds) := by
  rk_walk

theorem Forms.Multiply.Madd.raiseKinds_ok :
    Forms.Multiply.Madd.data.AllProgs
      (·.Raises Forms.Multiply.Madd.data.raiseKinds) := by
  rk_walk

theorem Forms.Multiply.Madd.raises_ok :
    Forms.Multiply.Madd.data.raises = false →
      Forms.Multiply.Madd.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Multiply.Umaddl.raiseKinds_ok :
    Forms.Multiply.Umaddl.data.AllProgs
      (·.Raises Forms.Multiply.Umaddl.data.raiseKinds) := by
  rk_walk

theorem Forms.Multiply.Umaddl.raises_ok :
    Forms.Multiply.Umaddl.data.raises = false →
      Forms.Multiply.Umaddl.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Multiply.Smaddl.raiseKinds_ok :
    Forms.Multiply.Smaddl.data.AllProgs
      (·.Raises Forms.Multiply.Smaddl.data.raiseKinds) := by
  rk_walk

theorem Forms.Multiply.Smaddl.raises_ok :
    Forms.Multiply.Smaddl.data.raises = false →
      Forms.Multiply.Smaddl.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Multiply.Umulh.raiseKinds_ok :
    Forms.Multiply.Umulh.data.AllProgs
      (·.Raises Forms.Multiply.Umulh.data.raiseKinds) := by
  rk_walk

theorem Forms.Multiply.Umulh.raises_ok :
    Forms.Multiply.Umulh.data.raises = false →
      Forms.Multiply.Umulh.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Multiply.Smulh.raiseKinds_ok :
    Forms.Multiply.Smulh.data.AllProgs
      (·.Raises Forms.Multiply.Smulh.data.raiseKinds) := by
  rk_walk

theorem Forms.Multiply.Smulh.raises_ok :
    Forms.Multiply.Smulh.data.raises = false →
      Forms.Multiply.Smulh.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Multiply.Msub.raiseKinds_ok :
    Forms.Multiply.Msub.data.AllProgs
      (·.Raises Forms.Multiply.Msub.data.raiseKinds) := by
  rk_walk

theorem Forms.Multiply.Msub.raises_ok :
    Forms.Multiply.Msub.data.raises = false →
      Forms.Multiply.Msub.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.MultiplySubLong.Umsubl.raiseKinds_ok :
    Forms.MultiplySubLong.Umsubl.data.AllProgs
      (·.Raises Forms.MultiplySubLong.Umsubl.data.raiseKinds) := by
  rk_walk

theorem Forms.MultiplySubLong.Umsubl.raises_ok :
    Forms.MultiplySubLong.Umsubl.data.raises = false →
      Forms.MultiplySubLong.Umsubl.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.MultiplySubLong.Smsubl.raiseKinds_ok :
    Forms.MultiplySubLong.Smsubl.data.AllProgs
      (·.Raises Forms.MultiplySubLong.Smsubl.data.raiseKinds) := by
  rk_walk

theorem Forms.MultiplySubLong.Smsubl.raises_ok :
    Forms.MultiplySubLong.Smsubl.data.raises = false →
      Forms.MultiplySubLong.Smsubl.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Reversal.Rev32.raiseKinds_ok :
    Forms.Reversal.Rev32.data.AllProgs
      (·.Raises Forms.Reversal.Rev32.data.raiseKinds) := by
  rk_walk

theorem Forms.Reversal.Rev32.raises_ok :
    Forms.Reversal.Rev32.data.raises = false →
      Forms.Reversal.Rev32.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Reversal.Rev16.raiseKinds_ok :
    Forms.Reversal.Rev16.data.AllProgs
      (·.Raises Forms.Reversal.Rev16.data.raiseKinds) := by
  rk_walk

theorem Forms.Reversal.Rbit.raiseKinds_ok :
    Forms.Reversal.Rbit.data.AllProgs
      (·.Raises Forms.Reversal.Rbit.data.raiseKinds) := by
  rk_walk

theorem Forms.Reversal.Rbit.raises_ok :
    Forms.Reversal.Rbit.data.raises = false →
      Forms.Reversal.Rbit.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Reversal.Rev.raiseKinds_ok :
    Forms.Reversal.Rev.data.AllProgs
      (·.Raises Forms.Reversal.Rev.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpImmediate.Ldur.raiseKinds_ok :
    Forms.SimdFpImmediate.Ldur.data.AllProgs
      (·.Raises Forms.SimdFpImmediate.Ldur.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpImmediate.StrPre.raiseKinds_ok :
    Forms.SimdFpImmediate.StrPre.data.AllProgs
      (·.Raises Forms.SimdFpImmediate.StrPre.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpImmediate.LdrPre.raiseKinds_ok :
    Forms.SimdFpImmediate.LdrPre.data.AllProgs
      (·.Raises Forms.SimdFpImmediate.LdrPre.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpImmediate.LdrPost.raiseKinds_ok :
    Forms.SimdFpImmediate.LdrPost.data.AllProgs
      (·.Raises Forms.SimdFpImmediate.LdrPost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpImmediate.StrPost.raiseKinds_ok :
    Forms.SimdFpImmediate.StrPost.data.AllProgs
      (·.Raises Forms.SimdFpImmediate.StrPost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpImmediate.Stur.raiseKinds_ok :
    Forms.SimdFpImmediate.Stur.data.AllProgs
      (·.Raises Forms.SimdFpImmediate.Stur.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpLiteral.raiseKinds_ok :
    Forms.SimdFpLiteral.data.AllProgs
      (·.Raises Forms.SimdFpLiteral.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpOrdered.Stlur.raiseKinds_ok :
    Forms.SimdFpOrdered.Stlur.data.AllProgs
      (·.Raises Forms.SimdFpOrdered.Stlur.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpOrdered.Ldapur.raiseKinds_ok :
    Forms.SimdFpOrdered.Ldapur.data.AllProgs
      (·.Raises Forms.SimdFpOrdered.Ldapur.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpPair.StpPost.raiseKinds_ok :
    Forms.SimdFpPair.StpPost.data.AllProgs
      (·.Raises Forms.SimdFpPair.StpPost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpPair.LdpPost.raiseKinds_ok :
    Forms.SimdFpPair.LdpPost.data.AllProgs
      (·.Raises Forms.SimdFpPair.LdpPost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpPair.LdpOffset.raiseKinds_ok :
    Forms.SimdFpPair.LdpOffset.data.AllProgs
      (·.Raises Forms.SimdFpPair.LdpOffset.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpPair.StpPre.raiseKinds_ok :
    Forms.SimdFpPair.StpPre.data.AllProgs
      (·.Raises Forms.SimdFpPair.StpPre.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpPair.LdpPre.raiseKinds_ok :
    Forms.SimdFpPair.LdpPre.data.AllProgs
      (·.Raises Forms.SimdFpPair.LdpPre.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpPair.Stnp.raiseKinds_ok :
    Forms.SimdFpPair.Stnp.data.AllProgs
      (·.Raises Forms.SimdFpPair.Stnp.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpPair.StpOffset.raiseKinds_ok :
    Forms.SimdFpPair.StpOffset.data.AllProgs
      (·.Raises Forms.SimdFpPair.StpOffset.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpPair.Ldnp.raiseKinds_ok :
    Forms.SimdFpPair.Ldnp.data.AllProgs
      (·.Raises Forms.SimdFpPair.Ldnp.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpRegister.Ldr.raiseKinds_ok :
    Forms.SimdFpRegister.Ldr.data.AllProgs
      (·.Raises Forms.SimdFpRegister.Ldr.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpRegister.Str.raiseKinds_ok :
    Forms.SimdFpRegister.Str.data.AllProgs
      (·.Raises Forms.SimdFpRegister.Str.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpUnsigned.Ldr.raiseKinds_ok :
    Forms.SimdFpUnsigned.Ldr.data.AllProgs
      (·.Raises Forms.SimdFpUnsigned.Ldr.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpUnsigned.Str.raiseKinds_ok :
    Forms.SimdFpUnsigned.Str.data.AllProgs
      (·.Raises Forms.SimdFpUnsigned.Str.data.raiseKinds) := by
  rk_walk

theorem Forms.SubtractPointer.Subps.raiseKinds_ok :
    Forms.SubtractPointer.Subps.data.AllProgs
      (·.Raises Forms.SubtractPointer.Subps.data.raiseKinds) := by
  rk_walk

theorem Forms.SubtractPointer.Subp.raiseKinds_ok :
    Forms.SubtractPointer.Subp.data.AllProgs
      (·.Raises Forms.SubtractPointer.Subp.data.raiseKinds) := by
  rk_walk

theorem Forms.Sve.Cntd.raiseKinds_ok :
    Forms.Sve.Cntd.data.AllProgs
      (·.Raises Forms.Sve.Cntd.data.raiseKinds) := by
  rk_walk

theorem Forms.VariableShift.Asrv.raiseKinds_ok :
    Forms.VariableShift.Asrv.data.AllProgs
      (·.Raises Forms.VariableShift.Asrv.data.raiseKinds) := by
  rk_walk

theorem Forms.VariableShift.Asrv.raises_ok :
    Forms.VariableShift.Asrv.data.raises = false →
      Forms.VariableShift.Asrv.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.VariableShift.Lsrv.raiseKinds_ok :
    Forms.VariableShift.Lsrv.data.AllProgs
      (·.Raises Forms.VariableShift.Lsrv.data.raiseKinds) := by
  rk_walk

theorem Forms.VariableShift.Lsrv.raises_ok :
    Forms.VariableShift.Lsrv.data.raises = false →
      Forms.VariableShift.Lsrv.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.VariableShift.Lslv.raiseKinds_ok :
    Forms.VariableShift.Lslv.data.AllProgs
      (·.Raises Forms.VariableShift.Lslv.data.raiseKinds) := by
  rk_walk

theorem Forms.VariableShift.Lslv.raises_ok :
    Forms.VariableShift.Lslv.data.raises = false →
      Forms.VariableShift.Lslv.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.VariableShift.Rorv.raiseKinds_ok :
    Forms.VariableShift.Rorv.data.AllProgs
      (·.Raises Forms.VariableShift.Rorv.data.raiseKinds) := by
  rk_walk

theorem Forms.VariableShift.Rorv.raises_ok :
    Forms.VariableShift.Rorv.data.raises = false →
      Forms.VariableShift.Rorv.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.VectorPermute.Zip1.raiseKinds_ok :
    Forms.VectorPermute.Zip1.data.AllProgs
      (·.Raises Forms.VectorPermute.Zip1.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorPermute.Trn2.raiseKinds_ok :
    Forms.VectorPermute.Trn2.data.AllProgs
      (·.Raises Forms.VectorPermute.Trn2.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorPermute.Trn1.raiseKinds_ok :
    Forms.VectorPermute.Trn1.data.AllProgs
      (·.Raises Forms.VectorPermute.Trn1.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorPermute.Uzp1.raiseKinds_ok :
    Forms.VectorPermute.Uzp1.data.AllProgs
      (·.Raises Forms.VectorPermute.Uzp1.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorPermute.Zip2.raiseKinds_ok :
    Forms.VectorPermute.Zip2.data.AllProgs
      (·.Raises Forms.VectorPermute.Zip2.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorPermute.Ext.raiseKinds_ok :
    Forms.VectorPermute.Ext.data.AllProgs
      (·.Raises Forms.VectorPermute.Ext.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorPermute.Uzp2.raiseKinds_ok :
    Forms.VectorPermute.Uzp2.data.AllProgs
      (·.Raises Forms.VectorPermute.Uzp2.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.InsGeneral.raiseKinds_ok :
    Forms.VectorTransfer.InsGeneral.data.AllProgs
      (·.Raises Forms.VectorTransfer.InsGeneral.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.Umov.raiseKinds_ok :
    Forms.VectorTransfer.Umov.data.AllProgs
      (·.Raises Forms.VectorTransfer.Umov.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.Tbl.raiseKinds_ok :
    Forms.VectorTransfer.Tbl.data.AllProgs
      (·.Raises Forms.VectorTransfer.Tbl.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.Smov.raiseKinds_ok :
    Forms.VectorTransfer.Smov.data.AllProgs
      (·.Raises Forms.VectorTransfer.Smov.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.InsVector.raiseKinds_ok :
    Forms.VectorTransfer.InsVector.data.AllProgs
      (·.Raises Forms.VectorTransfer.InsVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.DupGeneral.raiseKinds_ok :
    Forms.VectorTransfer.DupGeneral.data.AllProgs
      (·.Raises Forms.VectorTransfer.DupGeneral.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.DupScalar.raiseKinds_ok :
    Forms.VectorTransfer.DupScalar.data.AllProgs
      (·.Raises Forms.VectorTransfer.DupScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.Tbx.raiseKinds_ok :
    Forms.VectorTransfer.Tbx.data.AllProgs
      (·.Raises Forms.VectorTransfer.Tbx.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorTransfer.DupVector.raiseKinds_ok :
    Forms.VectorTransfer.DupVector.data.AllProgs
      (·.Raises Forms.VectorTransfer.DupVector.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
