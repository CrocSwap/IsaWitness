module
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.Kit.Calls.Table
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

/-! Coalesced Calls facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.LogicalShift.Orn.calls_ok :
    Forms.LogicalShift.Orn.data.AllProgs (·.Calls Forms.LogicalShift.Orn.data.calls) := by
  ck_walk

theorem Forms.LogicalShift.Eon.calls_ok :
    Forms.LogicalShift.Eon.data.AllProgs (·.Calls Forms.LogicalShift.Eon.data.calls) := by
  ck_walk

theorem Forms.LogicalShift.Ands.calls_ok :
    Forms.LogicalShift.Ands.data.AllProgs (·.Calls Forms.LogicalShift.Ands.data.calls) := by
  ck_walk

theorem Forms.LogicalShift.Bics.calls_ok :
    Forms.LogicalShift.Bics.data.AllProgs (·.Calls Forms.LogicalShift.Bics.data.calls) := by
  ck_walk

theorem Forms.LogicalShift.Bic.calls_ok :
    Forms.LogicalShift.Bic.data.AllProgs (·.Calls Forms.LogicalShift.Bic.data.calls) := by
  ck_walk

theorem Forms.LogicalShift.And.calls_ok :
    Forms.LogicalShift.And.data.AllProgs (·.Calls Forms.LogicalShift.And.data.calls) := by
  ck_walk

theorem Forms.LogicalShift.Eor.calls_ok :
    Forms.LogicalShift.Eor.data.AllProgs (·.Calls Forms.LogicalShift.Eor.data.calls) := by
  ck_walk

theorem Forms.LogicalShift.Orr.calls_ok :
    Forms.LogicalShift.Orr.data.AllProgs (·.Calls Forms.LogicalShift.Orr.data.calls) := by
  ck_walk

theorem Forms.MoveWide.Movz.calls_ok :
    Forms.MoveWide.Movz.data.AllProgs (·.Calls Forms.MoveWide.Movz.data.calls) := by
  ck_walk

theorem Forms.MoveWide.Movk.calls_ok :
    Forms.MoveWide.Movk.data.AllProgs (·.Calls Forms.MoveWide.Movk.data.calls) := by
  ck_walk

theorem Forms.MoveWide.Movn.calls_ok :
    Forms.MoveWide.Movn.data.AllProgs (·.Calls Forms.MoveWide.Movn.data.calls) := by
  ck_walk

theorem Forms.Multiply.Madd.calls_ok :
    Forms.Multiply.Madd.data.AllProgs (·.Calls Forms.Multiply.Madd.data.calls) := by
  ck_walk

theorem Forms.Multiply.Umaddl.calls_ok :
    Forms.Multiply.Umaddl.data.AllProgs (·.Calls Forms.Multiply.Umaddl.data.calls) := by
  ck_walk

theorem Forms.Multiply.Smaddl.calls_ok :
    Forms.Multiply.Smaddl.data.AllProgs (·.Calls Forms.Multiply.Smaddl.data.calls) := by
  ck_walk

theorem Forms.Multiply.Umulh.calls_ok :
    Forms.Multiply.Umulh.data.AllProgs (·.Calls Forms.Multiply.Umulh.data.calls) := by
  ck_walk

theorem Forms.Multiply.Smulh.calls_ok :
    Forms.Multiply.Smulh.data.AllProgs (·.Calls Forms.Multiply.Smulh.data.calls) := by
  ck_walk

theorem Forms.Multiply.Msub.calls_ok :
    Forms.Multiply.Msub.data.AllProgs (·.Calls Forms.Multiply.Msub.data.calls) := by
  ck_walk

theorem Forms.MultiplySubLong.Umsubl.calls_ok :
    Forms.MultiplySubLong.Umsubl.data.AllProgs
      (·.Calls Forms.MultiplySubLong.Umsubl.data.calls) := by
  ck_walk

theorem Forms.MultiplySubLong.Smsubl.calls_ok :
    Forms.MultiplySubLong.Smsubl.data.AllProgs
      (·.Calls Forms.MultiplySubLong.Smsubl.data.calls) := by
  ck_walk

theorem Forms.Reversal.Rev32.calls_ok :
    Forms.Reversal.Rev32.data.AllProgs (·.Calls Forms.Reversal.Rev32.data.calls) := by
  ck_walk

theorem Forms.Reversal.Rev16.calls_ok :
    Forms.Reversal.Rev16.data.AllProgs (·.Calls Forms.Reversal.Rev16.data.calls) := by
  ck_walk

theorem Forms.Reversal.Rbit.calls_ok :
    Forms.Reversal.Rbit.data.AllProgs (·.Calls Forms.Reversal.Rbit.data.calls) := by
  ck_walk

theorem Forms.Reversal.Rev.calls_ok :
    Forms.Reversal.Rev.data.AllProgs (·.Calls Forms.Reversal.Rev.data.calls) := by
  ck_walk

theorem Forms.SimdFpImmediate.Ldur.calls_ok :
    Forms.SimdFpImmediate.Ldur.data.AllProgs (·.Calls Forms.SimdFpImmediate.Ldur.data.calls) := by
  ck_walk

theorem Forms.SimdFpImmediate.StrPre.calls_ok :
    Forms.SimdFpImmediate.StrPre.data.AllProgs
      (·.Calls Forms.SimdFpImmediate.StrPre.data.calls) := by
  ck_walk

theorem Forms.SimdFpImmediate.LdrPre.calls_ok :
    Forms.SimdFpImmediate.LdrPre.data.AllProgs
      (·.Calls Forms.SimdFpImmediate.LdrPre.data.calls) := by
  ck_walk

theorem Forms.SimdFpImmediate.LdrPost.calls_ok :
    Forms.SimdFpImmediate.LdrPost.data.AllProgs
      (·.Calls Forms.SimdFpImmediate.LdrPost.data.calls) := by
  ck_walk

theorem Forms.SimdFpImmediate.StrPost.calls_ok :
    Forms.SimdFpImmediate.StrPost.data.AllProgs
      (·.Calls Forms.SimdFpImmediate.StrPost.data.calls) := by
  ck_walk

theorem Forms.SimdFpImmediate.Stur.calls_ok :
    Forms.SimdFpImmediate.Stur.data.AllProgs (·.Calls Forms.SimdFpImmediate.Stur.data.calls) := by
  ck_walk

theorem Forms.SimdFpLiteral.calls_ok :
    Forms.SimdFpLiteral.data.AllProgs (·.Calls Forms.SimdFpLiteral.data.calls) := by
  ck_walk

theorem Forms.SimdFpOrdered.Stlur.calls_ok :
    Forms.SimdFpOrdered.Stlur.data.AllProgs (·.Calls Forms.SimdFpOrdered.Stlur.data.calls) := by
  ck_walk

theorem Forms.SimdFpOrdered.Ldapur.calls_ok :
    Forms.SimdFpOrdered.Ldapur.data.AllProgs (·.Calls Forms.SimdFpOrdered.Ldapur.data.calls) := by
  ck_walk

theorem Forms.SimdFpPair.StpPost.calls_ok :
    Forms.SimdFpPair.StpPost.data.AllProgs (·.Calls Forms.SimdFpPair.StpPost.data.calls) := by
  ck_walk

theorem Forms.SimdFpPair.LdpPost.calls_ok :
    Forms.SimdFpPair.LdpPost.data.AllProgs (·.Calls Forms.SimdFpPair.LdpPost.data.calls) := by
  ck_walk

theorem Forms.SimdFpPair.LdpOffset.calls_ok :
    Forms.SimdFpPair.LdpOffset.data.AllProgs (·.Calls Forms.SimdFpPair.LdpOffset.data.calls) := by
  ck_walk

theorem Forms.SimdFpPair.StpPre.calls_ok :
    Forms.SimdFpPair.StpPre.data.AllProgs (·.Calls Forms.SimdFpPair.StpPre.data.calls) := by
  ck_walk

theorem Forms.SimdFpPair.LdpPre.calls_ok :
    Forms.SimdFpPair.LdpPre.data.AllProgs (·.Calls Forms.SimdFpPair.LdpPre.data.calls) := by
  ck_walk

theorem Forms.SimdFpPair.Stnp.calls_ok :
    Forms.SimdFpPair.Stnp.data.AllProgs (·.Calls Forms.SimdFpPair.Stnp.data.calls) := by
  ck_walk

theorem Forms.SimdFpPair.StpOffset.calls_ok :
    Forms.SimdFpPair.StpOffset.data.AllProgs (·.Calls Forms.SimdFpPair.StpOffset.data.calls) := by
  ck_walk

theorem Forms.SimdFpPair.Ldnp.calls_ok :
    Forms.SimdFpPair.Ldnp.data.AllProgs (·.Calls Forms.SimdFpPair.Ldnp.data.calls) := by
  ck_walk

theorem Forms.SimdFpRegister.Ldr.calls_ok :
    Forms.SimdFpRegister.Ldr.data.AllProgs (·.Calls Forms.SimdFpRegister.Ldr.data.calls) := by
  ck_walk

theorem Forms.SimdFpRegister.Str.calls_ok :
    Forms.SimdFpRegister.Str.data.AllProgs (·.Calls Forms.SimdFpRegister.Str.data.calls) := by
  ck_walk

theorem Forms.SimdFpUnsigned.Ldr.calls_ok :
    Forms.SimdFpUnsigned.Ldr.data.AllProgs (·.Calls Forms.SimdFpUnsigned.Ldr.data.calls) := by
  ck_walk

theorem Forms.SimdFpUnsigned.Str.calls_ok :
    Forms.SimdFpUnsigned.Str.data.AllProgs (·.Calls Forms.SimdFpUnsigned.Str.data.calls) := by
  ck_walk

theorem Forms.SubtractPointer.Subps.calls_ok :
    Forms.SubtractPointer.Subps.data.AllProgs (·.Calls Forms.SubtractPointer.Subps.data.calls) := by
  ck_walk

theorem Forms.SubtractPointer.Subp.calls_ok :
    Forms.SubtractPointer.Subp.data.AllProgs (·.Calls Forms.SubtractPointer.Subp.data.calls) := by
  ck_walk

theorem Forms.Sve.Cntd.calls_ok :
    Forms.Sve.Cntd.data.AllProgs (·.Calls Forms.Sve.Cntd.data.calls) := by
  ck_walk

theorem Forms.VariableShift.Asrv.calls_ok :
    Forms.VariableShift.Asrv.data.AllProgs (·.Calls Forms.VariableShift.Asrv.data.calls) := by
  ck_walk

theorem Forms.VariableShift.Lsrv.calls_ok :
    Forms.VariableShift.Lsrv.data.AllProgs (·.Calls Forms.VariableShift.Lsrv.data.calls) := by
  ck_walk

theorem Forms.VariableShift.Lslv.calls_ok :
    Forms.VariableShift.Lslv.data.AllProgs (·.Calls Forms.VariableShift.Lslv.data.calls) := by
  ck_walk

theorem Forms.VariableShift.Rorv.calls_ok :
    Forms.VariableShift.Rorv.data.AllProgs (·.Calls Forms.VariableShift.Rorv.data.calls) := by
  ck_walk

theorem Forms.VectorPermute.Zip1.calls_ok :
    Forms.VectorPermute.Zip1.data.AllProgs (·.Calls Forms.VectorPermute.Zip1.data.calls) := by
  ck_walk

theorem Forms.VectorPermute.Trn2.calls_ok :
    Forms.VectorPermute.Trn2.data.AllProgs (·.Calls Forms.VectorPermute.Trn2.data.calls) := by
  ck_walk

theorem Forms.VectorPermute.Trn1.calls_ok :
    Forms.VectorPermute.Trn1.data.AllProgs (·.Calls Forms.VectorPermute.Trn1.data.calls) := by
  ck_walk

theorem Forms.VectorPermute.Uzp1.calls_ok :
    Forms.VectorPermute.Uzp1.data.AllProgs (·.Calls Forms.VectorPermute.Uzp1.data.calls) := by
  ck_walk

theorem Forms.VectorPermute.Zip2.calls_ok :
    Forms.VectorPermute.Zip2.data.AllProgs (·.Calls Forms.VectorPermute.Zip2.data.calls) := by
  ck_walk

theorem Forms.VectorPermute.Ext.calls_ok :
    Forms.VectorPermute.Ext.data.AllProgs (·.Calls Forms.VectorPermute.Ext.data.calls) := by
  ck_walk

theorem Forms.VectorPermute.Uzp2.calls_ok :
    Forms.VectorPermute.Uzp2.data.AllProgs (·.Calls Forms.VectorPermute.Uzp2.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.InsGeneral.calls_ok :
    Forms.VectorTransfer.InsGeneral.data.AllProgs
      (·.Calls Forms.VectorTransfer.InsGeneral.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.Umov.calls_ok :
    Forms.VectorTransfer.Umov.data.AllProgs (·.Calls Forms.VectorTransfer.Umov.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.Tbl.calls_ok :
    Forms.VectorTransfer.Tbl.data.AllProgs (·.Calls Forms.VectorTransfer.Tbl.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.Smov.calls_ok :
    Forms.VectorTransfer.Smov.data.AllProgs (·.Calls Forms.VectorTransfer.Smov.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.InsVector.calls_ok :
    Forms.VectorTransfer.InsVector.data.AllProgs
      (·.Calls Forms.VectorTransfer.InsVector.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.DupGeneral.calls_ok :
    Forms.VectorTransfer.DupGeneral.data.AllProgs
      (·.Calls Forms.VectorTransfer.DupGeneral.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.DupScalar.calls_ok :
    Forms.VectorTransfer.DupScalar.data.AllProgs
      (·.Calls Forms.VectorTransfer.DupScalar.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.Tbx.calls_ok :
    Forms.VectorTransfer.Tbx.data.AllProgs (·.Calls Forms.VectorTransfer.Tbx.data.calls) := by
  ck_walk

theorem Forms.VectorTransfer.DupVector.calls_ok :
    Forms.VectorTransfer.DupVector.data.AllProgs
      (·.Calls Forms.VectorTransfer.DupVector.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
