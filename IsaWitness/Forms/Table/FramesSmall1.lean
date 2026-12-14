module
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.Kit.Frames.Table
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

/-! Coalesced Frames facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
fk_frame Forms.LogicalShift.frames

theorem Forms.LogicalShift.Orn.framesOk :
    Forms.LogicalShift.Orn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalShift.Eon.framesOk :
    Forms.LogicalShift.Eon.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalShift.Ands.framesOk :
    Forms.LogicalShift.Ands.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalShift.Bics.framesOk :
    Forms.LogicalShift.Bics.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalShift.Bic.framesOk :
    Forms.LogicalShift.Bic.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalShift.And.framesOk :
    Forms.LogicalShift.And.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalShift.Eor.framesOk :
    Forms.LogicalShift.Eor.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalShift.Orr.framesOk :
    Forms.LogicalShift.Orr.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.MoveWide.write_frames

theorem Forms.MoveWide.Movz.framesOk :
    Forms.MoveWide.Movz.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.MoveWide.Movk.framesOk :
    Forms.MoveWide.Movk.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.MoveWide.Movn.framesOk :
    Forms.MoveWide.Movn.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.Multiply.resultFrames

theorem Forms.Multiply.Madd.framesOk :
    Forms.Multiply.Madd.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Multiply.Umaddl.framesOk :
    Forms.Multiply.Umaddl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Multiply.Smaddl.framesOk :
    Forms.Multiply.Smaddl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Multiply.Umulh.framesOk :
    Forms.Multiply.Umulh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Multiply.Smulh.framesOk :
    Forms.Multiply.Smulh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Multiply.Msub.framesOk :
    Forms.Multiply.Msub.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.MultiplySubLong.Umsubl.framesOk :
    Forms.MultiplySubLong.Umsubl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.MultiplySubLong.Smsubl.framesOk :
    Forms.MultiplySubLong.Smsubl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Reversal.Rev32.framesOk :
    Forms.Reversal.Rev32.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Reversal.Rev16.framesOk :
    Forms.Reversal.Rev16.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Reversal.Rbit.framesOk :
    Forms.Reversal.Rbit.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Reversal.Rev.framesOk :
    Forms.Reversal.Rev.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpImmediate.Ldur.framesOk :
    Forms.SimdFpImmediate.Ldur.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpImmediate.StrPre.framesOk :
    Forms.SimdFpImmediate.StrPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpImmediate.LdrPre.framesOk :
    Forms.SimdFpImmediate.LdrPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpImmediate.LdrPost.framesOk :
    Forms.SimdFpImmediate.LdrPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpImmediate.StrPost.framesOk :
    Forms.SimdFpImmediate.StrPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpImmediate.Stur.framesOk :
    Forms.SimdFpImmediate.Stur.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpLiteral.framesOk :
    Forms.SimdFpLiteral.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpOrdered.Stlur.framesOk :
    Forms.SimdFpOrdered.Stlur.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpOrdered.Ldapur.framesOk :
    Forms.SimdFpOrdered.Ldapur.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpPair.StpPost.framesOk :
    Forms.SimdFpPair.StpPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpPair.LdpPost.framesOk :
    Forms.SimdFpPair.LdpPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpPair.LdpOffset.framesOk :
    Forms.SimdFpPair.LdpOffset.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpPair.StpPre.framesOk :
    Forms.SimdFpPair.StpPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpPair.LdpPre.framesOk :
    Forms.SimdFpPair.LdpPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpPair.Stnp.framesOk :
    Forms.SimdFpPair.Stnp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpPair.StpOffset.framesOk :
    Forms.SimdFpPair.StpOffset.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpPair.Ldnp.framesOk :
    Forms.SimdFpPair.Ldnp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpRegister.Ldr.framesOk :
    Forms.SimdFpRegister.Ldr.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpRegister.Str.framesOk :
    Forms.SimdFpRegister.Str.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpUnsigned.Ldr.framesOk :
    Forms.SimdFpUnsigned.Ldr.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SimdFpUnsigned.Str.framesOk :
    Forms.SimdFpUnsigned.Str.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.SubtractPointer.frames

theorem Forms.SubtractPointer.Subps.framesOk :
    Forms.SubtractPointer.Subps.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.SubtractPointer.Subp.framesOk :
    Forms.SubtractPointer.Subp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Sve.Cntd.framesOk :
    Forms.Sve.Cntd.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VariableShift.Asrv.framesOk :
    Forms.VariableShift.Asrv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VariableShift.Lsrv.framesOk :
    Forms.VariableShift.Lsrv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VariableShift.Lslv.framesOk :
    Forms.VariableShift.Lslv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VariableShift.Rorv.framesOk :
    Forms.VariableShift.Rorv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorPermute.Zip1.framesOk :
    Forms.VectorPermute.Zip1.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorPermute.Trn2.framesOk :
    Forms.VectorPermute.Trn2.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorPermute.Trn1.framesOk :
    Forms.VectorPermute.Trn1.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorPermute.Uzp1.framesOk :
    Forms.VectorPermute.Uzp1.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorPermute.Zip2.framesOk :
    Forms.VectorPermute.Zip2.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorPermute.Ext.framesOk :
    Forms.VectorPermute.Ext.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorPermute.Uzp2.framesOk :
    Forms.VectorPermute.Uzp2.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.InsGeneral.framesOk :
    Forms.VectorTransfer.InsGeneral.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.Umov.framesOk :
    Forms.VectorTransfer.Umov.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.Tbl.framesOk :
    Forms.VectorTransfer.Tbl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.Smov.framesOk :
    Forms.VectorTransfer.Smov.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.InsVector.framesOk :
    Forms.VectorTransfer.InsVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.DupGeneral.framesOk :
    Forms.VectorTransfer.DupGeneral.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.DupScalar.framesOk :
    Forms.VectorTransfer.DupScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.Tbx.framesOk :
    Forms.VectorTransfer.Tbx.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorTransfer.DupVector.framesOk :
    Forms.VectorTransfer.DupVector.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
