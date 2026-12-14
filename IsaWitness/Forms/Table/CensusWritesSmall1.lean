/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.Kit.Writes.CensusWalk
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

/-! Coalesced census write-footprint facts (`s3DataLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section
theorem Forms.LogicalShift.Orn.census_writes_ok :
    Forms.LogicalShift.Orn.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LogicalShift.Eon.census_writes_ok :
    Forms.LogicalShift.Eon.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LogicalShift.Ands.census_writes_ok :
    Forms.LogicalShift.Ands.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LogicalShift.Bics.census_writes_ok :
    Forms.LogicalShift.Bics.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LogicalShift.Bic.census_writes_ok :
    Forms.LogicalShift.Bic.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LogicalShift.And.census_writes_ok :
    Forms.LogicalShift.And.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LogicalShift.Eor.census_writes_ok :
    Forms.LogicalShift.Eor.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LogicalShift.Orr.census_writes_ok :
    Forms.LogicalShift.Orr.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.MoveWide.Movz.census_writes_ok :
    Forms.MoveWide.Movz.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.MoveWide.Movk.census_writes_ok :
    Forms.MoveWide.Movk.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.MoveWide.Movn.census_writes_ok :
    Forms.MoveWide.Movn.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.Multiply.Madd.census_writes_ok :
    Forms.Multiply.Madd.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Multiply.Umaddl.census_writes_ok :
    Forms.Multiply.Umaddl.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Multiply.Smaddl.census_writes_ok :
    Forms.Multiply.Smaddl.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Multiply.Umulh.census_writes_ok :
    Forms.Multiply.Umulh.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Multiply.Smulh.census_writes_ok :
    Forms.Multiply.Smulh.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Multiply.Msub.census_writes_ok :
    Forms.Multiply.Msub.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.MultiplySubLong.Umsubl.census_writes_ok :
    Forms.MultiplySubLong.Umsubl.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.MultiplySubLong.Smsubl.census_writes_ok :
    Forms.MultiplySubLong.Smsubl.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.Reversal.Rev32.census_writes_ok :
    Forms.Reversal.Rev32.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Reversal.Rev16.census_writes_ok :
    Forms.Reversal.Rev16.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Reversal.Rbit.census_writes_ok :
    Forms.Reversal.Rbit.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Reversal.Rev.census_writes_ok :
    Forms.Reversal.Rev.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.SimdFpImmediate.Ldur.census_writes_ok :
    Forms.SimdFpImmediate.Ldur.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdFpImmediate.StrPre.census_writes_ok :
    Forms.SimdFpImmediate.StrPre.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdFpImmediate.LdrPre.census_writes_ok :
    Forms.SimdFpImmediate.LdrPre.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdFpImmediate.LdrPost.census_writes_ok :
    Forms.SimdFpImmediate.LdrPost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdFpImmediate.StrPost.census_writes_ok :
    Forms.SimdFpImmediate.StrPost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdFpImmediate.Stur.census_writes_ok :
    Forms.SimdFpImmediate.Stur.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.SimdFpLiteral.census_writes_ok :
    Forms.SimdFpLiteral.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.SimdFpOrdered.Stlur.census_writes_ok :
    Forms.SimdFpOrdered.Stlur.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdFpOrdered.Ldapur.census_writes_ok :
    Forms.SimdFpOrdered.Ldapur.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.SimdFpPair.StpPost.census_writes_ok :
    Forms.SimdFpPair.StpPost.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdFpPair.LdpPost.census_writes_ok :
    Forms.SimdFpPair.LdpPost.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdFpPair.LdpOffset.census_writes_ok :
    Forms.SimdFpPair.LdpOffset.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdFpPair.StpPre.census_writes_ok :
    Forms.SimdFpPair.StpPre.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdFpPair.LdpPre.census_writes_ok :
    Forms.SimdFpPair.LdpPre.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdFpPair.Stnp.census_writes_ok :
    Forms.SimdFpPair.Stnp.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdFpPair.StpOffset.census_writes_ok :
    Forms.SimdFpPair.StpOffset.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdFpPair.Ldnp.census_writes_ok :
    Forms.SimdFpPair.Ldnp.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.SimdFpRegister.Ldr.census_writes_ok :
    Forms.SimdFpRegister.Ldr.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdFpRegister.Str.census_writes_ok :
    Forms.SimdFpRegister.Str.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.SimdFpUnsigned.Ldr.census_writes_ok :
    Forms.SimdFpUnsigned.Ldr.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdFpUnsigned.Str.census_writes_ok :
    Forms.SimdFpUnsigned.Str.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.SubtractPointer.Subps.census_writes_ok :
    Forms.SubtractPointer.Subps.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SubtractPointer.Subp.census_writes_ok :
    Forms.SubtractPointer.Subp.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.Sve.Cntd.census_writes_ok :
    Forms.Sve.Cntd.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VariableShift.Asrv.census_writes_ok :
    Forms.VariableShift.Asrv.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VariableShift.Lsrv.census_writes_ok :
    Forms.VariableShift.Lsrv.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VariableShift.Lslv.census_writes_ok :
    Forms.VariableShift.Lslv.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VariableShift.Rorv.census_writes_ok :
    Forms.VariableShift.Rorv.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorPermute.Zip1.census_writes_ok :
    Forms.VectorPermute.Zip1.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorPermute.Trn2.census_writes_ok :
    Forms.VectorPermute.Trn2.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorPermute.Trn1.census_writes_ok :
    Forms.VectorPermute.Trn1.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorPermute.Uzp1.census_writes_ok :
    Forms.VectorPermute.Uzp1.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorPermute.Zip2.census_writes_ok :
    Forms.VectorPermute.Zip2.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorPermute.Ext.census_writes_ok :
    Forms.VectorPermute.Ext.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorPermute.Uzp2.census_writes_ok :
    Forms.VectorPermute.Uzp2.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorTransfer.InsGeneral.census_writes_ok :
    Forms.VectorTransfer.InsGeneral.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorTransfer.Umov.census_writes_ok :
    Forms.VectorTransfer.Umov.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorTransfer.Tbl.census_writes_ok :
    Forms.VectorTransfer.Tbl.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorTransfer.Smov.census_writes_ok :
    Forms.VectorTransfer.Smov.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorTransfer.InsVector.census_writes_ok :
    Forms.VectorTransfer.InsVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorTransfer.DupGeneral.census_writes_ok :
    Forms.VectorTransfer.DupGeneral.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorTransfer.DupScalar.census_writes_ok :
    Forms.VectorTransfer.DupScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorTransfer.Tbx.census_writes_ok :
    Forms.VectorTransfer.Tbx.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorTransfer.DupVector.census_writes_ok :
    Forms.VectorTransfer.DupVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


end
end IsaWitness.Forms.Impl
