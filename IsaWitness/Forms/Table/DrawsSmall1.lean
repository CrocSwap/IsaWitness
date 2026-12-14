module
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.Kit.Draws.Table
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

/-! Coalesced Draws facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.LogicalShift.Orn.drawsSafe_ok :
    Forms.LogicalShift.Orn.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalShift.Eon.drawsSafe_ok :
    Forms.LogicalShift.Eon.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalShift.Ands.drawsSafe_ok :
    Forms.LogicalShift.Ands.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalShift.Bics.drawsSafe_ok :
    Forms.LogicalShift.Bics.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalShift.Bic.drawsSafe_ok :
    Forms.LogicalShift.Bic.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalShift.And.drawsSafe_ok :
    Forms.LogicalShift.And.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalShift.Eor.drawsSafe_ok :
    Forms.LogicalShift.Eor.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalShift.Orr.drawsSafe_ok :
    Forms.LogicalShift.Orr.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.MoveWide.Movz.drawsSafe_ok :
    Forms.MoveWide.Movz.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.MoveWide.Movk.drawsSafe_ok :
    Forms.MoveWide.Movk.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.MoveWide.Movn.drawsSafe_ok :
    Forms.MoveWide.Movn.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Multiply.Madd.drawsSafe_ok :
    Forms.Multiply.Madd.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Multiply.Umaddl.drawsSafe_ok :
    Forms.Multiply.Umaddl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Multiply.Smaddl.drawsSafe_ok :
    Forms.Multiply.Smaddl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Multiply.Umulh.drawsSafe_ok :
    Forms.Multiply.Umulh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Multiply.Smulh.drawsSafe_ok :
    Forms.Multiply.Smulh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Multiply.Msub.drawsSafe_ok :
    Forms.Multiply.Msub.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.MultiplySubLong.Umsubl.drawsSafe_ok :
    Forms.MultiplySubLong.Umsubl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.MultiplySubLong.Smsubl.drawsSafe_ok :
    Forms.MultiplySubLong.Smsubl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Reversal.Rev32.drawsSafe_ok :
    Forms.Reversal.Rev32.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Reversal.Rev16.drawsSafe_ok :
    Forms.Reversal.Rev16.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Reversal.Rbit.drawsSafe_ok :
    Forms.Reversal.Rbit.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Reversal.Rev.drawsSafe_ok :
    Forms.Reversal.Rev.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpImmediate.Ldur.drawsSafe_ok :
    Forms.SimdFpImmediate.Ldur.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpImmediate.StrPre.drawsSafe_ok :
    Forms.SimdFpImmediate.StrPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpImmediate.LdrPre.drawsSafe_ok :
    Forms.SimdFpImmediate.LdrPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpImmediate.LdrPost.drawsSafe_ok :
    Forms.SimdFpImmediate.LdrPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpImmediate.StrPost.drawsSafe_ok :
    Forms.SimdFpImmediate.StrPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpImmediate.Stur.drawsSafe_ok :
    Forms.SimdFpImmediate.Stur.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpLiteral.drawsSafe_ok :
    Forms.SimdFpLiteral.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpOrdered.Stlur.drawsSafe_ok :
    Forms.SimdFpOrdered.Stlur.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpOrdered.Ldapur.drawsSafe_ok :
    Forms.SimdFpOrdered.Ldapur.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpPair.StpPost.drawsSafe_ok :
    Forms.SimdFpPair.StpPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpPair.LdpPost.drawsSafe_ok :
    Forms.SimdFpPair.LdpPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpPair.LdpOffset.drawsSafe_ok :
    Forms.SimdFpPair.LdpOffset.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpPair.StpPre.drawsSafe_ok :
    Forms.SimdFpPair.StpPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpPair.LdpPre.drawsSafe_ok :
    Forms.SimdFpPair.LdpPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpPair.Stnp.drawsSafe_ok :
    Forms.SimdFpPair.Stnp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpPair.StpOffset.drawsSafe_ok :
    Forms.SimdFpPair.StpOffset.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpPair.Ldnp.drawsSafe_ok :
    Forms.SimdFpPair.Ldnp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpRegister.Ldr.drawsSafe_ok :
    Forms.SimdFpRegister.Ldr.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpRegister.Str.drawsSafe_ok :
    Forms.SimdFpRegister.Str.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpUnsigned.Ldr.drawsSafe_ok :
    Forms.SimdFpUnsigned.Ldr.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpUnsigned.Str.drawsSafe_ok :
    Forms.SimdFpUnsigned.Str.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SubtractPointer.Subps.drawsSafe_ok :
    Forms.SubtractPointer.Subps.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SubtractPointer.Subp.drawsSafe_ok :
    Forms.SubtractPointer.Subp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

-- `ds_walk` needs more than the default heartbeats on this form.
set_option maxHeartbeats 1000000 in
theorem Forms.Sve.Cntd.drawsSafe_ok :
    Forms.Sve.Cntd.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VariableShift.Asrv.drawsSafe_ok :
    Forms.VariableShift.Asrv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VariableShift.Lsrv.drawsSafe_ok :
    Forms.VariableShift.Lsrv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VariableShift.Lslv.drawsSafe_ok :
    Forms.VariableShift.Lslv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VariableShift.Rorv.drawsSafe_ok :
    Forms.VariableShift.Rorv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorPermute.Zip1.drawsSafe_ok :
    Forms.VectorPermute.Zip1.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorPermute.Trn2.drawsSafe_ok :
    Forms.VectorPermute.Trn2.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorPermute.Trn1.drawsSafe_ok :
    Forms.VectorPermute.Trn1.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorPermute.Uzp1.drawsSafe_ok :
    Forms.VectorPermute.Uzp1.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorPermute.Zip2.drawsSafe_ok :
    Forms.VectorPermute.Zip2.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorPermute.Ext.drawsSafe_ok :
    Forms.VectorPermute.Ext.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorPermute.Uzp2.drawsSafe_ok :
    Forms.VectorPermute.Uzp2.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.InsGeneral.drawsSafe_ok :
    Forms.VectorTransfer.InsGeneral.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.Umov.drawsSafe_ok :
    Forms.VectorTransfer.Umov.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.Tbl.drawsSafe_ok :
    Forms.VectorTransfer.Tbl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.Smov.drawsSafe_ok :
    Forms.VectorTransfer.Smov.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.InsVector.drawsSafe_ok :
    Forms.VectorTransfer.InsVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.DupGeneral.drawsSafe_ok :
    Forms.VectorTransfer.DupGeneral.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.DupScalar.drawsSafe_ok :
    Forms.VectorTransfer.DupScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.Tbx.drawsSafe_ok :
    Forms.VectorTransfer.Tbx.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorTransfer.DupVector.drawsSafe_ok :
    Forms.VectorTransfer.DupVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
