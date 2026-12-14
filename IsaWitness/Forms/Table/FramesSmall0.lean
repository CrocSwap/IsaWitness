module
public import IsaWitness.Forms.AddSubCarry.Table0
public import IsaWitness.Forms.Kit.Frames.Table
public import IsaWitness.Forms.AddSubExtend.Table0
public import IsaWitness.Forms.AddSubImm.Table0
public import IsaWitness.Forms.AddSubShift.Table0
public import IsaWitness.Forms.AddressRelative.Table0
public import IsaWitness.Forms.Bitfield.Table0
public import IsaWitness.Forms.Conditional.Table0
public import IsaWitness.Forms.Crc.Table0
public import IsaWitness.Forms.Cssc.Table0
public import IsaWitness.Forms.Divide.Table0
public import IsaWitness.Forms.Extract.Table0
public import IsaWitness.Forms.FlagManipulate.Table0
public import IsaWitness.Forms.IntegerPac.Table0
public import IsaWitness.Forms.LeadingCount.Table0
public import IsaWitness.Forms.LogicalImm.Table0

/-! Coalesced Frames facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
fk_frame Forms.AddSubCarry.resultFrames

theorem Forms.AddSubCarry.Adcs.framesOk :
    Forms.AddSubCarry.Adcs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubCarry.Adc.framesOk :
    Forms.AddSubCarry.Adc.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubCarry.Sbcs.framesOk :
    Forms.AddSubCarry.Sbcs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubCarry.Sbc.framesOk :
    Forms.AddSubCarry.Sbc.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.AddSubExtend.frames

theorem Forms.AddSubExtend.Sub.framesOk :
    Forms.AddSubExtend.Sub.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubExtend.Subs.framesOk :
    Forms.AddSubExtend.Subs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubExtend.Adds.framesOk :
    Forms.AddSubExtend.Adds.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubExtend.Add.framesOk :
    Forms.AddSubExtend.Add.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.AddSubImm.result_frames

theorem Forms.AddSubImm.Sub.framesOk :
    Forms.AddSubImm.Sub.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubImm.Add.framesOk :
    Forms.AddSubImm.Add.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubImm.Adds.framesOk :
    Forms.AddSubImm.Adds.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubImm.Subs.framesOk :
    Forms.AddSubImm.Subs.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.AddSubShift.result_frames

theorem Forms.AddSubShift.Add.framesOk :
    Forms.AddSubShift.Add.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubShift.Adds.framesOk :
    Forms.AddSubShift.Adds.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubShift.Sub.framesOk :
    Forms.AddSubShift.Sub.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddSubShift.Subs.framesOk :
    Forms.AddSubShift.Subs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddressRelative.Adrp.framesOk :
    Forms.AddressRelative.Adrp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.AddressRelative.Adr.framesOk :
    Forms.AddressRelative.Adr.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.Bitfield.resultFrames

theorem Forms.Bitfield.Bfm.framesOk :
    Forms.Bitfield.Bfm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Bitfield.Sbfm.framesOk :
    Forms.Bitfield.Sbfm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Bitfield.Ubfm.framesOk :
    Forms.Bitfield.Ubfm.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.Conditional.update_frames

theorem Forms.Conditional.CcmpReg.framesOk :
    Forms.Conditional.CcmpReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Conditional.CcmnImm.framesOk :
    Forms.Conditional.CcmnImm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Conditional.Csinv.framesOk :
    Forms.Conditional.Csinv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Conditional.Csneg.framesOk :
    Forms.Conditional.Csneg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Conditional.Csinc.framesOk :
    Forms.Conditional.Csinc.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Conditional.Csel.framesOk :
    Forms.Conditional.Csel.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Conditional.CcmpImm.framesOk :
    Forms.Conditional.CcmpImm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Conditional.CcmnReg.framesOk :
    Forms.Conditional.CcmnReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crc.Crc32c.framesOk :
    Forms.Crc.Crc32c.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Crc.Crc32.framesOk :
    Forms.Crc.Crc32.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Cssc.Umin.framesOk :
    Forms.Cssc.Umin.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Cssc.Smax.framesOk :
    Forms.Cssc.Smax.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Cssc.Smin.framesOk :
    Forms.Cssc.Smin.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Cssc.Abs.framesOk :
    Forms.Cssc.Abs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Cssc.Cnt.framesOk :
    Forms.Cssc.Cnt.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Cssc.Ctz.framesOk :
    Forms.Cssc.Ctz.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Cssc.Umax.framesOk :
    Forms.Cssc.Umax.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Divide.Udiv.framesOk :
    Forms.Divide.Udiv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Divide.Sdiv.framesOk :
    Forms.Divide.Sdiv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.Extract.Extr.framesOk :
    Forms.Extract.Extr.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.FlagManipulate.Axflag.write_frame
fk_frame Forms.FlagManipulate.Cfinv.write_frame
fk_frame Forms.FlagManipulate.Xaflag.write_frame
fk_frame Forms.FlagManipulate.frames

theorem Forms.FlagManipulate.Cfinv.framesOk :
    Forms.FlagManipulate.Cfinv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.FlagManipulate.Setf.framesOk :
    Forms.FlagManipulate.Setf.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.FlagManipulate.Xaflag.framesOk :
    Forms.FlagManipulate.Xaflag.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.FlagManipulate.Axflag.framesOk :
    Forms.FlagManipulate.Axflag.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.FlagManipulate.Rmif.framesOk :
    Forms.FlagManipulate.Rmif.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Pacga.framesOk :
    Forms.IntegerPac.Pacga.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Pacib.framesOk :
    Forms.IntegerPac.Pacib.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Xpac.framesOk :
    Forms.IntegerPac.Xpac.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Autia.framesOk :
    Forms.IntegerPac.Autia.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Pacda.framesOk :
    Forms.IntegerPac.Pacda.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Autda.framesOk :
    Forms.IntegerPac.Autda.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Autdb.framesOk :
    Forms.IntegerPac.Autdb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Pacia.framesOk :
    Forms.IntegerPac.Pacia.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Pacdb.framesOk :
    Forms.IntegerPac.Pacdb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.IntegerPac.Autib.framesOk :
    Forms.IntegerPac.Autib.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LeadingCount.Clz.framesOk :
    Forms.LeadingCount.Clz.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LeadingCount.Cls.framesOk :
    Forms.LeadingCount.Cls.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.LogicalImm.resultFrames

theorem Forms.LogicalImm.Eor.framesOk :
    Forms.LogicalImm.Eor.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalImm.And.framesOk :
    Forms.LogicalImm.And.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalImm.Orr.framesOk :
    Forms.LogicalImm.Orr.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LogicalImm.Ands.framesOk :
    Forms.LogicalImm.Ands.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
