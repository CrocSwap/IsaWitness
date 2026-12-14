module
public import IsaWitness.Forms.AddSubCarry.Table0
public import IsaWitness.Forms.Kit.Writes.Table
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

/-! Coalesced write-footprint facts (`writes_ok`, D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.AddSubCarry.Adcs.writes_ok :
    Forms.AddSubCarry.Adcs.data.AllProgs (·.Writes Forms.AddSubCarry.Adcs.data.writes) := by
  wk_walk

theorem Forms.AddSubCarry.Adc.writes_ok :
    Forms.AddSubCarry.Adc.data.AllProgs (·.Writes Forms.AddSubCarry.Adc.data.writes) := by
  wk_walk

theorem Forms.AddSubCarry.Sbcs.writes_ok :
    Forms.AddSubCarry.Sbcs.data.AllProgs (·.Writes Forms.AddSubCarry.Sbcs.data.writes) := by
  wk_walk

theorem Forms.AddSubCarry.Sbc.writes_ok :
    Forms.AddSubCarry.Sbc.data.AllProgs (·.Writes Forms.AddSubCarry.Sbc.data.writes) := by
  wk_walk


theorem Forms.AddSubExtend.Sub.writes_ok :
    Forms.AddSubExtend.Sub.data.AllProgs (·.Writes Forms.AddSubExtend.Sub.data.writes) := by
  wk_walk

theorem Forms.AddSubExtend.Subs.writes_ok :
    Forms.AddSubExtend.Subs.data.AllProgs (·.Writes Forms.AddSubExtend.Subs.data.writes) := by
  wk_walk

theorem Forms.AddSubExtend.Adds.writes_ok :
    Forms.AddSubExtend.Adds.data.AllProgs (·.Writes Forms.AddSubExtend.Adds.data.writes) := by
  wk_walk

theorem Forms.AddSubExtend.Add.writes_ok :
    Forms.AddSubExtend.Add.data.AllProgs (·.Writes Forms.AddSubExtend.Add.data.writes) := by
  wk_walk


theorem Forms.AddSubImm.Sub.writes_ok :
    Forms.AddSubImm.Sub.data.AllProgs (·.Writes Forms.AddSubImm.Sub.data.writes) := by
  wk_walk

theorem Forms.AddSubImm.Add.writes_ok :
    Forms.AddSubImm.Add.data.AllProgs (·.Writes Forms.AddSubImm.Add.data.writes) := by
  wk_walk

theorem Forms.AddSubImm.Adds.writes_ok :
    Forms.AddSubImm.Adds.data.AllProgs (·.Writes Forms.AddSubImm.Adds.data.writes) := by
  wk_walk

theorem Forms.AddSubImm.Subs.writes_ok :
    Forms.AddSubImm.Subs.data.AllProgs (·.Writes Forms.AddSubImm.Subs.data.writes) := by
  wk_walk


theorem Forms.AddSubShift.Add.writes_ok :
    Forms.AddSubShift.Add.data.AllProgs (·.Writes Forms.AddSubShift.Add.data.writes) := by
  wk_walk

theorem Forms.AddSubShift.Adds.writes_ok :
    Forms.AddSubShift.Adds.data.AllProgs (·.Writes Forms.AddSubShift.Adds.data.writes) := by
  wk_walk

theorem Forms.AddSubShift.Sub.writes_ok :
    Forms.AddSubShift.Sub.data.AllProgs (·.Writes Forms.AddSubShift.Sub.data.writes) := by
  wk_walk

theorem Forms.AddSubShift.Subs.writes_ok :
    Forms.AddSubShift.Subs.data.AllProgs (·.Writes Forms.AddSubShift.Subs.data.writes) := by
  wk_walk


theorem Forms.AddressRelative.Adrp.writes_ok :
    Forms.AddressRelative.Adrp.data.AllProgs (·.Writes Forms.AddressRelative.Adrp.data.writes) := by
  wk_walk

theorem Forms.AddressRelative.Adr.writes_ok :
    Forms.AddressRelative.Adr.data.AllProgs (·.Writes Forms.AddressRelative.Adr.data.writes) := by
  wk_walk


theorem Forms.Bitfield.Bfm.writes_ok :
    Forms.Bitfield.Bfm.data.AllProgs (·.Writes Forms.Bitfield.Bfm.data.writes) := by
  wk_walk

theorem Forms.Bitfield.Sbfm.writes_ok :
    Forms.Bitfield.Sbfm.data.AllProgs (·.Writes Forms.Bitfield.Sbfm.data.writes) := by
  wk_walk

theorem Forms.Bitfield.Ubfm.writes_ok :
    Forms.Bitfield.Ubfm.data.AllProgs (·.Writes Forms.Bitfield.Ubfm.data.writes) := by
  wk_walk


theorem Forms.Conditional.CcmpReg.writes_ok :
    Forms.Conditional.CcmpReg.data.AllProgs (·.Writes Forms.Conditional.CcmpReg.data.writes) := by
  wk_walk

theorem Forms.Conditional.CcmnImm.writes_ok :
    Forms.Conditional.CcmnImm.data.AllProgs (·.Writes Forms.Conditional.CcmnImm.data.writes) := by
  wk_walk

theorem Forms.Conditional.Csinv.writes_ok :
    Forms.Conditional.Csinv.data.AllProgs (·.Writes Forms.Conditional.Csinv.data.writes) := by
  wk_walk

theorem Forms.Conditional.Csneg.writes_ok :
    Forms.Conditional.Csneg.data.AllProgs (·.Writes Forms.Conditional.Csneg.data.writes) := by
  wk_walk

theorem Forms.Conditional.Csinc.writes_ok :
    Forms.Conditional.Csinc.data.AllProgs (·.Writes Forms.Conditional.Csinc.data.writes) := by
  wk_walk

theorem Forms.Conditional.Csel.writes_ok :
    Forms.Conditional.Csel.data.AllProgs (·.Writes Forms.Conditional.Csel.data.writes) := by
  wk_walk

theorem Forms.Conditional.CcmpImm.writes_ok :
    Forms.Conditional.CcmpImm.data.AllProgs (·.Writes Forms.Conditional.CcmpImm.data.writes) := by
  wk_walk

theorem Forms.Conditional.CcmnReg.writes_ok :
    Forms.Conditional.CcmnReg.data.AllProgs (·.Writes Forms.Conditional.CcmnReg.data.writes) := by
  wk_walk


theorem Forms.Crc.Crc32c.writes_ok :
    Forms.Crc.Crc32c.data.AllProgs (·.Writes Forms.Crc.Crc32c.data.writes) := by
  wk_walk

theorem Forms.Crc.Crc32.writes_ok :
    Forms.Crc.Crc32.data.AllProgs (·.Writes Forms.Crc.Crc32.data.writes) := by
  wk_walk


theorem Forms.Cssc.Umin.writes_ok :
    Forms.Cssc.Umin.data.AllProgs (·.Writes Forms.Cssc.Umin.data.writes) := by
  wk_walk

theorem Forms.Cssc.Smax.writes_ok :
    Forms.Cssc.Smax.data.AllProgs (·.Writes Forms.Cssc.Smax.data.writes) := by
  wk_walk

theorem Forms.Cssc.Smin.writes_ok :
    Forms.Cssc.Smin.data.AllProgs (·.Writes Forms.Cssc.Smin.data.writes) := by
  wk_walk

theorem Forms.Cssc.Abs.writes_ok :
    Forms.Cssc.Abs.data.AllProgs (·.Writes Forms.Cssc.Abs.data.writes) := by
  wk_walk

theorem Forms.Cssc.Cnt.writes_ok :
    Forms.Cssc.Cnt.data.AllProgs (·.Writes Forms.Cssc.Cnt.data.writes) := by
  wk_walk

theorem Forms.Cssc.Ctz.writes_ok :
    Forms.Cssc.Ctz.data.AllProgs (·.Writes Forms.Cssc.Ctz.data.writes) := by
  wk_walk

theorem Forms.Cssc.Umax.writes_ok :
    Forms.Cssc.Umax.data.AllProgs (·.Writes Forms.Cssc.Umax.data.writes) := by
  wk_walk


theorem Forms.Divide.Udiv.writes_ok :
    Forms.Divide.Udiv.data.AllProgs (·.Writes Forms.Divide.Udiv.data.writes) := by
  wk_walk

theorem Forms.Divide.Sdiv.writes_ok :
    Forms.Divide.Sdiv.data.AllProgs (·.Writes Forms.Divide.Sdiv.data.writes) := by
  wk_walk


theorem Forms.Extract.Extr.writes_ok :
    Forms.Extract.Extr.data.AllProgs (·.Writes Forms.Extract.Extr.data.writes) := by
  wk_walk


theorem Forms.FlagManipulate.Cfinv.writes_ok :
    Forms.FlagManipulate.Cfinv.data.AllProgs (·.Writes Forms.FlagManipulate.Cfinv.data.writes) := by
  wk_walk

theorem Forms.FlagManipulate.Setf.writes_ok :
    Forms.FlagManipulate.Setf.data.AllProgs (·.Writes Forms.FlagManipulate.Setf.data.writes) := by
  wk_walk

theorem Forms.FlagManipulate.Xaflag.writes_ok :
    Forms.FlagManipulate.Xaflag.data.AllProgs
      (·.Writes Forms.FlagManipulate.Xaflag.data.writes) := by
  wk_walk

theorem Forms.FlagManipulate.Axflag.writes_ok :
    Forms.FlagManipulate.Axflag.data.AllProgs
      (·.Writes Forms.FlagManipulate.Axflag.data.writes) := by
  wk_walk

theorem Forms.FlagManipulate.Rmif.writes_ok :
    Forms.FlagManipulate.Rmif.data.AllProgs (·.Writes Forms.FlagManipulate.Rmif.data.writes) := by
  wk_walk


theorem Forms.IntegerPac.Pacga.writes_ok :
    Forms.IntegerPac.Pacga.data.AllProgs (·.Writes Forms.IntegerPac.Pacga.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Pacib.writes_ok :
    Forms.IntegerPac.Pacib.data.AllProgs (·.Writes Forms.IntegerPac.Pacib.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Xpac.writes_ok :
    Forms.IntegerPac.Xpac.data.AllProgs (·.Writes Forms.IntegerPac.Xpac.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Autia.writes_ok :
    Forms.IntegerPac.Autia.data.AllProgs (·.Writes Forms.IntegerPac.Autia.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Pacda.writes_ok :
    Forms.IntegerPac.Pacda.data.AllProgs (·.Writes Forms.IntegerPac.Pacda.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Autda.writes_ok :
    Forms.IntegerPac.Autda.data.AllProgs (·.Writes Forms.IntegerPac.Autda.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Autdb.writes_ok :
    Forms.IntegerPac.Autdb.data.AllProgs (·.Writes Forms.IntegerPac.Autdb.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Pacia.writes_ok :
    Forms.IntegerPac.Pacia.data.AllProgs (·.Writes Forms.IntegerPac.Pacia.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Pacdb.writes_ok :
    Forms.IntegerPac.Pacdb.data.AllProgs (·.Writes Forms.IntegerPac.Pacdb.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Autib.writes_ok :
    Forms.IntegerPac.Autib.data.AllProgs (·.Writes Forms.IntegerPac.Autib.data.writes) := by
  wk_walk


theorem Forms.LeadingCount.Clz.writes_ok :
    Forms.LeadingCount.Clz.data.AllProgs (·.Writes Forms.LeadingCount.Clz.data.writes) := by
  wk_walk

theorem Forms.LeadingCount.Cls.writes_ok :
    Forms.LeadingCount.Cls.data.AllProgs (·.Writes Forms.LeadingCount.Cls.data.writes) := by
  wk_walk


theorem Forms.LogicalImm.Eor.writes_ok :
    Forms.LogicalImm.Eor.data.AllProgs (·.Writes Forms.LogicalImm.Eor.data.writes) := by
  wk_walk

theorem Forms.LogicalImm.And.writes_ok :
    Forms.LogicalImm.And.data.AllProgs (·.Writes Forms.LogicalImm.And.data.writes) := by
  wk_walk

theorem Forms.LogicalImm.Orr.writes_ok :
    Forms.LogicalImm.Orr.data.AllProgs (·.Writes Forms.LogicalImm.Orr.data.writes) := by
  wk_walk

theorem Forms.LogicalImm.Ands.writes_ok :
    Forms.LogicalImm.Ands.data.AllProgs (·.Writes Forms.LogicalImm.Ands.data.writes) := by
  wk_walk


end
end IsaWitness.Forms.Impl
