module
public import IsaWitness.Forms.AddSubCarry.Table0
public import IsaWitness.Forms.Kit.Calls.Table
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

/-! Coalesced Calls facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.AddSubCarry.Adcs.calls_ok :
    Forms.AddSubCarry.Adcs.data.AllProgs (·.Calls Forms.AddSubCarry.Adcs.data.calls) := by
  ck_walk

theorem Forms.AddSubCarry.Adc.calls_ok :
    Forms.AddSubCarry.Adc.data.AllProgs (·.Calls Forms.AddSubCarry.Adc.data.calls) := by
  ck_walk

theorem Forms.AddSubCarry.Sbcs.calls_ok :
    Forms.AddSubCarry.Sbcs.data.AllProgs (·.Calls Forms.AddSubCarry.Sbcs.data.calls) := by
  ck_walk

theorem Forms.AddSubCarry.Sbc.calls_ok :
    Forms.AddSubCarry.Sbc.data.AllProgs (·.Calls Forms.AddSubCarry.Sbc.data.calls) := by
  ck_walk

theorem Forms.AddSubExtend.Sub.calls_ok :
    Forms.AddSubExtend.Sub.data.AllProgs (·.Calls Forms.AddSubExtend.Sub.data.calls) := by
  ck_walk

theorem Forms.AddSubExtend.Subs.calls_ok :
    Forms.AddSubExtend.Subs.data.AllProgs (·.Calls Forms.AddSubExtend.Subs.data.calls) := by
  ck_walk

theorem Forms.AddSubExtend.Adds.calls_ok :
    Forms.AddSubExtend.Adds.data.AllProgs (·.Calls Forms.AddSubExtend.Adds.data.calls) := by
  ck_walk

theorem Forms.AddSubExtend.Add.calls_ok :
    Forms.AddSubExtend.Add.data.AllProgs (·.Calls Forms.AddSubExtend.Add.data.calls) := by
  ck_walk

theorem Forms.AddSubImm.Sub.calls_ok :
    Forms.AddSubImm.Sub.data.AllProgs (·.Calls Forms.AddSubImm.Sub.data.calls) := by
  ck_walk

theorem Forms.AddSubImm.Add.calls_ok :
    Forms.AddSubImm.Add.data.AllProgs (·.Calls Forms.AddSubImm.Add.data.calls) := by
  ck_walk

theorem Forms.AddSubImm.Adds.calls_ok :
    Forms.AddSubImm.Adds.data.AllProgs (·.Calls Forms.AddSubImm.Adds.data.calls) := by
  ck_walk

theorem Forms.AddSubImm.Subs.calls_ok :
    Forms.AddSubImm.Subs.data.AllProgs (·.Calls Forms.AddSubImm.Subs.data.calls) := by
  ck_walk

theorem Forms.AddSubShift.Add.calls_ok :
    Forms.AddSubShift.Add.data.AllProgs (·.Calls Forms.AddSubShift.Add.data.calls) := by
  ck_walk

theorem Forms.AddSubShift.Adds.calls_ok :
    Forms.AddSubShift.Adds.data.AllProgs (·.Calls Forms.AddSubShift.Adds.data.calls) := by
  ck_walk

theorem Forms.AddSubShift.Sub.calls_ok :
    Forms.AddSubShift.Sub.data.AllProgs (·.Calls Forms.AddSubShift.Sub.data.calls) := by
  ck_walk

theorem Forms.AddSubShift.Subs.calls_ok :
    Forms.AddSubShift.Subs.data.AllProgs (·.Calls Forms.AddSubShift.Subs.data.calls) := by
  ck_walk

theorem Forms.AddressRelative.Adrp.calls_ok :
    Forms.AddressRelative.Adrp.data.AllProgs (·.Calls Forms.AddressRelative.Adrp.data.calls) := by
  ck_walk

theorem Forms.AddressRelative.Adr.calls_ok :
    Forms.AddressRelative.Adr.data.AllProgs (·.Calls Forms.AddressRelative.Adr.data.calls) := by
  ck_walk

theorem Forms.Bitfield.Bfm.calls_ok :
    Forms.Bitfield.Bfm.data.AllProgs (·.Calls Forms.Bitfield.Bfm.data.calls) := by
  ck_walk

theorem Forms.Bitfield.Sbfm.calls_ok :
    Forms.Bitfield.Sbfm.data.AllProgs (·.Calls Forms.Bitfield.Sbfm.data.calls) := by
  ck_walk

theorem Forms.Bitfield.Ubfm.calls_ok :
    Forms.Bitfield.Ubfm.data.AllProgs (·.Calls Forms.Bitfield.Ubfm.data.calls) := by
  ck_walk

theorem Forms.Conditional.CcmpReg.calls_ok :
    Forms.Conditional.CcmpReg.data.AllProgs (·.Calls Forms.Conditional.CcmpReg.data.calls) := by
  ck_walk

theorem Forms.Conditional.CcmnImm.calls_ok :
    Forms.Conditional.CcmnImm.data.AllProgs (·.Calls Forms.Conditional.CcmnImm.data.calls) := by
  ck_walk

theorem Forms.Conditional.Csinv.calls_ok :
    Forms.Conditional.Csinv.data.AllProgs (·.Calls Forms.Conditional.Csinv.data.calls) := by
  ck_walk

theorem Forms.Conditional.Csneg.calls_ok :
    Forms.Conditional.Csneg.data.AllProgs (·.Calls Forms.Conditional.Csneg.data.calls) := by
  ck_walk

theorem Forms.Conditional.Csinc.calls_ok :
    Forms.Conditional.Csinc.data.AllProgs (·.Calls Forms.Conditional.Csinc.data.calls) := by
  ck_walk

theorem Forms.Conditional.Csel.calls_ok :
    Forms.Conditional.Csel.data.AllProgs (·.Calls Forms.Conditional.Csel.data.calls) := by
  ck_walk

theorem Forms.Conditional.CcmpImm.calls_ok :
    Forms.Conditional.CcmpImm.data.AllProgs (·.Calls Forms.Conditional.CcmpImm.data.calls) := by
  ck_walk

theorem Forms.Conditional.CcmnReg.calls_ok :
    Forms.Conditional.CcmnReg.data.AllProgs (·.Calls Forms.Conditional.CcmnReg.data.calls) := by
  ck_walk

theorem Forms.Crc.Crc32c.calls_ok :
    Forms.Crc.Crc32c.data.AllProgs (·.Calls Forms.Crc.Crc32c.data.calls) := by
  ck_walk

theorem Forms.Crc.Crc32.calls_ok :
    Forms.Crc.Crc32.data.AllProgs (·.Calls Forms.Crc.Crc32.data.calls) := by
  ck_walk

theorem Forms.Cssc.Umin.calls_ok :
    Forms.Cssc.Umin.data.AllProgs (·.Calls Forms.Cssc.Umin.data.calls) := by
  ck_walk

theorem Forms.Cssc.Smax.calls_ok :
    Forms.Cssc.Smax.data.AllProgs (·.Calls Forms.Cssc.Smax.data.calls) := by
  ck_walk

theorem Forms.Cssc.Smin.calls_ok :
    Forms.Cssc.Smin.data.AllProgs (·.Calls Forms.Cssc.Smin.data.calls) := by
  ck_walk

theorem Forms.Cssc.Abs.calls_ok :
    Forms.Cssc.Abs.data.AllProgs (·.Calls Forms.Cssc.Abs.data.calls) := by
  ck_walk

theorem Forms.Cssc.Cnt.calls_ok :
    Forms.Cssc.Cnt.data.AllProgs (·.Calls Forms.Cssc.Cnt.data.calls) := by
  ck_walk

theorem Forms.Cssc.Ctz.calls_ok :
    Forms.Cssc.Ctz.data.AllProgs (·.Calls Forms.Cssc.Ctz.data.calls) := by
  ck_walk

theorem Forms.Cssc.Umax.calls_ok :
    Forms.Cssc.Umax.data.AllProgs (·.Calls Forms.Cssc.Umax.data.calls) := by
  ck_walk

theorem Forms.Divide.Udiv.calls_ok :
    Forms.Divide.Udiv.data.AllProgs (·.Calls Forms.Divide.Udiv.data.calls) := by
  ck_walk

theorem Forms.Divide.Sdiv.calls_ok :
    Forms.Divide.Sdiv.data.AllProgs (·.Calls Forms.Divide.Sdiv.data.calls) := by
  ck_walk

theorem Forms.Extract.Extr.calls_ok :
    Forms.Extract.Extr.data.AllProgs (·.Calls Forms.Extract.Extr.data.calls) := by
  ck_walk

theorem Forms.FlagManipulate.Cfinv.calls_ok :
    Forms.FlagManipulate.Cfinv.data.AllProgs (·.Calls Forms.FlagManipulate.Cfinv.data.calls) := by
  ck_walk

theorem Forms.FlagManipulate.Setf.calls_ok :
    Forms.FlagManipulate.Setf.data.AllProgs (·.Calls Forms.FlagManipulate.Setf.data.calls) := by
  ck_walk

theorem Forms.FlagManipulate.Xaflag.calls_ok :
    Forms.FlagManipulate.Xaflag.data.AllProgs (·.Calls Forms.FlagManipulate.Xaflag.data.calls) := by
  ck_walk

theorem Forms.FlagManipulate.Axflag.calls_ok :
    Forms.FlagManipulate.Axflag.data.AllProgs (·.Calls Forms.FlagManipulate.Axflag.data.calls) := by
  ck_walk

theorem Forms.FlagManipulate.Rmif.calls_ok :
    Forms.FlagManipulate.Rmif.data.AllProgs (·.Calls Forms.FlagManipulate.Rmif.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Pacga.calls_ok :
    Forms.IntegerPac.Pacga.data.AllProgs (·.Calls Forms.IntegerPac.Pacga.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Pacib.calls_ok :
    Forms.IntegerPac.Pacib.data.AllProgs (·.Calls Forms.IntegerPac.Pacib.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Xpac.calls_ok :
    Forms.IntegerPac.Xpac.data.AllProgs (·.Calls Forms.IntegerPac.Xpac.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Autia.calls_ok :
    Forms.IntegerPac.Autia.data.AllProgs (·.Calls Forms.IntegerPac.Autia.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Pacda.calls_ok :
    Forms.IntegerPac.Pacda.data.AllProgs (·.Calls Forms.IntegerPac.Pacda.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Autda.calls_ok :
    Forms.IntegerPac.Autda.data.AllProgs (·.Calls Forms.IntegerPac.Autda.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Autdb.calls_ok :
    Forms.IntegerPac.Autdb.data.AllProgs (·.Calls Forms.IntegerPac.Autdb.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Pacia.calls_ok :
    Forms.IntegerPac.Pacia.data.AllProgs (·.Calls Forms.IntegerPac.Pacia.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Pacdb.calls_ok :
    Forms.IntegerPac.Pacdb.data.AllProgs (·.Calls Forms.IntegerPac.Pacdb.data.calls) := by
  ck_walk

theorem Forms.IntegerPac.Autib.calls_ok :
    Forms.IntegerPac.Autib.data.AllProgs (·.Calls Forms.IntegerPac.Autib.data.calls) := by
  ck_walk

theorem Forms.LeadingCount.Clz.calls_ok :
    Forms.LeadingCount.Clz.data.AllProgs (·.Calls Forms.LeadingCount.Clz.data.calls) := by
  ck_walk

theorem Forms.LeadingCount.Cls.calls_ok :
    Forms.LeadingCount.Cls.data.AllProgs (·.Calls Forms.LeadingCount.Cls.data.calls) := by
  ck_walk

theorem Forms.LogicalImm.Eor.calls_ok :
    Forms.LogicalImm.Eor.data.AllProgs (·.Calls Forms.LogicalImm.Eor.data.calls) := by
  ck_walk

theorem Forms.LogicalImm.And.calls_ok :
    Forms.LogicalImm.And.data.AllProgs (·.Calls Forms.LogicalImm.And.data.calls) := by
  ck_walk

theorem Forms.LogicalImm.Orr.calls_ok :
    Forms.LogicalImm.Orr.data.AllProgs (·.Calls Forms.LogicalImm.Orr.data.calls) := by
  ck_walk

theorem Forms.LogicalImm.Ands.calls_ok :
    Forms.LogicalImm.Ands.data.AllProgs (·.Calls Forms.LogicalImm.Ands.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
