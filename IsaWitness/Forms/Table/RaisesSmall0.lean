module
public import IsaWitness.Forms.AddSubCarry.Table0
public import IsaWitness.Forms.Kit.Raises.Table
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

/-! Coalesced Raises facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.AddSubCarry.Adcs.raiseKinds_ok :
    Forms.AddSubCarry.Adcs.data.AllProgs
      (·.Raises Forms.AddSubCarry.Adcs.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubCarry.Adcs.raises_ok :
    Forms.AddSubCarry.Adcs.data.raises = false →
      Forms.AddSubCarry.Adcs.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddSubCarry.Adc.raiseKinds_ok :
    Forms.AddSubCarry.Adc.data.AllProgs
      (·.Raises Forms.AddSubCarry.Adc.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubCarry.Adc.raises_ok :
    Forms.AddSubCarry.Adc.data.raises = false →
      Forms.AddSubCarry.Adc.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddSubCarry.Sbcs.raiseKinds_ok :
    Forms.AddSubCarry.Sbcs.data.AllProgs
      (·.Raises Forms.AddSubCarry.Sbcs.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubCarry.Sbcs.raises_ok :
    Forms.AddSubCarry.Sbcs.data.raises = false →
      Forms.AddSubCarry.Sbcs.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddSubCarry.Sbc.raiseKinds_ok :
    Forms.AddSubCarry.Sbc.data.AllProgs
      (·.Raises Forms.AddSubCarry.Sbc.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubCarry.Sbc.raises_ok :
    Forms.AddSubCarry.Sbc.data.raises = false →
      Forms.AddSubCarry.Sbc.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddSubExtend.Sub.raiseKinds_ok :
    Forms.AddSubExtend.Sub.data.AllProgs
      (·.Raises Forms.AddSubExtend.Sub.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubExtend.Subs.raiseKinds_ok :
    Forms.AddSubExtend.Subs.data.AllProgs
      (·.Raises Forms.AddSubExtend.Subs.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubExtend.Adds.raiseKinds_ok :
    Forms.AddSubExtend.Adds.data.AllProgs
      (·.Raises Forms.AddSubExtend.Adds.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubExtend.Add.raiseKinds_ok :
    Forms.AddSubExtend.Add.data.AllProgs
      (·.Raises Forms.AddSubExtend.Add.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubImm.Sub.raiseKinds_ok :
    Forms.AddSubImm.Sub.data.AllProgs
      (·.Raises Forms.AddSubImm.Sub.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubImm.Sub.raises_ok :
    Forms.AddSubImm.Sub.data.raises = false →
      Forms.AddSubImm.Sub.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddSubImm.Add.raiseKinds_ok :
    Forms.AddSubImm.Add.data.AllProgs
      (·.Raises Forms.AddSubImm.Add.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubImm.Add.raises_ok :
    Forms.AddSubImm.Add.data.raises = false →
      Forms.AddSubImm.Add.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddSubImm.Adds.raiseKinds_ok :
    Forms.AddSubImm.Adds.data.AllProgs
      (·.Raises Forms.AddSubImm.Adds.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubImm.Adds.raises_ok :
    Forms.AddSubImm.Adds.data.raises = false →
      Forms.AddSubImm.Adds.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddSubImm.Subs.raiseKinds_ok :
    Forms.AddSubImm.Subs.data.AllProgs
      (·.Raises Forms.AddSubImm.Subs.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubImm.Subs.raises_ok :
    Forms.AddSubImm.Subs.data.raises = false →
      Forms.AddSubImm.Subs.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddSubShift.Add.raiseKinds_ok :
    Forms.AddSubShift.Add.data.AllProgs
      (·.Raises Forms.AddSubShift.Add.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubShift.Adds.raiseKinds_ok :
    Forms.AddSubShift.Adds.data.AllProgs
      (·.Raises Forms.AddSubShift.Adds.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubShift.Sub.raiseKinds_ok :
    Forms.AddSubShift.Sub.data.AllProgs
      (·.Raises Forms.AddSubShift.Sub.data.raiseKinds) := by
  rk_walk

theorem Forms.AddSubShift.Subs.raiseKinds_ok :
    Forms.AddSubShift.Subs.data.AllProgs
      (·.Raises Forms.AddSubShift.Subs.data.raiseKinds) := by
  rk_walk

theorem Forms.AddressRelative.Adrp.raiseKinds_ok :
    Forms.AddressRelative.Adrp.data.AllProgs
      (·.Raises Forms.AddressRelative.Adrp.data.raiseKinds) := by
  rk_walk

theorem Forms.AddressRelative.Adrp.raises_ok :
    Forms.AddressRelative.Adrp.data.raises = false →
      Forms.AddressRelative.Adrp.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.AddressRelative.Adr.raiseKinds_ok :
    Forms.AddressRelative.Adr.data.AllProgs
      (·.Raises Forms.AddressRelative.Adr.data.raiseKinds) := by
  rk_walk

theorem Forms.AddressRelative.Adr.raises_ok :
    Forms.AddressRelative.Adr.data.raises = false →
      Forms.AddressRelative.Adr.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Bitfield.Bfm.raiseKinds_ok :
    Forms.Bitfield.Bfm.data.AllProgs
      (·.Raises Forms.Bitfield.Bfm.data.raiseKinds) := by
  rk_walk

theorem Forms.Bitfield.Sbfm.raiseKinds_ok :
    Forms.Bitfield.Sbfm.data.AllProgs
      (·.Raises Forms.Bitfield.Sbfm.data.raiseKinds) := by
  rk_walk

theorem Forms.Bitfield.Ubfm.raiseKinds_ok :
    Forms.Bitfield.Ubfm.data.AllProgs
      (·.Raises Forms.Bitfield.Ubfm.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.CcmpReg.raiseKinds_ok :
    Forms.Conditional.CcmpReg.data.AllProgs
      (·.Raises Forms.Conditional.CcmpReg.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.CcmpReg.raises_ok :
    Forms.Conditional.CcmpReg.data.raises = false →
      Forms.Conditional.CcmpReg.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Conditional.CcmnImm.raiseKinds_ok :
    Forms.Conditional.CcmnImm.data.AllProgs
      (·.Raises Forms.Conditional.CcmnImm.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.CcmnImm.raises_ok :
    Forms.Conditional.CcmnImm.data.raises = false →
      Forms.Conditional.CcmnImm.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Conditional.Csinv.raiseKinds_ok :
    Forms.Conditional.Csinv.data.AllProgs
      (·.Raises Forms.Conditional.Csinv.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.Csinv.raises_ok :
    Forms.Conditional.Csinv.data.raises = false →
      Forms.Conditional.Csinv.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Conditional.Csneg.raiseKinds_ok :
    Forms.Conditional.Csneg.data.AllProgs
      (·.Raises Forms.Conditional.Csneg.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.Csneg.raises_ok :
    Forms.Conditional.Csneg.data.raises = false →
      Forms.Conditional.Csneg.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Conditional.Csinc.raiseKinds_ok :
    Forms.Conditional.Csinc.data.AllProgs
      (·.Raises Forms.Conditional.Csinc.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.Csinc.raises_ok :
    Forms.Conditional.Csinc.data.raises = false →
      Forms.Conditional.Csinc.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Conditional.Csel.raiseKinds_ok :
    Forms.Conditional.Csel.data.AllProgs
      (·.Raises Forms.Conditional.Csel.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.Csel.raises_ok :
    Forms.Conditional.Csel.data.raises = false →
      Forms.Conditional.Csel.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Conditional.CcmpImm.raiseKinds_ok :
    Forms.Conditional.CcmpImm.data.AllProgs
      (·.Raises Forms.Conditional.CcmpImm.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.CcmpImm.raises_ok :
    Forms.Conditional.CcmpImm.data.raises = false →
      Forms.Conditional.CcmpImm.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Conditional.CcmnReg.raiseKinds_ok :
    Forms.Conditional.CcmnReg.data.AllProgs
      (·.Raises Forms.Conditional.CcmnReg.data.raiseKinds) := by
  rk_walk

theorem Forms.Conditional.CcmnReg.raises_ok :
    Forms.Conditional.CcmnReg.data.raises = false →
      Forms.Conditional.CcmnReg.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Crc.Crc32c.raiseKinds_ok :
    Forms.Crc.Crc32c.data.AllProgs
      (·.Raises Forms.Crc.Crc32c.data.raiseKinds) := by
  rk_walk

theorem Forms.Crc.Crc32.raiseKinds_ok :
    Forms.Crc.Crc32.data.AllProgs
      (·.Raises Forms.Crc.Crc32.data.raiseKinds) := by
  rk_walk

theorem Forms.Cssc.Umin.raiseKinds_ok :
    Forms.Cssc.Umin.data.AllProgs
      (·.Raises Forms.Cssc.Umin.data.raiseKinds) := by
  rk_walk

theorem Forms.Cssc.Smax.raiseKinds_ok :
    Forms.Cssc.Smax.data.AllProgs
      (·.Raises Forms.Cssc.Smax.data.raiseKinds) := by
  rk_walk

theorem Forms.Cssc.Smin.raiseKinds_ok :
    Forms.Cssc.Smin.data.AllProgs
      (·.Raises Forms.Cssc.Smin.data.raiseKinds) := by
  rk_walk

theorem Forms.Cssc.Abs.raiseKinds_ok :
    Forms.Cssc.Abs.data.AllProgs
      (·.Raises Forms.Cssc.Abs.data.raiseKinds) := by
  rk_walk

theorem Forms.Cssc.Cnt.raiseKinds_ok :
    Forms.Cssc.Cnt.data.AllProgs
      (·.Raises Forms.Cssc.Cnt.data.raiseKinds) := by
  rk_walk

theorem Forms.Cssc.Ctz.raiseKinds_ok :
    Forms.Cssc.Ctz.data.AllProgs
      (·.Raises Forms.Cssc.Ctz.data.raiseKinds) := by
  rk_walk

theorem Forms.Cssc.Umax.raiseKinds_ok :
    Forms.Cssc.Umax.data.AllProgs
      (·.Raises Forms.Cssc.Umax.data.raiseKinds) := by
  rk_walk

theorem Forms.Divide.Udiv.raiseKinds_ok :
    Forms.Divide.Udiv.data.AllProgs
      (·.Raises Forms.Divide.Udiv.data.raiseKinds) := by
  rk_walk

theorem Forms.Divide.Udiv.raises_ok :
    Forms.Divide.Udiv.data.raises = false →
      Forms.Divide.Udiv.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Divide.Sdiv.raiseKinds_ok :
    Forms.Divide.Sdiv.data.AllProgs
      (·.Raises Forms.Divide.Sdiv.data.raiseKinds) := by
  rk_walk

theorem Forms.Divide.Sdiv.raises_ok :
    Forms.Divide.Sdiv.data.raises = false →
      Forms.Divide.Sdiv.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Extract.Extr.raiseKinds_ok :
    Forms.Extract.Extr.data.AllProgs
      (·.Raises Forms.Extract.Extr.data.raiseKinds) := by
  rk_walk

theorem Forms.FlagManipulate.Cfinv.raiseKinds_ok :
    Forms.FlagManipulate.Cfinv.data.AllProgs
      (·.Raises Forms.FlagManipulate.Cfinv.data.raiseKinds) := by
  rk_walk

theorem Forms.FlagManipulate.Setf.raiseKinds_ok :
    Forms.FlagManipulate.Setf.data.AllProgs
      (·.Raises Forms.FlagManipulate.Setf.data.raiseKinds) := by
  rk_walk

theorem Forms.FlagManipulate.Xaflag.raiseKinds_ok :
    Forms.FlagManipulate.Xaflag.data.AllProgs
      (·.Raises Forms.FlagManipulate.Xaflag.data.raiseKinds) := by
  rk_walk

theorem Forms.FlagManipulate.Axflag.raiseKinds_ok :
    Forms.FlagManipulate.Axflag.data.AllProgs
      (·.Raises Forms.FlagManipulate.Axflag.data.raiseKinds) := by
  rk_walk

theorem Forms.FlagManipulate.Rmif.raiseKinds_ok :
    Forms.FlagManipulate.Rmif.data.AllProgs
      (·.Raises Forms.FlagManipulate.Rmif.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Pacga.raiseKinds_ok :
    Forms.IntegerPac.Pacga.data.AllProgs
      (·.Raises Forms.IntegerPac.Pacga.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Pacib.raiseKinds_ok :
    Forms.IntegerPac.Pacib.data.AllProgs
      (·.Raises Forms.IntegerPac.Pacib.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Xpac.raiseKinds_ok :
    Forms.IntegerPac.Xpac.data.AllProgs
      (·.Raises Forms.IntegerPac.Xpac.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Autia.raiseKinds_ok :
    Forms.IntegerPac.Autia.data.AllProgs
      (·.Raises Forms.IntegerPac.Autia.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Pacda.raiseKinds_ok :
    Forms.IntegerPac.Pacda.data.AllProgs
      (·.Raises Forms.IntegerPac.Pacda.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Autda.raiseKinds_ok :
    Forms.IntegerPac.Autda.data.AllProgs
      (·.Raises Forms.IntegerPac.Autda.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Autdb.raiseKinds_ok :
    Forms.IntegerPac.Autdb.data.AllProgs
      (·.Raises Forms.IntegerPac.Autdb.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Pacia.raiseKinds_ok :
    Forms.IntegerPac.Pacia.data.AllProgs
      (·.Raises Forms.IntegerPac.Pacia.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Pacdb.raiseKinds_ok :
    Forms.IntegerPac.Pacdb.data.AllProgs
      (·.Raises Forms.IntegerPac.Pacdb.data.raiseKinds) := by
  rk_walk

theorem Forms.IntegerPac.Autib.raiseKinds_ok :
    Forms.IntegerPac.Autib.data.AllProgs
      (·.Raises Forms.IntegerPac.Autib.data.raiseKinds) := by
  rk_walk

theorem Forms.LeadingCount.Clz.raiseKinds_ok :
    Forms.LeadingCount.Clz.data.AllProgs
      (·.Raises Forms.LeadingCount.Clz.data.raiseKinds) := by
  rk_walk

theorem Forms.LeadingCount.Clz.raises_ok :
    Forms.LeadingCount.Clz.data.raises = false →
      Forms.LeadingCount.Clz.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LeadingCount.Cls.raiseKinds_ok :
    Forms.LeadingCount.Cls.data.AllProgs
      (·.Raises Forms.LeadingCount.Cls.data.raiseKinds) := by
  rk_walk

theorem Forms.LeadingCount.Cls.raises_ok :
    Forms.LeadingCount.Cls.data.raises = false →
      Forms.LeadingCount.Cls.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LogicalImm.Eor.raiseKinds_ok :
    Forms.LogicalImm.Eor.data.AllProgs
      (·.Raises Forms.LogicalImm.Eor.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalImm.And.raiseKinds_ok :
    Forms.LogicalImm.And.data.AllProgs
      (·.Raises Forms.LogicalImm.And.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalImm.Orr.raiseKinds_ok :
    Forms.LogicalImm.Orr.data.AllProgs
      (·.Raises Forms.LogicalImm.Orr.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalImm.Ands.raiseKinds_ok :
    Forms.LogicalImm.Ands.data.AllProgs
      (·.Raises Forms.LogicalImm.Ands.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
