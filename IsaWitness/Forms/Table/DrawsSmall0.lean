module
public import IsaWitness.Forms.AddSubCarry.Table0
public import IsaWitness.Forms.Kit.Draws.Table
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

/-! Coalesced Draws facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.AddSubCarry.Adcs.drawsSafe_ok :
    Forms.AddSubCarry.Adcs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubCarry.Adc.drawsSafe_ok :
    Forms.AddSubCarry.Adc.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubCarry.Sbcs.drawsSafe_ok :
    Forms.AddSubCarry.Sbcs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubCarry.Sbc.drawsSafe_ok :
    Forms.AddSubCarry.Sbc.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubExtend.Sub.drawsSafe_ok :
    Forms.AddSubExtend.Sub.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubExtend.Subs.drawsSafe_ok :
    Forms.AddSubExtend.Subs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubExtend.Adds.drawsSafe_ok :
    Forms.AddSubExtend.Adds.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubExtend.Add.drawsSafe_ok :
    Forms.AddSubExtend.Add.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubImm.Sub.drawsSafe_ok :
    Forms.AddSubImm.Sub.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubImm.Add.drawsSafe_ok :
    Forms.AddSubImm.Add.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubImm.Adds.drawsSafe_ok :
    Forms.AddSubImm.Adds.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubImm.Subs.drawsSafe_ok :
    Forms.AddSubImm.Subs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubShift.Add.drawsSafe_ok :
    Forms.AddSubShift.Add.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubShift.Adds.drawsSafe_ok :
    Forms.AddSubShift.Adds.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubShift.Sub.drawsSafe_ok :
    Forms.AddSubShift.Sub.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubShift.Subs.drawsSafe_ok :
    Forms.AddSubShift.Subs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddressRelative.Adrp.drawsSafe_ok :
    Forms.AddressRelative.Adrp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddressRelative.Adr.drawsSafe_ok :
    Forms.AddressRelative.Adr.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Bitfield.Bfm.drawsSafe_ok :
    Forms.Bitfield.Bfm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Bitfield.Sbfm.drawsSafe_ok :
    Forms.Bitfield.Sbfm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Bitfield.Ubfm.drawsSafe_ok :
    Forms.Bitfield.Ubfm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Conditional.CcmpReg.drawsSafe_ok :
    Forms.Conditional.CcmpReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Conditional.CcmnImm.drawsSafe_ok :
    Forms.Conditional.CcmnImm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Conditional.Csinv.drawsSafe_ok :
    Forms.Conditional.Csinv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Conditional.Csneg.drawsSafe_ok :
    Forms.Conditional.Csneg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Conditional.Csinc.drawsSafe_ok :
    Forms.Conditional.Csinc.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Conditional.Csel.drawsSafe_ok :
    Forms.Conditional.Csel.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Conditional.CcmpImm.drawsSafe_ok :
    Forms.Conditional.CcmpImm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Conditional.CcmnReg.drawsSafe_ok :
    Forms.Conditional.CcmnReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crc.Crc32c.drawsSafe_ok :
    Forms.Crc.Crc32c.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crc.Crc32.drawsSafe_ok :
    Forms.Crc.Crc32.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Cssc.Umin.drawsSafe_ok :
    Forms.Cssc.Umin.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Cssc.Smax.drawsSafe_ok :
    Forms.Cssc.Smax.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Cssc.Smin.drawsSafe_ok :
    Forms.Cssc.Smin.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Cssc.Abs.drawsSafe_ok :
    Forms.Cssc.Abs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Cssc.Cnt.drawsSafe_ok :
    Forms.Cssc.Cnt.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Cssc.Ctz.drawsSafe_ok :
    Forms.Cssc.Ctz.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Cssc.Umax.drawsSafe_ok :
    Forms.Cssc.Umax.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Divide.Udiv.drawsSafe_ok :
    Forms.Divide.Udiv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Divide.Sdiv.drawsSafe_ok :
    Forms.Divide.Sdiv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Extract.Extr.drawsSafe_ok :
    Forms.Extract.Extr.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.FlagManipulate.Cfinv.drawsSafe_ok :
    Forms.FlagManipulate.Cfinv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.FlagManipulate.Setf.drawsSafe_ok :
    Forms.FlagManipulate.Setf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.FlagManipulate.Xaflag.drawsSafe_ok :
    Forms.FlagManipulate.Xaflag.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.FlagManipulate.Axflag.drawsSafe_ok :
    Forms.FlagManipulate.Axflag.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.FlagManipulate.Rmif.drawsSafe_ok :
    Forms.FlagManipulate.Rmif.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Pacga.drawsSafe_ok :
    Forms.IntegerPac.Pacga.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Pacib.drawsSafe_ok :
    Forms.IntegerPac.Pacib.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Xpac.drawsSafe_ok :
    Forms.IntegerPac.Xpac.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Autia.drawsSafe_ok :
    Forms.IntegerPac.Autia.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Pacda.drawsSafe_ok :
    Forms.IntegerPac.Pacda.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Autda.drawsSafe_ok :
    Forms.IntegerPac.Autda.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Autdb.drawsSafe_ok :
    Forms.IntegerPac.Autdb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Pacia.drawsSafe_ok :
    Forms.IntegerPac.Pacia.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Pacdb.drawsSafe_ok :
    Forms.IntegerPac.Pacdb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Autib.drawsSafe_ok :
    Forms.IntegerPac.Autib.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LeadingCount.Clz.drawsSafe_ok :
    Forms.LeadingCount.Clz.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LeadingCount.Cls.drawsSafe_ok :
    Forms.LeadingCount.Cls.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalImm.Eor.drawsSafe_ok :
    Forms.LogicalImm.Eor.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalImm.And.drawsSafe_ok :
    Forms.LogicalImm.And.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalImm.Orr.drawsSafe_ok :
    Forms.LogicalImm.Orr.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalImm.Ands.drawsSafe_ok :
    Forms.LogicalImm.Ands.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
