/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.AddSubCarry.Table0
public import IsaWitness.Forms.Kit.Writes.CensusWalk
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

/-! Coalesced census write-footprint facts (`s3DataLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section
theorem Forms.AddSubCarry.Adcs.census_writes_ok :
    Forms.AddSubCarry.Adcs.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.AddSubCarry.Adc.census_writes_ok :
    Forms.AddSubCarry.Adc.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.AddSubCarry.Sbcs.census_writes_ok :
    Forms.AddSubCarry.Sbcs.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.AddSubCarry.Sbc.census_writes_ok :
    Forms.AddSubCarry.Sbc.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.AddSubExtend.Sub.census_writes_ok :
    Forms.AddSubExtend.Sub.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.AddSubExtend.Subs.census_writes_ok :
    Forms.AddSubExtend.Subs.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.AddSubExtend.Adds.census_writes_ok :
    Forms.AddSubExtend.Adds.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.AddSubExtend.Add.census_writes_ok :
    Forms.AddSubExtend.Add.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.AddSubImm.Sub.census_writes_ok :
    Forms.AddSubImm.Sub.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.AddSubImm.Add.census_writes_ok :
    Forms.AddSubImm.Add.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.AddSubImm.Adds.census_writes_ok :
    Forms.AddSubImm.Adds.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.AddSubImm.Subs.census_writes_ok :
    Forms.AddSubImm.Subs.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.AddSubShift.Add.census_writes_ok :
    Forms.AddSubShift.Add.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.AddSubShift.Adds.census_writes_ok :
    Forms.AddSubShift.Adds.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.AddSubShift.Sub.census_writes_ok :
    Forms.AddSubShift.Sub.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.AddSubShift.Subs.census_writes_ok :
    Forms.AddSubShift.Subs.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.AddressRelative.Adrp.census_writes_ok :
    Forms.AddressRelative.Adrp.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.AddressRelative.Adr.census_writes_ok :
    Forms.AddressRelative.Adr.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.Bitfield.Bfm.census_writes_ok :
    Forms.Bitfield.Bfm.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Bitfield.Sbfm.census_writes_ok :
    Forms.Bitfield.Sbfm.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Bitfield.Ubfm.census_writes_ok :
    Forms.Bitfield.Ubfm.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.Conditional.CcmpReg.census_writes_ok :
    Forms.Conditional.CcmpReg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Conditional.CcmnImm.census_writes_ok :
    Forms.Conditional.CcmnImm.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Conditional.Csinv.census_writes_ok :
    Forms.Conditional.Csinv.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Conditional.Csneg.census_writes_ok :
    Forms.Conditional.Csneg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Conditional.Csinc.census_writes_ok :
    Forms.Conditional.Csinc.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Conditional.Csel.census_writes_ok :
    Forms.Conditional.Csel.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Conditional.CcmpImm.census_writes_ok :
    Forms.Conditional.CcmpImm.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Conditional.CcmnReg.census_writes_ok :
    Forms.Conditional.CcmnReg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.Crc.Crc32c.census_writes_ok :
    Forms.Crc.Crc32c.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Crc.Crc32.census_writes_ok :
    Forms.Crc.Crc32.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.Cssc.Umin.census_writes_ok :
    Forms.Cssc.Umin.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Cssc.Smax.census_writes_ok :
    Forms.Cssc.Smax.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Cssc.Smin.census_writes_ok :
    Forms.Cssc.Smin.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Cssc.Abs.census_writes_ok :
    Forms.Cssc.Abs.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Cssc.Cnt.census_writes_ok :
    Forms.Cssc.Cnt.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Cssc.Ctz.census_writes_ok :
    Forms.Cssc.Ctz.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Cssc.Umax.census_writes_ok :
    Forms.Cssc.Umax.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.Divide.Udiv.census_writes_ok :
    Forms.Divide.Udiv.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.Divide.Sdiv.census_writes_ok :
    Forms.Divide.Sdiv.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.Extract.Extr.census_writes_ok :
    Forms.Extract.Extr.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.FlagManipulate.Cfinv.census_writes_ok :
    Forms.FlagManipulate.Cfinv.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.FlagManipulate.Setf.census_writes_ok :
    Forms.FlagManipulate.Setf.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.FlagManipulate.Xaflag.census_writes_ok :
    Forms.FlagManipulate.Xaflag.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.FlagManipulate.Axflag.census_writes_ok :
    Forms.FlagManipulate.Axflag.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.FlagManipulate.Rmif.census_writes_ok :
    Forms.FlagManipulate.Rmif.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.IntegerPac.Pacga.census_writes_ok :
    Forms.IntegerPac.Pacga.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.IntegerPac.Pacib.census_writes_ok :
    Forms.IntegerPac.Pacib.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.IntegerPac.Xpac.census_writes_ok :
    Forms.IntegerPac.Xpac.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.IntegerPac.Autia.census_writes_ok :
    Forms.IntegerPac.Autia.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.IntegerPac.Pacda.census_writes_ok :
    Forms.IntegerPac.Pacda.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.IntegerPac.Autda.census_writes_ok :
    Forms.IntegerPac.Autda.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.IntegerPac.Autdb.census_writes_ok :
    Forms.IntegerPac.Autdb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.IntegerPac.Pacia.census_writes_ok :
    Forms.IntegerPac.Pacia.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.IntegerPac.Pacdb.census_writes_ok :
    Forms.IntegerPac.Pacdb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.IntegerPac.Autib.census_writes_ok :
    Forms.IntegerPac.Autib.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.LeadingCount.Clz.census_writes_ok :
    Forms.LeadingCount.Clz.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LeadingCount.Cls.census_writes_ok :
    Forms.LeadingCount.Cls.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.LogicalImm.Eor.census_writes_ok :
    Forms.LogicalImm.Eor.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LogicalImm.And.census_writes_ok :
    Forms.LogicalImm.And.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LogicalImm.Orr.census_writes_ok :
    Forms.LogicalImm.Orr.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LogicalImm.Ands.census_writes_ok :
    Forms.LogicalImm.Ands.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


end
end IsaWitness.Forms.Impl
