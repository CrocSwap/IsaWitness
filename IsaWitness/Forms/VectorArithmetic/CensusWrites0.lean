/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Writes.CensusWalk
public import IsaWitness.Forms.VectorArithmetic.Table1

/-! Coalesced census write-footprint facts (`s3DataLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section
theorem Forms.VectorArithmetic.UsdotElement.census_writes_ok :
    Forms.VectorArithmetic.UsdotElement.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqshrnVector.census_writes_ok :
    Forms.VectorArithmetic.SqshrnVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Ushl.census_writes_ok :
    Forms.VectorArithmetic.Ushl.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrdmlahElementVector.census_writes_ok :
    Forms.VectorArithmetic.SqrdmlahElementVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqshlScalar.census_writes_ok :
    Forms.VectorArithmetic.UqshlScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SshrVector.census_writes_ok :
    Forms.VectorArithmetic.SshrVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UabdVector.census_writes_ok :
    Forms.VectorArithmetic.UabdVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrdmulhElementVector.census_writes_ok :
    Forms.VectorArithmetic.SqrdmulhElementVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqshluImmediateScalar.census_writes_ok :
    Forms.VectorArithmetic.SqshluImmediateScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrshrnVector.census_writes_ok :
    Forms.VectorArithmetic.SqrshrnVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Saddl.census_writes_ok :
    Forms.VectorArithmetic.Saddl.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Ssubw.census_writes_ok :
    Forms.VectorArithmetic.Ssubw.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.UmlslElement.census_writes_ok :
    Forms.VectorArithmetic.UmlslElement.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Uadalp.census_writes_ok :
    Forms.VectorArithmetic.Uadalp.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.MlsElement.census_writes_ok :
    Forms.VectorArithmetic.MlsElement.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SubScalar.census_writes_ok :
    Forms.VectorArithmetic.SubScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SminVector.census_writes_ok :
    Forms.VectorArithmetic.SminVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UshrScalar.census_writes_ok :
    Forms.VectorArithmetic.UshrScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Umaxv.census_writes_ok :
    Forms.VectorArithmetic.Umaxv.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqxtnScalar.census_writes_ok :
    Forms.VectorArithmetic.UqxtnScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Ummla.census_writes_ok :
    Forms.VectorArithmetic.Ummla.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Clz.census_writes_ok :
    Forms.VectorArithmetic.Clz.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Sadalp.census_writes_ok :
    Forms.VectorArithmetic.Sadalp.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SdotElement.census_writes_ok :
    Forms.VectorArithmetic.SdotElement.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.SliVector.census_writes_ok :
    Forms.VectorArithmetic.SliVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Subhn.census_writes_ok :
    Forms.VectorArithmetic.Subhn.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SabdVector.census_writes_ok :
    Forms.VectorArithmetic.SabdVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UminVector.census_writes_ok :
    Forms.VectorArithmetic.UminVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Shrn.census_writes_ok :
    Forms.VectorArithmetic.Shrn.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SmaxVector.census_writes_ok :
    Forms.VectorArithmetic.SmaxVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrdmlahVector.census_writes_ok :
    Forms.VectorArithmetic.SqrdmlahVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqabsVector.census_writes_ok :
    Forms.VectorArithmetic.SqabsVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SmlalElement.census_writes_ok :
    Forms.VectorArithmetic.SmlalElement.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrdmulhScalar.census_writes_ok :
    Forms.VectorArithmetic.SqrdmulhScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UabdlVector.census_writes_ok :
    Forms.VectorArithmetic.UabdlVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqdmulhVector.census_writes_ok :
    Forms.VectorArithmetic.SqdmulhVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.AddpVector.census_writes_ok :
    Forms.VectorArithmetic.AddpVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UabaVector.census_writes_ok :
    Forms.VectorArithmetic.UabaVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UsqaddVector.census_writes_ok :
    Forms.VectorArithmetic.UsqaddVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqxtnVector.census_writes_ok :
    Forms.VectorArithmetic.SqxtnVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SmlslVector.census_writes_ok :
    Forms.VectorArithmetic.SmlslVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SrshlScalar.census_writes_ok :
    Forms.VectorArithmetic.SrshlScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Rsubhn.census_writes_ok :
    Forms.VectorArithmetic.Rsubhn.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Rbit.census_writes_ok :
    Forms.VectorArithmetic.Rbit.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqsubScalar.census_writes_ok :
    Forms.VectorArithmetic.UqsubScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqrshrnScalar.census_writes_ok :
    Forms.VectorArithmetic.UqrshrnScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Addhn.census_writes_ok :
    Forms.VectorArithmetic.Addhn.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.MlaElement.census_writes_ok :
    Forms.VectorArithmetic.MlaElement.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.CmhsScalar.census_writes_ok :
    Forms.VectorArithmetic.CmhsScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqshlImmediateScalar.census_writes_ok :
    Forms.VectorArithmetic.UqshlImmediateScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrdmlahScalar.census_writes_ok :
    Forms.VectorArithmetic.SqrdmlahScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.AbsVector.census_writes_ok :
    Forms.VectorArithmetic.AbsVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqshrnScalar.census_writes_ok :
    Forms.VectorArithmetic.UqshrnScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Cnt.census_writes_ok :
    Forms.VectorArithmetic.Cnt.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqdmulhScalar.census_writes_ok :
    Forms.VectorArithmetic.SqdmulhScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SshrScalar.census_writes_ok :
    Forms.VectorArithmetic.SshrScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SmlslElement.census_writes_ok :
    Forms.VectorArithmetic.SmlslElement.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Sshll.census_writes_ok :
    Forms.VectorArithmetic.Sshll.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UmlalElement.census_writes_ok :
    Forms.VectorArithmetic.UmlalElement.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmgtZeroScalar.census_writes_ok :
    Forms.VectorArithmetic.CmgtZeroScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.SabalVector.census_writes_ok :
    Forms.VectorArithmetic.SabalVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqdmullIndexedScalar.census_writes_ok :
    Forms.VectorArithmetic.SqdmullIndexedScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Rshrn.census_writes_ok :
    Forms.VectorArithmetic.Rshrn.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmgeZero.census_writes_ok :
    Forms.VectorArithmetic.CmgeZero.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Rev64.census_writes_ok :
    Forms.VectorArithmetic.Rev64.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Ushll.census_writes_ok :
    Forms.VectorArithmetic.Ushll.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Rev16.census_writes_ok :
    Forms.VectorArithmetic.Rev16.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UsraVector.census_writes_ok :
    Forms.VectorArithmetic.UsraVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrdmlahElementScalar.census_writes_ok :
    Forms.VectorArithmetic.SqrdmlahElementScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqxtnVector.census_writes_ok :
    Forms.VectorArithmetic.UqxtnVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SrshrVector.census_writes_ok :
    Forms.VectorArithmetic.SrshrVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SriScalar.census_writes_ok :
    Forms.VectorArithmetic.SriScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.SqaddVector.census_writes_ok :
    Forms.VectorArithmetic.SqaddVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SrsraVector.census_writes_ok :
    Forms.VectorArithmetic.SrsraVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqdmullScalar.census_writes_ok :
    Forms.VectorArithmetic.SqdmullScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqshlVector.census_writes_ok :
    Forms.VectorArithmetic.UqshlVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqaddScalar.census_writes_ok :
    Forms.VectorArithmetic.UqaddScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqnegVector.census_writes_ok :
    Forms.VectorArithmetic.SqnegVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqdmlalVector.census_writes_ok :
    Forms.VectorArithmetic.SqdmlalVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Cls.census_writes_ok :
    Forms.VectorArithmetic.Cls.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Uaddl.census_writes_ok :
    Forms.VectorArithmetic.Uaddl.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UrshrScalar.census_writes_ok :
    Forms.VectorArithmetic.UrshrScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SrhaddVector.census_writes_ok :
    Forms.VectorArithmetic.SrhaddVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Smaxv.census_writes_ok :
    Forms.VectorArithmetic.Smaxv.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.CmeqReg.census_writes_ok :
    Forms.VectorArithmetic.CmeqReg.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedScalar.census_writes_ok :
    Forms.VectorArithmetic.SqdmlslIndexedScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmtstScalar.census_writes_ok :
    Forms.VectorArithmetic.CmtstScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.ShlVector.census_writes_ok :
    Forms.VectorArithmetic.ShlVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqdmulhElementScalar.census_writes_ok :
    Forms.VectorArithmetic.SqdmulhElementScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.AddScalar.census_writes_ok :
    Forms.VectorArithmetic.AddScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Saddw.census_writes_ok :
    Forms.VectorArithmetic.Saddw.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UsqaddScalar.census_writes_ok :
    Forms.VectorArithmetic.UsqaddScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrshlVector.census_writes_ok :
    Forms.VectorArithmetic.SqrshlVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.SmlalVector.census_writes_ok :
    Forms.VectorArithmetic.SmlalVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqaddScalar.census_writes_ok :
    Forms.VectorArithmetic.SqaddScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SmullVector.census_writes_ok :
    Forms.VectorArithmetic.SmullVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqabsScalar.census_writes_ok :
    Forms.VectorArithmetic.SqabsScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqshrnScalar.census_writes_ok :
    Forms.VectorArithmetic.SqshrnScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqshrunScalar.census_writes_ok :
    Forms.VectorArithmetic.SqshrunScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqrshlVector.census_writes_ok :
    Forms.VectorArithmetic.UqrshlVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.AddpScalar.census_writes_ok :
    Forms.VectorArithmetic.AddpScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Usubw.census_writes_ok :
    Forms.VectorArithmetic.Usubw.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UhsubVector.census_writes_ok :
    Forms.VectorArithmetic.UhsubVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SudotElement.census_writes_ok :
    Forms.VectorArithmetic.SudotElement.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrdmlshElementScalar.census_writes_ok :
    Forms.VectorArithmetic.SqrdmlshElementScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.SqshlImmediateVector.census_writes_ok :
    Forms.VectorArithmetic.SqshlImmediateVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Ursqrte.census_writes_ok :
    Forms.VectorArithmetic.Ursqrte.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.ShsubVector.census_writes_ok :
    Forms.VectorArithmetic.ShsubVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmgeRegScalar.census_writes_ok :
    Forms.VectorArithmetic.CmgeRegScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SuqaddVector.census_writes_ok :
    Forms.VectorArithmetic.SuqaddVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Xtn.census_writes_ok :
    Forms.VectorArithmetic.Xtn.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqdmlslVector.census_writes_ok :
    Forms.VectorArithmetic.SqdmlslVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Uaddw.census_writes_ok :
    Forms.VectorArithmetic.Uaddw.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Usmmla.census_writes_ok :
    Forms.VectorArithmetic.Usmmla.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UhaddVector.census_writes_ok :
    Forms.VectorArithmetic.UhaddVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UshrVector.census_writes_ok :
    Forms.VectorArithmetic.UshrVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.NegScalar.census_writes_ok :
    Forms.VectorArithmetic.NegScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


end
end IsaWitness.Forms.Impl
