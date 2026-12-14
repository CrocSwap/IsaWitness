/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Writes.CensusWalk
public import IsaWitness.Forms.VectorArithmetic.Table2

/-! Coalesced census write-footprint facts (`s3DataLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section
theorem Forms.VectorArithmetic.SuqaddScalar.census_writes_ok :
    Forms.VectorArithmetic.SuqaddScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.MlsVector.census_writes_ok :
    Forms.VectorArithmetic.MlsVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqxtnScalar.census_writes_ok :
    Forms.VectorArithmetic.SqxtnScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Sminv.census_writes_ok :
    Forms.VectorArithmetic.Sminv.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UdotElement.census_writes_ok :
    Forms.VectorArithmetic.UdotElement.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SshlVector.census_writes_ok :
    Forms.VectorArithmetic.SshlVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrshrunVector.census_writes_ok :
    Forms.VectorArithmetic.SqrshrunVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmeqZeroScalar.census_writes_ok :
    Forms.VectorArithmetic.CmeqZeroScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Saddlv.census_writes_ok :
    Forms.VectorArithmetic.Saddlv.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrdmulhVector.census_writes_ok :
    Forms.VectorArithmetic.SqrdmulhVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Rev32.census_writes_ok :
    Forms.VectorArithmetic.Rev32.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UrshrVector.census_writes_ok :
    Forms.VectorArithmetic.UrshrVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.SmullElement.census_writes_ok :
    Forms.VectorArithmetic.SmullElement.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqdmlslScalar.census_writes_ok :
    Forms.VectorArithmetic.SqdmlslScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UrhaddVector.census_writes_ok :
    Forms.VectorArithmetic.UrhaddVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmgtRegScalar.census_writes_ok :
    Forms.VectorArithmetic.CmgtRegScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.MulVector.census_writes_ok :
    Forms.VectorArithmetic.MulVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.ShaddVector.census_writes_ok :
    Forms.VectorArithmetic.ShaddVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.ShlScalar.census_writes_ok :
    Forms.VectorArithmetic.ShlScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SabaVector.census_writes_ok :
    Forms.VectorArithmetic.SabaVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.MulElement.census_writes_ok :
    Forms.VectorArithmetic.MulElement.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UmaxVector.census_writes_ok :
    Forms.VectorArithmetic.UmaxVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmleZero.census_writes_ok :
    Forms.VectorArithmetic.CmleZero.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UrsraVector.census_writes_ok :
    Forms.VectorArithmetic.UrsraVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.SqrdmlshElementVector.census_writes_ok :
    Forms.VectorArithmetic.SqrdmlshElementVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrshrunScalar.census_writes_ok :
    Forms.VectorArithmetic.SqrshrunScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Smaxp.census_writes_ok :
    Forms.VectorArithmetic.Smaxp.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Shll.census_writes_ok :
    Forms.VectorArithmetic.Shll.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UrshlVector.census_writes_ok :
    Forms.VectorArithmetic.UrshlVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqaddVector.census_writes_ok :
    Forms.VectorArithmetic.UqaddVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UshlScalar.census_writes_ok :
    Forms.VectorArithmetic.UshlScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Uaddlp.census_writes_ok :
    Forms.VectorArithmetic.Uaddlp.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Addv.census_writes_ok :
    Forms.VectorArithmetic.Addv.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Usubl.census_writes_ok :
    Forms.VectorArithmetic.Usubl.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Cmhs.census_writes_ok :
    Forms.VectorArithmetic.Cmhs.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UabalVector.census_writes_ok :
    Forms.VectorArithmetic.UabalVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.UdotVector.census_writes_ok :
    Forms.VectorArithmetic.UdotVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedScalar.census_writes_ok :
    Forms.VectorArithmetic.SqdmlalIndexedScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.PmulVector.census_writes_ok :
    Forms.VectorArithmetic.PmulVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrdmlshVector.census_writes_ok :
    Forms.VectorArithmetic.SqrdmlshVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmgeZeroScalar.census_writes_ok :
    Forms.VectorArithmetic.CmgeZeroScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqshlVector.census_writes_ok :
    Forms.VectorArithmetic.SqshlVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Cmhi.census_writes_ok :
    Forms.VectorArithmetic.Cmhi.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqxtunVector.census_writes_ok :
    Forms.VectorArithmetic.SqxtunVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.AddVector.census_writes_ok :
    Forms.VectorArithmetic.AddVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SabdlVector.census_writes_ok :
    Forms.VectorArithmetic.SabdlVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UmlslVector.census_writes_ok :
    Forms.VectorArithmetic.UmlslVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrdmulhElementScalar.census_writes_ok :
    Forms.VectorArithmetic.SqrdmulhElementScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.Uminv.census_writes_ok :
    Forms.VectorArithmetic.Uminv.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Cmtst.census_writes_ok :
    Forms.VectorArithmetic.Cmtst.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqshlImmediateScalar.census_writes_ok :
    Forms.VectorArithmetic.SqshlImmediateScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SubVector.census_writes_ok :
    Forms.VectorArithmetic.SubVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.AbsScalar.census_writes_ok :
    Forms.VectorArithmetic.AbsScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UrshlScalar.census_writes_ok :
    Forms.VectorArithmetic.UrshlScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Uminp.census_writes_ok :
    Forms.VectorArithmetic.Uminp.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SrshlVector.census_writes_ok :
    Forms.VectorArithmetic.SrshlVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqshlImmediateVector.census_writes_ok :
    Forms.VectorArithmetic.UqshlImmediateVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UsraScalar.census_writes_ok :
    Forms.VectorArithmetic.UsraScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmhiScalar.census_writes_ok :
    Forms.VectorArithmetic.CmhiScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmgtReg.census_writes_ok :
    Forms.VectorArithmetic.CmgtReg.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.MlaVector.census_writes_ok :
    Forms.VectorArithmetic.MlaVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Raddhn.census_writes_ok :
    Forms.VectorArithmetic.Raddhn.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqrshlScalar.census_writes_ok :
    Forms.VectorArithmetic.UqrshlScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SliScalar.census_writes_ok :
    Forms.VectorArithmetic.SliScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Ssubl.census_writes_ok :
    Forms.VectorArithmetic.Ssubl.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Smmla.census_writes_ok :
    Forms.VectorArithmetic.Smmla.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Saddlp.census_writes_ok :
    Forms.VectorArithmetic.Saddlp.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmltZero.census_writes_ok :
    Forms.VectorArithmetic.CmltZero.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqdmulhElementVector.census_writes_ok :
    Forms.VectorArithmetic.SqdmulhElementVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.SqsubVector.census_writes_ok :
    Forms.VectorArithmetic.SqsubVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqxtunScalar.census_writes_ok :
    Forms.VectorArithmetic.SqxtunScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UrsraScalar.census_writes_ok :
    Forms.VectorArithmetic.UrsraScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmeqRegScalar.census_writes_ok :
    Forms.VectorArithmetic.CmeqRegScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqdmullIndexedVector.census_writes_ok :
    Forms.VectorArithmetic.SqdmullIndexedVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmgeReg.census_writes_ok :
    Forms.VectorArithmetic.CmgeReg.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SsraScalar.census_writes_ok :
    Forms.VectorArithmetic.SsraScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedVector.census_writes_ok :
    Forms.VectorArithmetic.SqdmlslIndexedVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Sminp.census_writes_ok :
    Forms.VectorArithmetic.Sminp.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.NegVector.census_writes_ok :
    Forms.VectorArithmetic.NegVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqdmlalScalar.census_writes_ok :
    Forms.VectorArithmetic.SqdmlalScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrshrnScalar.census_writes_ok :
    Forms.VectorArithmetic.SqrshrnScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.Urecpe.census_writes_ok :
    Forms.VectorArithmetic.Urecpe.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqshrnVector.census_writes_ok :
    Forms.VectorArithmetic.UqshrnVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqshlScalar.census_writes_ok :
    Forms.VectorArithmetic.SqshlScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqshluImmediateVector.census_writes_ok :
    Forms.VectorArithmetic.SqshluImmediateVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SdotVector.census_writes_ok :
    Forms.VectorArithmetic.SdotVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmeqZero.census_writes_ok :
    Forms.VectorArithmetic.CmeqZero.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqnegScalar.census_writes_ok :
    Forms.VectorArithmetic.SqnegScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqsubVector.census_writes_ok :
    Forms.VectorArithmetic.UqsubVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrshlScalar.census_writes_ok :
    Forms.VectorArithmetic.SqrshlScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SsraVector.census_writes_ok :
    Forms.VectorArithmetic.SsraVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmgtZero.census_writes_ok :
    Forms.VectorArithmetic.CmgtZero.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UmullElement.census_writes_ok :
    Forms.VectorArithmetic.UmullElement.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.SqdmullVector.census_writes_ok :
    Forms.VectorArithmetic.SqdmullVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqrdmlshScalar.census_writes_ok :
    Forms.VectorArithmetic.SqrdmlshScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqsubScalar.census_writes_ok :
    Forms.VectorArithmetic.SqsubScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqshrunVector.census_writes_ok :
    Forms.VectorArithmetic.SqshrunVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedVector.census_writes_ok :
    Forms.VectorArithmetic.SqdmlalIndexedVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmleZeroScalar.census_writes_ok :
    Forms.VectorArithmetic.CmleZeroScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SriVector.census_writes_ok :
    Forms.VectorArithmetic.SriVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UmullVector.census_writes_ok :
    Forms.VectorArithmetic.UmullVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SshlScalar.census_writes_ok :
    Forms.VectorArithmetic.SshlScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.SrsraScalar.census_writes_ok :
    Forms.VectorArithmetic.SrsraScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UqrshrnVector.census_writes_ok :
    Forms.VectorArithmetic.UqrshrnVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Uaddlv.census_writes_ok :
    Forms.VectorArithmetic.Uaddlv.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorArithmetic.SrshrScalar.census_writes_ok :
    Forms.VectorArithmetic.SrshrScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UsdotVector.census_writes_ok :
    Forms.VectorArithmetic.UsdotVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.Umaxp.census_writes_ok :
    Forms.VectorArithmetic.Umaxp.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.UmlalVector.census_writes_ok :
    Forms.VectorArithmetic.UmlalVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorArithmetic.CmltZeroScalar.census_writes_ok :
    Forms.VectorArithmetic.CmltZeroScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


end
end IsaWitness.Forms.Impl
