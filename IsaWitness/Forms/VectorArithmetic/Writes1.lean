module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Writes.Table
public import IsaWitness.Forms.VectorArithmetic.Table2

/-! Coalesced write-footprint facts (`writes_ok`, D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.VectorArithmetic.SuqaddScalar.writes_ok :
    Forms.VectorArithmetic.SuqaddScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SuqaddScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.MlsVector.writes_ok :
    Forms.VectorArithmetic.MlsVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.MlsVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqxtnScalar.writes_ok :
    Forms.VectorArithmetic.SqxtnScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqxtnScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Sminv.writes_ok :
    Forms.VectorArithmetic.Sminv.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Sminv.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UdotElement.writes_ok :
    Forms.VectorArithmetic.UdotElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UdotElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SshlVector.writes_ok :
    Forms.VectorArithmetic.SshlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SshlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrshrunVector.writes_ok :
    Forms.VectorArithmetic.SqrshrunVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrshrunVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmeqZeroScalar.writes_ok :
    Forms.VectorArithmetic.CmeqZeroScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmeqZeroScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Saddlv.writes_ok :
    Forms.VectorArithmetic.Saddlv.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Saddlv.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmulhVector.writes_ok :
    Forms.VectorArithmetic.SqrdmulhVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmulhVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Rev32.writes_ok :
    Forms.VectorArithmetic.Rev32.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Rev32.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UrshrVector.writes_ok :
    Forms.VectorArithmetic.UrshrVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UrshrVector.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.SmullElement.writes_ok :
    Forms.VectorArithmetic.SmullElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SmullElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlslScalar.writes_ok :
    Forms.VectorArithmetic.SqdmlslScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlslScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UrhaddVector.writes_ok :
    Forms.VectorArithmetic.UrhaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UrhaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgtRegScalar.writes_ok :
    Forms.VectorArithmetic.CmgtRegScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgtRegScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.MulVector.writes_ok :
    Forms.VectorArithmetic.MulVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.MulVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.ShaddVector.writes_ok :
    Forms.VectorArithmetic.ShaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.ShaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.ShlScalar.writes_ok :
    Forms.VectorArithmetic.ShlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.ShlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SabaVector.writes_ok :
    Forms.VectorArithmetic.SabaVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SabaVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.MulElement.writes_ok :
    Forms.VectorArithmetic.MulElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.MulElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UmaxVector.writes_ok :
    Forms.VectorArithmetic.UmaxVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UmaxVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmleZero.writes_ok :
    Forms.VectorArithmetic.CmleZero.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmleZero.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UrsraVector.writes_ok :
    Forms.VectorArithmetic.UrsraVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UrsraVector.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.SqrdmlshElementVector.writes_ok :
    Forms.VectorArithmetic.SqrdmlshElementVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlshElementVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrshrunScalar.writes_ok :
    Forms.VectorArithmetic.SqrshrunScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrshrunScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Smaxp.writes_ok :
    Forms.VectorArithmetic.Smaxp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Smaxp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Shll.writes_ok :
    Forms.VectorArithmetic.Shll.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Shll.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UrshlVector.writes_ok :
    Forms.VectorArithmetic.UrshlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UrshlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqaddVector.writes_ok :
    Forms.VectorArithmetic.UqaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UshlScalar.writes_ok :
    Forms.VectorArithmetic.UshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Uaddlp.writes_ok :
    Forms.VectorArithmetic.Uaddlp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Uaddlp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Addv.writes_ok :
    Forms.VectorArithmetic.Addv.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Addv.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Usubl.writes_ok :
    Forms.VectorArithmetic.Usubl.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Usubl.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Cmhs.writes_ok :
    Forms.VectorArithmetic.Cmhs.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Cmhs.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UabalVector.writes_ok :
    Forms.VectorArithmetic.UabalVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UabalVector.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.UdotVector.writes_ok :
    Forms.VectorArithmetic.UdotVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UdotVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedScalar.writes_ok :
    Forms.VectorArithmetic.SqdmlalIndexedScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlalIndexedScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.PmulVector.writes_ok :
    Forms.VectorArithmetic.PmulVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.PmulVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmlshVector.writes_ok :
    Forms.VectorArithmetic.SqrdmlshVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlshVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgeZeroScalar.writes_ok :
    Forms.VectorArithmetic.CmgeZeroScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgeZeroScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshlVector.writes_ok :
    Forms.VectorArithmetic.SqshlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Cmhi.writes_ok :
    Forms.VectorArithmetic.Cmhi.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Cmhi.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqxtunVector.writes_ok :
    Forms.VectorArithmetic.SqxtunVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqxtunVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.AddVector.writes_ok :
    Forms.VectorArithmetic.AddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.AddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SabdlVector.writes_ok :
    Forms.VectorArithmetic.SabdlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SabdlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UmlslVector.writes_ok :
    Forms.VectorArithmetic.UmlslVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UmlslVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmulhElementScalar.writes_ok :
    Forms.VectorArithmetic.SqrdmulhElementScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmulhElementScalar.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.Uminv.writes_ok :
    Forms.VectorArithmetic.Uminv.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Uminv.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Cmtst.writes_ok :
    Forms.VectorArithmetic.Cmtst.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Cmtst.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshlImmediateScalar.writes_ok :
    Forms.VectorArithmetic.SqshlImmediateScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshlImmediateScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SubVector.writes_ok :
    Forms.VectorArithmetic.SubVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SubVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.AbsScalar.writes_ok :
    Forms.VectorArithmetic.AbsScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.AbsScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UrshlScalar.writes_ok :
    Forms.VectorArithmetic.UrshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UrshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Uminp.writes_ok :
    Forms.VectorArithmetic.Uminp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Uminp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SrshlVector.writes_ok :
    Forms.VectorArithmetic.SrshlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SrshlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqshlImmediateVector.writes_ok :
    Forms.VectorArithmetic.UqshlImmediateVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqshlImmediateVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UsraScalar.writes_ok :
    Forms.VectorArithmetic.UsraScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UsraScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmhiScalar.writes_ok :
    Forms.VectorArithmetic.CmhiScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmhiScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgtReg.writes_ok :
    Forms.VectorArithmetic.CmgtReg.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgtReg.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.MlaVector.writes_ok :
    Forms.VectorArithmetic.MlaVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.MlaVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Raddhn.writes_ok :
    Forms.VectorArithmetic.Raddhn.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Raddhn.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqrshlScalar.writes_ok :
    Forms.VectorArithmetic.UqrshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqrshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SliScalar.writes_ok :
    Forms.VectorArithmetic.SliScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SliScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Ssubl.writes_ok :
    Forms.VectorArithmetic.Ssubl.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Ssubl.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Smmla.writes_ok :
    Forms.VectorArithmetic.Smmla.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Smmla.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Saddlp.writes_ok :
    Forms.VectorArithmetic.Saddlp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Saddlp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmltZero.writes_ok :
    Forms.VectorArithmetic.CmltZero.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmltZero.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmulhElementVector.writes_ok :
    Forms.VectorArithmetic.SqdmulhElementVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmulhElementVector.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.SqsubVector.writes_ok :
    Forms.VectorArithmetic.SqsubVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqsubVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqxtunScalar.writes_ok :
    Forms.VectorArithmetic.SqxtunScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqxtunScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UrsraScalar.writes_ok :
    Forms.VectorArithmetic.UrsraScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UrsraScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmeqRegScalar.writes_ok :
    Forms.VectorArithmetic.CmeqRegScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmeqRegScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmullIndexedVector.writes_ok :
    Forms.VectorArithmetic.SqdmullIndexedVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmullIndexedVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgeReg.writes_ok :
    Forms.VectorArithmetic.CmgeReg.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgeReg.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SsraScalar.writes_ok :
    Forms.VectorArithmetic.SsraScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SsraScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedVector.writes_ok :
    Forms.VectorArithmetic.SqdmlslIndexedVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlslIndexedVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Sminp.writes_ok :
    Forms.VectorArithmetic.Sminp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Sminp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.NegVector.writes_ok :
    Forms.VectorArithmetic.NegVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.NegVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlalScalar.writes_ok :
    Forms.VectorArithmetic.SqdmlalScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlalScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrshrnScalar.writes_ok :
    Forms.VectorArithmetic.SqrshrnScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrshrnScalar.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.Urecpe.writes_ok :
    Forms.VectorArithmetic.Urecpe.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Urecpe.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqshrnVector.writes_ok :
    Forms.VectorArithmetic.UqshrnVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqshrnVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshlScalar.writes_ok :
    Forms.VectorArithmetic.SqshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshluImmediateVector.writes_ok :
    Forms.VectorArithmetic.SqshluImmediateVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshluImmediateVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SdotVector.writes_ok :
    Forms.VectorArithmetic.SdotVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SdotVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmeqZero.writes_ok :
    Forms.VectorArithmetic.CmeqZero.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmeqZero.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqnegScalar.writes_ok :
    Forms.VectorArithmetic.SqnegScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqnegScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqsubVector.writes_ok :
    Forms.VectorArithmetic.UqsubVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqsubVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrshlScalar.writes_ok :
    Forms.VectorArithmetic.SqrshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SsraVector.writes_ok :
    Forms.VectorArithmetic.SsraVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SsraVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgtZero.writes_ok :
    Forms.VectorArithmetic.CmgtZero.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgtZero.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UmullElement.writes_ok :
    Forms.VectorArithmetic.UmullElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UmullElement.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.SqdmullVector.writes_ok :
    Forms.VectorArithmetic.SqdmullVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmullVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmlshScalar.writes_ok :
    Forms.VectorArithmetic.SqrdmlshScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlshScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqsubScalar.writes_ok :
    Forms.VectorArithmetic.SqsubScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqsubScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshrunVector.writes_ok :
    Forms.VectorArithmetic.SqshrunVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshrunVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedVector.writes_ok :
    Forms.VectorArithmetic.SqdmlalIndexedVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlalIndexedVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmleZeroScalar.writes_ok :
    Forms.VectorArithmetic.CmleZeroScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmleZeroScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SriVector.writes_ok :
    Forms.VectorArithmetic.SriVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SriVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UmullVector.writes_ok :
    Forms.VectorArithmetic.UmullVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UmullVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SshlScalar.writes_ok :
    Forms.VectorArithmetic.SshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SrsraScalar.writes_ok :
    Forms.VectorArithmetic.SrsraScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SrsraScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqrshrnVector.writes_ok :
    Forms.VectorArithmetic.UqrshrnVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqrshrnVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Uaddlv.writes_ok :
    Forms.VectorArithmetic.Uaddlv.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Uaddlv.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.SrshrScalar.writes_ok :
    Forms.VectorArithmetic.SrshrScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SrshrScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UsdotVector.writes_ok :
    Forms.VectorArithmetic.UsdotVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UsdotVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Umaxp.writes_ok :
    Forms.VectorArithmetic.Umaxp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Umaxp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UmlalVector.writes_ok :
    Forms.VectorArithmetic.UmlalVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UmlalVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmltZeroScalar.writes_ok :
    Forms.VectorArithmetic.CmltZeroScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmltZeroScalar.data.writes) := by
  wk_walk


end
end IsaWitness.Forms.Impl
