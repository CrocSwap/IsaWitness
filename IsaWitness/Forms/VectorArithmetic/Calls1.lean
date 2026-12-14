module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Calls.Table
public import IsaWitness.Forms.VectorArithmetic.Table2

/-! Coalesced Calls facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.VectorArithmetic.SuqaddScalar.calls_ok :
    Forms.VectorArithmetic.SuqaddScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SuqaddScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.MlsVector.calls_ok :
    Forms.VectorArithmetic.MlsVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.MlsVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqxtnScalar.calls_ok :
    Forms.VectorArithmetic.SqxtnScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqxtnScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Sminv.calls_ok :
    Forms.VectorArithmetic.Sminv.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Sminv.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UdotElement.calls_ok :
    Forms.VectorArithmetic.UdotElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UdotElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SshlVector.calls_ok :
    Forms.VectorArithmetic.SshlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SshlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrshrunVector.calls_ok :
    Forms.VectorArithmetic.SqrshrunVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrshrunVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmeqZeroScalar.calls_ok :
    Forms.VectorArithmetic.CmeqZeroScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmeqZeroScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Saddlv.calls_ok :
    Forms.VectorArithmetic.Saddlv.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Saddlv.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmulhVector.calls_ok :
    Forms.VectorArithmetic.SqrdmulhVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmulhVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Rev32.calls_ok :
    Forms.VectorArithmetic.Rev32.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Rev32.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UrshrVector.calls_ok :
    Forms.VectorArithmetic.UrshrVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UrshrVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SmullElement.calls_ok :
    Forms.VectorArithmetic.SmullElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SmullElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlslScalar.calls_ok :
    Forms.VectorArithmetic.SqdmlslScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlslScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UrhaddVector.calls_ok :
    Forms.VectorArithmetic.UrhaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UrhaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgtRegScalar.calls_ok :
    Forms.VectorArithmetic.CmgtRegScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgtRegScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.MulVector.calls_ok :
    Forms.VectorArithmetic.MulVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.MulVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.ShaddVector.calls_ok :
    Forms.VectorArithmetic.ShaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.ShaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.ShlScalar.calls_ok :
    Forms.VectorArithmetic.ShlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.ShlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SabaVector.calls_ok :
    Forms.VectorArithmetic.SabaVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SabaVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.MulElement.calls_ok :
    Forms.VectorArithmetic.MulElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.MulElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UmaxVector.calls_ok :
    Forms.VectorArithmetic.UmaxVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UmaxVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmleZero.calls_ok :
    Forms.VectorArithmetic.CmleZero.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmleZero.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UrsraVector.calls_ok :
    Forms.VectorArithmetic.UrsraVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UrsraVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmlshElementVector.calls_ok :
    Forms.VectorArithmetic.SqrdmlshElementVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlshElementVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrshrunScalar.calls_ok :
    Forms.VectorArithmetic.SqrshrunScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrshrunScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Smaxp.calls_ok :
    Forms.VectorArithmetic.Smaxp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Smaxp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Shll.calls_ok :
    Forms.VectorArithmetic.Shll.data.AllProgs (·.Calls Forms.VectorArithmetic.Shll.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UrshlVector.calls_ok :
    Forms.VectorArithmetic.UrshlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UrshlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqaddVector.calls_ok :
    Forms.VectorArithmetic.UqaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UshlScalar.calls_ok :
    Forms.VectorArithmetic.UshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Uaddlp.calls_ok :
    Forms.VectorArithmetic.Uaddlp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Uaddlp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Addv.calls_ok :
    Forms.VectorArithmetic.Addv.data.AllProgs (·.Calls Forms.VectorArithmetic.Addv.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Usubl.calls_ok :
    Forms.VectorArithmetic.Usubl.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Usubl.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Cmhs.calls_ok :
    Forms.VectorArithmetic.Cmhs.data.AllProgs (·.Calls Forms.VectorArithmetic.Cmhs.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UabalVector.calls_ok :
    Forms.VectorArithmetic.UabalVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UabalVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UdotVector.calls_ok :
    Forms.VectorArithmetic.UdotVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UdotVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedScalar.calls_ok :
    Forms.VectorArithmetic.SqdmlalIndexedScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlalIndexedScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.PmulVector.calls_ok :
    Forms.VectorArithmetic.PmulVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.PmulVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmlshVector.calls_ok :
    Forms.VectorArithmetic.SqrdmlshVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlshVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgeZeroScalar.calls_ok :
    Forms.VectorArithmetic.CmgeZeroScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgeZeroScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshlVector.calls_ok :
    Forms.VectorArithmetic.SqshlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Cmhi.calls_ok :
    Forms.VectorArithmetic.Cmhi.data.AllProgs (·.Calls Forms.VectorArithmetic.Cmhi.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqxtunVector.calls_ok :
    Forms.VectorArithmetic.SqxtunVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqxtunVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.AddVector.calls_ok :
    Forms.VectorArithmetic.AddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.AddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SabdlVector.calls_ok :
    Forms.VectorArithmetic.SabdlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SabdlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UmlslVector.calls_ok :
    Forms.VectorArithmetic.UmlslVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UmlslVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmulhElementScalar.calls_ok :
    Forms.VectorArithmetic.SqrdmulhElementScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmulhElementScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Uminv.calls_ok :
    Forms.VectorArithmetic.Uminv.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Uminv.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Cmtst.calls_ok :
    Forms.VectorArithmetic.Cmtst.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Cmtst.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshlImmediateScalar.calls_ok :
    Forms.VectorArithmetic.SqshlImmediateScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshlImmediateScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SubVector.calls_ok :
    Forms.VectorArithmetic.SubVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SubVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.AbsScalar.calls_ok :
    Forms.VectorArithmetic.AbsScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.AbsScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UrshlScalar.calls_ok :
    Forms.VectorArithmetic.UrshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UrshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Uminp.calls_ok :
    Forms.VectorArithmetic.Uminp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Uminp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SrshlVector.calls_ok :
    Forms.VectorArithmetic.SrshlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SrshlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqshlImmediateVector.calls_ok :
    Forms.VectorArithmetic.UqshlImmediateVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqshlImmediateVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UsraScalar.calls_ok :
    Forms.VectorArithmetic.UsraScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UsraScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmhiScalar.calls_ok :
    Forms.VectorArithmetic.CmhiScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmhiScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgtReg.calls_ok :
    Forms.VectorArithmetic.CmgtReg.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgtReg.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.MlaVector.calls_ok :
    Forms.VectorArithmetic.MlaVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.MlaVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Raddhn.calls_ok :
    Forms.VectorArithmetic.Raddhn.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Raddhn.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqrshlScalar.calls_ok :
    Forms.VectorArithmetic.UqrshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqrshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SliScalar.calls_ok :
    Forms.VectorArithmetic.SliScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SliScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Ssubl.calls_ok :
    Forms.VectorArithmetic.Ssubl.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Ssubl.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Smmla.calls_ok :
    Forms.VectorArithmetic.Smmla.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Smmla.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Saddlp.calls_ok :
    Forms.VectorArithmetic.Saddlp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Saddlp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmltZero.calls_ok :
    Forms.VectorArithmetic.CmltZero.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmltZero.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmulhElementVector.calls_ok :
    Forms.VectorArithmetic.SqdmulhElementVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmulhElementVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqsubVector.calls_ok :
    Forms.VectorArithmetic.SqsubVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqsubVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqxtunScalar.calls_ok :
    Forms.VectorArithmetic.SqxtunScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqxtunScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UrsraScalar.calls_ok :
    Forms.VectorArithmetic.UrsraScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UrsraScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmeqRegScalar.calls_ok :
    Forms.VectorArithmetic.CmeqRegScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmeqRegScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmullIndexedVector.calls_ok :
    Forms.VectorArithmetic.SqdmullIndexedVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmullIndexedVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgeReg.calls_ok :
    Forms.VectorArithmetic.CmgeReg.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgeReg.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SsraScalar.calls_ok :
    Forms.VectorArithmetic.SsraScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SsraScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedVector.calls_ok :
    Forms.VectorArithmetic.SqdmlslIndexedVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlslIndexedVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Sminp.calls_ok :
    Forms.VectorArithmetic.Sminp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Sminp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.NegVector.calls_ok :
    Forms.VectorArithmetic.NegVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.NegVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlalScalar.calls_ok :
    Forms.VectorArithmetic.SqdmlalScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlalScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrshrnScalar.calls_ok :
    Forms.VectorArithmetic.SqrshrnScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrshrnScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Urecpe.calls_ok :
    Forms.VectorArithmetic.Urecpe.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Urecpe.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqshrnVector.calls_ok :
    Forms.VectorArithmetic.UqshrnVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqshrnVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshlScalar.calls_ok :
    Forms.VectorArithmetic.SqshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshluImmediateVector.calls_ok :
    Forms.VectorArithmetic.SqshluImmediateVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshluImmediateVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SdotVector.calls_ok :
    Forms.VectorArithmetic.SdotVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SdotVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmeqZero.calls_ok :
    Forms.VectorArithmetic.CmeqZero.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmeqZero.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqnegScalar.calls_ok :
    Forms.VectorArithmetic.SqnegScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqnegScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqsubVector.calls_ok :
    Forms.VectorArithmetic.UqsubVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqsubVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrshlScalar.calls_ok :
    Forms.VectorArithmetic.SqrshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SsraVector.calls_ok :
    Forms.VectorArithmetic.SsraVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SsraVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgtZero.calls_ok :
    Forms.VectorArithmetic.CmgtZero.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgtZero.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UmullElement.calls_ok :
    Forms.VectorArithmetic.UmullElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UmullElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmullVector.calls_ok :
    Forms.VectorArithmetic.SqdmullVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmullVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmlshScalar.calls_ok :
    Forms.VectorArithmetic.SqrdmlshScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlshScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqsubScalar.calls_ok :
    Forms.VectorArithmetic.SqsubScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqsubScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshrunVector.calls_ok :
    Forms.VectorArithmetic.SqshrunVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshrunVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedVector.calls_ok :
    Forms.VectorArithmetic.SqdmlalIndexedVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlalIndexedVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmleZeroScalar.calls_ok :
    Forms.VectorArithmetic.CmleZeroScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmleZeroScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SriVector.calls_ok :
    Forms.VectorArithmetic.SriVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SriVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UmullVector.calls_ok :
    Forms.VectorArithmetic.UmullVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UmullVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SshlScalar.calls_ok :
    Forms.VectorArithmetic.SshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SrsraScalar.calls_ok :
    Forms.VectorArithmetic.SrsraScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SrsraScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqrshrnVector.calls_ok :
    Forms.VectorArithmetic.UqrshrnVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqrshrnVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Uaddlv.calls_ok :
    Forms.VectorArithmetic.Uaddlv.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Uaddlv.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SrshrScalar.calls_ok :
    Forms.VectorArithmetic.SrshrScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SrshrScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UsdotVector.calls_ok :
    Forms.VectorArithmetic.UsdotVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UsdotVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Umaxp.calls_ok :
    Forms.VectorArithmetic.Umaxp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Umaxp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UmlalVector.calls_ok :
    Forms.VectorArithmetic.UmlalVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UmlalVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmltZeroScalar.calls_ok :
    Forms.VectorArithmetic.CmltZeroScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmltZeroScalar.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
