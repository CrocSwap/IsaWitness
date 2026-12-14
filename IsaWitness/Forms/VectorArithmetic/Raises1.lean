module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Raises.Table
public import IsaWitness.Forms.VectorArithmetic.Table2

/-! Coalesced Raises facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.VectorArithmetic.SuqaddScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SuqaddScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SuqaddScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.MlsVector.raiseKinds_ok :
    Forms.VectorArithmetic.MlsVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.MlsVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqxtnScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqxtnScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqxtnScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Sminv.raiseKinds_ok :
    Forms.VectorArithmetic.Sminv.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Sminv.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UdotElement.raiseKinds_ok :
    Forms.VectorArithmetic.UdotElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UdotElement.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SshlVector.raiseKinds_ok :
    Forms.VectorArithmetic.SshlVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SshlVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrshrunVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqrshrunVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrshrunVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmeqZeroScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmeqZeroScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmeqZeroScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Saddlv.raiseKinds_ok :
    Forms.VectorArithmetic.Saddlv.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Saddlv.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmulhVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmulhVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmulhVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Rev32.raiseKinds_ok :
    Forms.VectorArithmetic.Rev32.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Rev32.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UrshrVector.raiseKinds_ok :
    Forms.VectorArithmetic.UrshrVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UrshrVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SmullElement.raiseKinds_ok :
    Forms.VectorArithmetic.SmullElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SmullElement.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmlslScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmlslScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmlslScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UrhaddVector.raiseKinds_ok :
    Forms.VectorArithmetic.UrhaddVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UrhaddVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmgtRegScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmgtRegScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmgtRegScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.MulVector.raiseKinds_ok :
    Forms.VectorArithmetic.MulVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.MulVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.ShaddVector.raiseKinds_ok :
    Forms.VectorArithmetic.ShaddVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.ShaddVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.ShlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.ShlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.ShlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SabaVector.raiseKinds_ok :
    Forms.VectorArithmetic.SabaVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SabaVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.MulElement.raiseKinds_ok :
    Forms.VectorArithmetic.MulElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.MulElement.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UmaxVector.raiseKinds_ok :
    Forms.VectorArithmetic.UmaxVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UmaxVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmleZero.raiseKinds_ok :
    Forms.VectorArithmetic.CmleZero.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmleZero.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UrsraVector.raiseKinds_ok :
    Forms.VectorArithmetic.UrsraVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UrsraVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmlshElementVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmlshElementVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmlshElementVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrshrunScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqrshrunScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrshrunScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Smaxp.raiseKinds_ok :
    Forms.VectorArithmetic.Smaxp.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Smaxp.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Shll.raiseKinds_ok :
    Forms.VectorArithmetic.Shll.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Shll.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UrshlVector.raiseKinds_ok :
    Forms.VectorArithmetic.UrshlVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UrshlVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqaddVector.raiseKinds_ok :
    Forms.VectorArithmetic.UqaddVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqaddVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UshlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UshlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UshlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Uaddlp.raiseKinds_ok :
    Forms.VectorArithmetic.Uaddlp.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Uaddlp.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Addv.raiseKinds_ok :
    Forms.VectorArithmetic.Addv.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Addv.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Usubl.raiseKinds_ok :
    Forms.VectorArithmetic.Usubl.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Usubl.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Cmhs.raiseKinds_ok :
    Forms.VectorArithmetic.Cmhs.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Cmhs.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UabalVector.raiseKinds_ok :
    Forms.VectorArithmetic.UabalVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UabalVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UdotVector.raiseKinds_ok :
    Forms.VectorArithmetic.UdotVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UdotVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmlalIndexedScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmlalIndexedScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.PmulVector.raiseKinds_ok :
    Forms.VectorArithmetic.PmulVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.PmulVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmlshVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmlshVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmlshVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmgeZeroScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmgeZeroScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmgeZeroScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqshlVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqshlVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqshlVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Cmhi.raiseKinds_ok :
    Forms.VectorArithmetic.Cmhi.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Cmhi.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqxtunVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqxtunVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqxtunVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.AddVector.raiseKinds_ok :
    Forms.VectorArithmetic.AddVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.AddVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SabdlVector.raiseKinds_ok :
    Forms.VectorArithmetic.SabdlVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SabdlVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UmlslVector.raiseKinds_ok :
    Forms.VectorArithmetic.UmlslVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UmlslVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmulhElementScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmulhElementScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmulhElementScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Uminv.raiseKinds_ok :
    Forms.VectorArithmetic.Uminv.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Uminv.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Cmtst.raiseKinds_ok :
    Forms.VectorArithmetic.Cmtst.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Cmtst.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqshlImmediateScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqshlImmediateScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqshlImmediateScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SubVector.raiseKinds_ok :
    Forms.VectorArithmetic.SubVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SubVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.AbsScalar.raiseKinds_ok :
    Forms.VectorArithmetic.AbsScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.AbsScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UrshlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UrshlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UrshlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Uminp.raiseKinds_ok :
    Forms.VectorArithmetic.Uminp.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Uminp.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SrshlVector.raiseKinds_ok :
    Forms.VectorArithmetic.SrshlVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SrshlVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqshlImmediateVector.raiseKinds_ok :
    Forms.VectorArithmetic.UqshlImmediateVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqshlImmediateVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UsraScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UsraScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UsraScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmhiScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmhiScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmhiScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmgtReg.raiseKinds_ok :
    Forms.VectorArithmetic.CmgtReg.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmgtReg.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.MlaVector.raiseKinds_ok :
    Forms.VectorArithmetic.MlaVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.MlaVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Raddhn.raiseKinds_ok :
    Forms.VectorArithmetic.Raddhn.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Raddhn.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqrshlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UqrshlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqrshlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SliScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SliScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SliScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Ssubl.raiseKinds_ok :
    Forms.VectorArithmetic.Ssubl.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Ssubl.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Smmla.raiseKinds_ok :
    Forms.VectorArithmetic.Smmla.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Smmla.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Saddlp.raiseKinds_ok :
    Forms.VectorArithmetic.Saddlp.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Saddlp.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmltZero.raiseKinds_ok :
    Forms.VectorArithmetic.CmltZero.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmltZero.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmulhElementVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmulhElementVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmulhElementVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqsubVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqsubVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqsubVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqxtunScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqxtunScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqxtunScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UrsraScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UrsraScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UrsraScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmeqRegScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmeqRegScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmeqRegScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmullIndexedVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmullIndexedVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmullIndexedVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmgeReg.raiseKinds_ok :
    Forms.VectorArithmetic.CmgeReg.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmgeReg.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SsraScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SsraScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SsraScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmlslIndexedVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmlslIndexedVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Sminp.raiseKinds_ok :
    Forms.VectorArithmetic.Sminp.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Sminp.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.NegVector.raiseKinds_ok :
    Forms.VectorArithmetic.NegVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.NegVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmlalScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmlalScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmlalScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrshrnScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqrshrnScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrshrnScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Urecpe.raiseKinds_ok :
    Forms.VectorArithmetic.Urecpe.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Urecpe.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqshrnVector.raiseKinds_ok :
    Forms.VectorArithmetic.UqshrnVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqshrnVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqshlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqshlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqshlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqshluImmediateVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqshluImmediateVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqshluImmediateVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SdotVector.raiseKinds_ok :
    Forms.VectorArithmetic.SdotVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SdotVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmeqZero.raiseKinds_ok :
    Forms.VectorArithmetic.CmeqZero.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmeqZero.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqnegScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqnegScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqnegScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqsubVector.raiseKinds_ok :
    Forms.VectorArithmetic.UqsubVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqsubVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrshlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqrshlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrshlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SsraVector.raiseKinds_ok :
    Forms.VectorArithmetic.SsraVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SsraVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmgtZero.raiseKinds_ok :
    Forms.VectorArithmetic.CmgtZero.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmgtZero.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UmullElement.raiseKinds_ok :
    Forms.VectorArithmetic.UmullElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UmullElement.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmullVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmullVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmullVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmlshScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmlshScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmlshScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqsubScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqsubScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqsubScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqshrunVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqshrunVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqshrunVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmlalIndexedVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmlalIndexedVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmleZeroScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmleZeroScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmleZeroScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SriVector.raiseKinds_ok :
    Forms.VectorArithmetic.SriVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SriVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UmullVector.raiseKinds_ok :
    Forms.VectorArithmetic.UmullVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UmullVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SshlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SshlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SshlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SrsraScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SrsraScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SrsraScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqrshrnVector.raiseKinds_ok :
    Forms.VectorArithmetic.UqrshrnVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqrshrnVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Uaddlv.raiseKinds_ok :
    Forms.VectorArithmetic.Uaddlv.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Uaddlv.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SrshrScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SrshrScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SrshrScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UsdotVector.raiseKinds_ok :
    Forms.VectorArithmetic.UsdotVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UsdotVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Umaxp.raiseKinds_ok :
    Forms.VectorArithmetic.Umaxp.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Umaxp.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UmlalVector.raiseKinds_ok :
    Forms.VectorArithmetic.UmlalVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UmlalVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmltZeroScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmltZeroScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmltZeroScalar.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
