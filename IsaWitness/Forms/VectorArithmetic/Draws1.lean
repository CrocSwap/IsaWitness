module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Draws.Table
public import IsaWitness.Forms.VectorArithmetic.Table2

/-! Coalesced Draws facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.VectorArithmetic.SuqaddScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SuqaddScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.MlsVector.drawsSafe_ok :
    Forms.VectorArithmetic.MlsVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqxtnScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqxtnScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Sminv.drawsSafe_ok :
    Forms.VectorArithmetic.Sminv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UdotElement.drawsSafe_ok :
    Forms.VectorArithmetic.UdotElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SshlVector.drawsSafe_ok :
    Forms.VectorArithmetic.SshlVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrshrunVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqrshrunVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmeqZeroScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmeqZeroScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Saddlv.drawsSafe_ok :
    Forms.VectorArithmetic.Saddlv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmulhVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmulhVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Rev32.drawsSafe_ok :
    Forms.VectorArithmetic.Rev32.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UrshrVector.drawsSafe_ok :
    Forms.VectorArithmetic.UrshrVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SmullElement.drawsSafe_ok :
    Forms.VectorArithmetic.SmullElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmlslScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmlslScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UrhaddVector.drawsSafe_ok :
    Forms.VectorArithmetic.UrhaddVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmgtRegScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmgtRegScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.MulVector.drawsSafe_ok :
    Forms.VectorArithmetic.MulVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.ShaddVector.drawsSafe_ok :
    Forms.VectorArithmetic.ShaddVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.ShlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.ShlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SabaVector.drawsSafe_ok :
    Forms.VectorArithmetic.SabaVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.MulElement.drawsSafe_ok :
    Forms.VectorArithmetic.MulElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UmaxVector.drawsSafe_ok :
    Forms.VectorArithmetic.UmaxVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmleZero.drawsSafe_ok :
    Forms.VectorArithmetic.CmleZero.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UrsraVector.drawsSafe_ok :
    Forms.VectorArithmetic.UrsraVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmlshElementVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmlshElementVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrshrunScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqrshrunScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Smaxp.drawsSafe_ok :
    Forms.VectorArithmetic.Smaxp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Shll.drawsSafe_ok :
    Forms.VectorArithmetic.Shll.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UrshlVector.drawsSafe_ok :
    Forms.VectorArithmetic.UrshlVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqaddVector.drawsSafe_ok :
    Forms.VectorArithmetic.UqaddVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UshlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UshlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Uaddlp.drawsSafe_ok :
    Forms.VectorArithmetic.Uaddlp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Addv.drawsSafe_ok :
    Forms.VectorArithmetic.Addv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Usubl.drawsSafe_ok :
    Forms.VectorArithmetic.Usubl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Cmhs.drawsSafe_ok :
    Forms.VectorArithmetic.Cmhs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UabalVector.drawsSafe_ok :
    Forms.VectorArithmetic.UabalVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UdotVector.drawsSafe_ok :
    Forms.VectorArithmetic.UdotVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmlalIndexedScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.PmulVector.drawsSafe_ok :
    Forms.VectorArithmetic.PmulVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmlshVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmlshVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmgeZeroScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmgeZeroScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqshlVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqshlVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Cmhi.drawsSafe_ok :
    Forms.VectorArithmetic.Cmhi.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqxtunVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqxtunVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.AddVector.drawsSafe_ok :
    Forms.VectorArithmetic.AddVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SabdlVector.drawsSafe_ok :
    Forms.VectorArithmetic.SabdlVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UmlslVector.drawsSafe_ok :
    Forms.VectorArithmetic.UmlslVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmulhElementScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmulhElementScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Uminv.drawsSafe_ok :
    Forms.VectorArithmetic.Uminv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Cmtst.drawsSafe_ok :
    Forms.VectorArithmetic.Cmtst.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqshlImmediateScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqshlImmediateScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SubVector.drawsSafe_ok :
    Forms.VectorArithmetic.SubVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.AbsScalar.drawsSafe_ok :
    Forms.VectorArithmetic.AbsScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UrshlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UrshlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Uminp.drawsSafe_ok :
    Forms.VectorArithmetic.Uminp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SrshlVector.drawsSafe_ok :
    Forms.VectorArithmetic.SrshlVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqshlImmediateVector.drawsSafe_ok :
    Forms.VectorArithmetic.UqshlImmediateVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UsraScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UsraScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmhiScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmhiScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmgtReg.drawsSafe_ok :
    Forms.VectorArithmetic.CmgtReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.MlaVector.drawsSafe_ok :
    Forms.VectorArithmetic.MlaVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Raddhn.drawsSafe_ok :
    Forms.VectorArithmetic.Raddhn.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqrshlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UqrshlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SliScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SliScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Ssubl.drawsSafe_ok :
    Forms.VectorArithmetic.Ssubl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Smmla.drawsSafe_ok :
    Forms.VectorArithmetic.Smmla.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Saddlp.drawsSafe_ok :
    Forms.VectorArithmetic.Saddlp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmltZero.drawsSafe_ok :
    Forms.VectorArithmetic.CmltZero.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmulhElementVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmulhElementVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqsubVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqsubVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqxtunScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqxtunScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UrsraScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UrsraScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmeqRegScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmeqRegScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmullIndexedVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmullIndexedVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmgeReg.drawsSafe_ok :
    Forms.VectorArithmetic.CmgeReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SsraScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SsraScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmlslIndexedVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Sminp.drawsSafe_ok :
    Forms.VectorArithmetic.Sminp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.NegVector.drawsSafe_ok :
    Forms.VectorArithmetic.NegVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmlalScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmlalScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrshrnScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqrshrnScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqshrnVector.drawsSafe_ok :
    Forms.VectorArithmetic.UqshrnVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqshlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqshlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqshluImmediateVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqshluImmediateVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SdotVector.drawsSafe_ok :
    Forms.VectorArithmetic.SdotVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmeqZero.drawsSafe_ok :
    Forms.VectorArithmetic.CmeqZero.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqnegScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqnegScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqsubVector.drawsSafe_ok :
    Forms.VectorArithmetic.UqsubVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrshlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqrshlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SsraVector.drawsSafe_ok :
    Forms.VectorArithmetic.SsraVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmgtZero.drawsSafe_ok :
    Forms.VectorArithmetic.CmgtZero.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UmullElement.drawsSafe_ok :
    Forms.VectorArithmetic.UmullElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

-- `ds_walk` recurses past the default depth on this form.
set_option maxRecDepth 20000 in
theorem Forms.VectorArithmetic.Urecpe.drawsSafe_ok :
    Forms.VectorArithmetic.Urecpe.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmullVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmlshScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmlshScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqsubScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqsubScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqshrunVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqshrunVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmlalIndexedVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmleZeroScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmleZeroScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SriVector.drawsSafe_ok :
    Forms.VectorArithmetic.SriVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UmullVector.drawsSafe_ok :
    Forms.VectorArithmetic.UmullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SshlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SshlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SrsraScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SrsraScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqrshrnVector.drawsSafe_ok :
    Forms.VectorArithmetic.UqrshrnVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Uaddlv.drawsSafe_ok :
    Forms.VectorArithmetic.Uaddlv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SrshrScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SrshrScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UsdotVector.drawsSafe_ok :
    Forms.VectorArithmetic.UsdotVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Umaxp.drawsSafe_ok :
    Forms.VectorArithmetic.Umaxp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UmlalVector.drawsSafe_ok :
    Forms.VectorArithmetic.UmlalVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmltZeroScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmltZeroScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
