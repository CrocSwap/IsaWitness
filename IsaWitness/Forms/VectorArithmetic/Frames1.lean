module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Frames.Table
public import IsaWitness.Forms.VectorArithmetic.Table2

/-! Coalesced Frames facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.SuqaddScalar.framesOk :
    Forms.VectorArithmetic.SuqaddScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.MlsVector.framesOk :
    Forms.VectorArithmetic.MlsVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqxtnScalar.framesOk :
    Forms.VectorArithmetic.SqxtnScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Sminv.framesOk :
    Forms.VectorArithmetic.Sminv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UdotElement.framesOk :
    Forms.VectorArithmetic.UdotElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SshlVector.framesOk :
    Forms.VectorArithmetic.SshlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrshrunVector.framesOk :
    Forms.VectorArithmetic.SqrshrunVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmeqZeroScalar.framesOk :
    Forms.VectorArithmetic.CmeqZeroScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Saddlv.framesOk :
    Forms.VectorArithmetic.Saddlv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmulhVector.framesOk :
    Forms.VectorArithmetic.SqrdmulhVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Rev32.framesOk :
    Forms.VectorArithmetic.Rev32.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UrshrVector.framesOk :
    Forms.VectorArithmetic.UrshrVector.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.SmullElement.framesOk :
    Forms.VectorArithmetic.SmullElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmlslScalar.framesOk :
    Forms.VectorArithmetic.SqdmlslScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UrhaddVector.framesOk :
    Forms.VectorArithmetic.UrhaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgtRegScalar.framesOk :
    Forms.VectorArithmetic.CmgtRegScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.MulVector.framesOk :
    Forms.VectorArithmetic.MulVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.ShaddVector.framesOk :
    Forms.VectorArithmetic.ShaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.ShlScalar.framesOk :
    Forms.VectorArithmetic.ShlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SabaVector.framesOk :
    Forms.VectorArithmetic.SabaVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.MulElement.framesOk :
    Forms.VectorArithmetic.MulElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UmaxVector.framesOk :
    Forms.VectorArithmetic.UmaxVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmleZero.framesOk :
    Forms.VectorArithmetic.CmleZero.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UrsraVector.framesOk :
    Forms.VectorArithmetic.UrsraVector.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.SqrdmlshElementVector.framesOk :
    Forms.VectorArithmetic.SqrdmlshElementVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrshrunScalar.framesOk :
    Forms.VectorArithmetic.SqrshrunScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Smaxp.framesOk :
    Forms.VectorArithmetic.Smaxp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Shll.framesOk :
    Forms.VectorArithmetic.Shll.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UrshlVector.framesOk :
    Forms.VectorArithmetic.UrshlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqaddVector.framesOk :
    Forms.VectorArithmetic.UqaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UshlScalar.framesOk :
    Forms.VectorArithmetic.UshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Uaddlp.framesOk :
    Forms.VectorArithmetic.Uaddlp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Addv.framesOk :
    Forms.VectorArithmetic.Addv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Usubl.framesOk :
    Forms.VectorArithmetic.Usubl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Cmhs.framesOk :
    Forms.VectorArithmetic.Cmhs.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UabalVector.framesOk :
    Forms.VectorArithmetic.UabalVector.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.UdotVector.framesOk :
    Forms.VectorArithmetic.UdotVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedScalar.framesOk :
    Forms.VectorArithmetic.SqdmlalIndexedScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.PmulVector.framesOk :
    Forms.VectorArithmetic.PmulVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmlshVector.framesOk :
    Forms.VectorArithmetic.SqrdmlshVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgeZeroScalar.framesOk :
    Forms.VectorArithmetic.CmgeZeroScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshlVector.framesOk :
    Forms.VectorArithmetic.SqshlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Cmhi.framesOk :
    Forms.VectorArithmetic.Cmhi.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqxtunVector.framesOk :
    Forms.VectorArithmetic.SqxtunVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.AddVector.framesOk :
    Forms.VectorArithmetic.AddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SabdlVector.framesOk :
    Forms.VectorArithmetic.SabdlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UmlslVector.framesOk :
    Forms.VectorArithmetic.UmlslVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmulhElementScalar.framesOk :
    Forms.VectorArithmetic.SqrdmulhElementScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.Uminv.framesOk :
    Forms.VectorArithmetic.Uminv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Cmtst.framesOk :
    Forms.VectorArithmetic.Cmtst.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshlImmediateScalar.framesOk :
    Forms.VectorArithmetic.SqshlImmediateScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SubVector.framesOk :
    Forms.VectorArithmetic.SubVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.AbsScalar.framesOk :
    Forms.VectorArithmetic.AbsScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UrshlScalar.framesOk :
    Forms.VectorArithmetic.UrshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Uminp.framesOk :
    Forms.VectorArithmetic.Uminp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SrshlVector.framesOk :
    Forms.VectorArithmetic.SrshlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqshlImmediateVector.framesOk :
    Forms.VectorArithmetic.UqshlImmediateVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UsraScalar.framesOk :
    Forms.VectorArithmetic.UsraScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmhiScalar.framesOk :
    Forms.VectorArithmetic.CmhiScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgtReg.framesOk :
    Forms.VectorArithmetic.CmgtReg.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.MlaVector.framesOk :
    Forms.VectorArithmetic.MlaVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Raddhn.framesOk :
    Forms.VectorArithmetic.Raddhn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqrshlScalar.framesOk :
    Forms.VectorArithmetic.UqrshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SliScalar.framesOk :
    Forms.VectorArithmetic.SliScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Ssubl.framesOk :
    Forms.VectorArithmetic.Ssubl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Smmla.framesOk :
    Forms.VectorArithmetic.Smmla.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Saddlp.framesOk :
    Forms.VectorArithmetic.Saddlp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmltZero.framesOk :
    Forms.VectorArithmetic.CmltZero.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmulhElementVector.framesOk :
    Forms.VectorArithmetic.SqdmulhElementVector.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.SqsubVector.framesOk :
    Forms.VectorArithmetic.SqsubVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqxtunScalar.framesOk :
    Forms.VectorArithmetic.SqxtunScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UrsraScalar.framesOk :
    Forms.VectorArithmetic.UrsraScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmeqRegScalar.framesOk :
    Forms.VectorArithmetic.CmeqRegScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmullIndexedVector.framesOk :
    Forms.VectorArithmetic.SqdmullIndexedVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgeReg.framesOk :
    Forms.VectorArithmetic.CmgeReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SsraScalar.framesOk :
    Forms.VectorArithmetic.SsraScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedVector.framesOk :
    Forms.VectorArithmetic.SqdmlslIndexedVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Sminp.framesOk :
    Forms.VectorArithmetic.Sminp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.NegVector.framesOk :
    Forms.VectorArithmetic.NegVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmlalScalar.framesOk :
    Forms.VectorArithmetic.SqdmlalScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrshrnScalar.framesOk :
    Forms.VectorArithmetic.SqrshrnScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.Urecpe.framesOk :
    Forms.VectorArithmetic.Urecpe.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqshrnVector.framesOk :
    Forms.VectorArithmetic.UqshrnVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshlScalar.framesOk :
    Forms.VectorArithmetic.SqshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshluImmediateVector.framesOk :
    Forms.VectorArithmetic.SqshluImmediateVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SdotVector.framesOk :
    Forms.VectorArithmetic.SdotVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmeqZero.framesOk :
    Forms.VectorArithmetic.CmeqZero.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqnegScalar.framesOk :
    Forms.VectorArithmetic.SqnegScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqsubVector.framesOk :
    Forms.VectorArithmetic.UqsubVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrshlScalar.framesOk :
    Forms.VectorArithmetic.SqrshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SsraVector.framesOk :
    Forms.VectorArithmetic.SsraVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgtZero.framesOk :
    Forms.VectorArithmetic.CmgtZero.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UmullElement.framesOk :
    Forms.VectorArithmetic.UmullElement.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.SqdmullVector.framesOk :
    Forms.VectorArithmetic.SqdmullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmlshScalar.framesOk :
    Forms.VectorArithmetic.SqrdmlshScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqsubScalar.framesOk :
    Forms.VectorArithmetic.SqsubScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshrunVector.framesOk :
    Forms.VectorArithmetic.SqshrunVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedVector.framesOk :
    Forms.VectorArithmetic.SqdmlalIndexedVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmleZeroScalar.framesOk :
    Forms.VectorArithmetic.CmleZeroScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SriVector.framesOk :
    Forms.VectorArithmetic.SriVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UmullVector.framesOk :
    Forms.VectorArithmetic.UmullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SshlScalar.framesOk :
    Forms.VectorArithmetic.SshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SrsraScalar.framesOk :
    Forms.VectorArithmetic.SrsraScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqrshrnVector.framesOk :
    Forms.VectorArithmetic.UqrshrnVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Uaddlv.framesOk :
    Forms.VectorArithmetic.Uaddlv.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.SrshrScalar.framesOk :
    Forms.VectorArithmetic.SrshrScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UsdotVector.framesOk :
    Forms.VectorArithmetic.UsdotVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Umaxp.framesOk :
    Forms.VectorArithmetic.Umaxp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UmlalVector.framesOk :
    Forms.VectorArithmetic.UmlalVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmltZeroScalar.framesOk :
    Forms.VectorArithmetic.CmltZeroScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
