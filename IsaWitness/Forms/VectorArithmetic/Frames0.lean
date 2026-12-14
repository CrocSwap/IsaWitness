module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Frames.Table
public import IsaWitness.Forms.VectorArithmetic.Table1

/-! Coalesced Frames facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.UsdotElement.framesOk :
    Forms.VectorArithmetic.UsdotElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshrnVector.framesOk :
    Forms.VectorArithmetic.SqshrnVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Ushl.framesOk :
    Forms.VectorArithmetic.Ushl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmlahElementVector.framesOk :
    Forms.VectorArithmetic.SqrdmlahElementVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqshlScalar.framesOk :
    Forms.VectorArithmetic.UqshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SshrVector.framesOk :
    Forms.VectorArithmetic.SshrVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UabdVector.framesOk :
    Forms.VectorArithmetic.UabdVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmulhElementVector.framesOk :
    Forms.VectorArithmetic.SqrdmulhElementVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshluImmediateScalar.framesOk :
    Forms.VectorArithmetic.SqshluImmediateScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrshrnVector.framesOk :
    Forms.VectorArithmetic.SqrshrnVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Saddl.framesOk :
    Forms.VectorArithmetic.Saddl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Ssubw.framesOk :
    Forms.VectorArithmetic.Ssubw.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.UmlslElement.framesOk :
    Forms.VectorArithmetic.UmlslElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Uadalp.framesOk :
    Forms.VectorArithmetic.Uadalp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.MlsElement.framesOk :
    Forms.VectorArithmetic.MlsElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SubScalar.framesOk :
    Forms.VectorArithmetic.SubScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SminVector.framesOk :
    Forms.VectorArithmetic.SminVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UshrScalar.framesOk :
    Forms.VectorArithmetic.UshrScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Umaxv.framesOk :
    Forms.VectorArithmetic.Umaxv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqxtnScalar.framesOk :
    Forms.VectorArithmetic.UqxtnScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Ummla.framesOk :
    Forms.VectorArithmetic.Ummla.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Clz.framesOk :
    Forms.VectorArithmetic.Clz.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Sadalp.framesOk :
    Forms.VectorArithmetic.Sadalp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SdotElement.framesOk :
    Forms.VectorArithmetic.SdotElement.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.SliVector.framesOk :
    Forms.VectorArithmetic.SliVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Subhn.framesOk :
    Forms.VectorArithmetic.Subhn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SabdVector.framesOk :
    Forms.VectorArithmetic.SabdVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UminVector.framesOk :
    Forms.VectorArithmetic.UminVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Shrn.framesOk :
    Forms.VectorArithmetic.Shrn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SmaxVector.framesOk :
    Forms.VectorArithmetic.SmaxVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmlahVector.framesOk :
    Forms.VectorArithmetic.SqrdmlahVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqabsVector.framesOk :
    Forms.VectorArithmetic.SqabsVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SmlalElement.framesOk :
    Forms.VectorArithmetic.SmlalElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmulhScalar.framesOk :
    Forms.VectorArithmetic.SqrdmulhScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UabdlVector.framesOk :
    Forms.VectorArithmetic.UabdlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmulhVector.framesOk :
    Forms.VectorArithmetic.SqdmulhVector.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.AddpVector.framesOk :
    Forms.VectorArithmetic.AddpVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UabaVector.framesOk :
    Forms.VectorArithmetic.UabaVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UsqaddVector.framesOk :
    Forms.VectorArithmetic.UsqaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqxtnVector.framesOk :
    Forms.VectorArithmetic.SqxtnVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SmlslVector.framesOk :
    Forms.VectorArithmetic.SmlslVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SrshlScalar.framesOk :
    Forms.VectorArithmetic.SrshlScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Rsubhn.framesOk :
    Forms.VectorArithmetic.Rsubhn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Rbit.framesOk :
    Forms.VectorArithmetic.Rbit.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqsubScalar.framesOk :
    Forms.VectorArithmetic.UqsubScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqrshrnScalar.framesOk :
    Forms.VectorArithmetic.UqrshrnScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Addhn.framesOk :
    Forms.VectorArithmetic.Addhn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.MlaElement.framesOk :
    Forms.VectorArithmetic.MlaElement.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.CmhsScalar.framesOk :
    Forms.VectorArithmetic.CmhsScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqshlImmediateScalar.framesOk :
    Forms.VectorArithmetic.UqshlImmediateScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmlahScalar.framesOk :
    Forms.VectorArithmetic.SqrdmlahScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.AbsVector.framesOk :
    Forms.VectorArithmetic.AbsVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqshrnScalar.framesOk :
    Forms.VectorArithmetic.UqshrnScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Cnt.framesOk :
    Forms.VectorArithmetic.Cnt.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmulhScalar.framesOk :
    Forms.VectorArithmetic.SqdmulhScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SshrScalar.framesOk :
    Forms.VectorArithmetic.SshrScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SmlslElement.framesOk :
    Forms.VectorArithmetic.SmlslElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Sshll.framesOk :
    Forms.VectorArithmetic.Sshll.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UmlalElement.framesOk :
    Forms.VectorArithmetic.UmlalElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgtZeroScalar.framesOk :
    Forms.VectorArithmetic.CmgtZeroScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.SabalVector.framesOk :
    Forms.VectorArithmetic.SabalVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmullIndexedScalar.framesOk :
    Forms.VectorArithmetic.SqdmullIndexedScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Rshrn.framesOk :
    Forms.VectorArithmetic.Rshrn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgeZero.framesOk :
    Forms.VectorArithmetic.CmgeZero.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Rev64.framesOk :
    Forms.VectorArithmetic.Rev64.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Ushll.framesOk :
    Forms.VectorArithmetic.Ushll.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Rev16.framesOk :
    Forms.VectorArithmetic.Rev16.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UsraVector.framesOk :
    Forms.VectorArithmetic.UsraVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmlahElementScalar.framesOk :
    Forms.VectorArithmetic.SqrdmlahElementScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqxtnVector.framesOk :
    Forms.VectorArithmetic.UqxtnVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SrshrVector.framesOk :
    Forms.VectorArithmetic.SrshrVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SriScalar.framesOk :
    Forms.VectorArithmetic.SriScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.SqaddVector.framesOk :
    Forms.VectorArithmetic.SqaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SrsraVector.framesOk :
    Forms.VectorArithmetic.SrsraVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmullScalar.framesOk :
    Forms.VectorArithmetic.SqdmullScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqshlVector.framesOk :
    Forms.VectorArithmetic.UqshlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqaddScalar.framesOk :
    Forms.VectorArithmetic.UqaddScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqnegVector.framesOk :
    Forms.VectorArithmetic.SqnegVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmlalVector.framesOk :
    Forms.VectorArithmetic.SqdmlalVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Cls.framesOk :
    Forms.VectorArithmetic.Cls.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Uaddl.framesOk :
    Forms.VectorArithmetic.Uaddl.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UrshrScalar.framesOk :
    Forms.VectorArithmetic.UrshrScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SrhaddVector.framesOk :
    Forms.VectorArithmetic.SrhaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Smaxv.framesOk :
    Forms.VectorArithmetic.Smaxv.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.CmeqReg.framesOk :
    Forms.VectorArithmetic.CmeqReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedScalar.framesOk :
    Forms.VectorArithmetic.SqdmlslIndexedScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmtstScalar.framesOk :
    Forms.VectorArithmetic.CmtstScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.ShlVector.framesOk :
    Forms.VectorArithmetic.ShlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmulhElementScalar.framesOk :
    Forms.VectorArithmetic.SqdmulhElementScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.AddScalar.framesOk :
    Forms.VectorArithmetic.AddScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Saddw.framesOk :
    Forms.VectorArithmetic.Saddw.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UsqaddScalar.framesOk :
    Forms.VectorArithmetic.UsqaddScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrshlVector.framesOk :
    Forms.VectorArithmetic.SqrshlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.SmlalVector.framesOk :
    Forms.VectorArithmetic.SmlalVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqaddScalar.framesOk :
    Forms.VectorArithmetic.SqaddScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SmullVector.framesOk :
    Forms.VectorArithmetic.SmullVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqabsScalar.framesOk :
    Forms.VectorArithmetic.SqabsScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshrnScalar.framesOk :
    Forms.VectorArithmetic.SqshrnScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqshrunScalar.framesOk :
    Forms.VectorArithmetic.SqshrunScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UqrshlVector.framesOk :
    Forms.VectorArithmetic.UqrshlVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.AddpScalar.framesOk :
    Forms.VectorArithmetic.AddpScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Usubw.framesOk :
    Forms.VectorArithmetic.Usubw.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UhsubVector.framesOk :
    Forms.VectorArithmetic.UhsubVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SudotElement.framesOk :
    Forms.VectorArithmetic.SudotElement.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqrdmlshElementScalar.framesOk :
    Forms.VectorArithmetic.SqrdmlshElementScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame Forms.VectorArithmetic.SaturatingResult.qc_frames

theorem Forms.VectorArithmetic.SqshlImmediateVector.framesOk :
    Forms.VectorArithmetic.SqshlImmediateVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Ursqrte.framesOk :
    Forms.VectorArithmetic.Ursqrte.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.ShsubVector.framesOk :
    Forms.VectorArithmetic.ShsubVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.CmgeRegScalar.framesOk :
    Forms.VectorArithmetic.CmgeRegScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SuqaddVector.framesOk :
    Forms.VectorArithmetic.SuqaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Xtn.framesOk :
    Forms.VectorArithmetic.Xtn.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.SqdmlslVector.framesOk :
    Forms.VectorArithmetic.SqdmlslVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Uaddw.framesOk :
    Forms.VectorArithmetic.Uaddw.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.Usmmla.framesOk :
    Forms.VectorArithmetic.Usmmla.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UhaddVector.framesOk :
    Forms.VectorArithmetic.UhaddVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.UshrVector.framesOk :
    Forms.VectorArithmetic.UshrVector.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.VectorArithmetic.NegScalar.framesOk :
    Forms.VectorArithmetic.NegScalar.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
