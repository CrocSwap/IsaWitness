module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Writes.Table
public import IsaWitness.Forms.VectorArithmetic.Table1

/-! Coalesced write-footprint facts (`writes_ok`, D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.VectorArithmetic.UsdotElement.writes_ok :
    Forms.VectorArithmetic.UsdotElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UsdotElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshrnVector.writes_ok :
    Forms.VectorArithmetic.SqshrnVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshrnVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Ushl.writes_ok :
    Forms.VectorArithmetic.Ushl.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Ushl.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmlahElementVector.writes_ok :
    Forms.VectorArithmetic.SqrdmlahElementVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlahElementVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqshlScalar.writes_ok :
    Forms.VectorArithmetic.UqshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SshrVector.writes_ok :
    Forms.VectorArithmetic.SshrVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SshrVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UabdVector.writes_ok :
    Forms.VectorArithmetic.UabdVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UabdVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmulhElementVector.writes_ok :
    Forms.VectorArithmetic.SqrdmulhElementVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmulhElementVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshluImmediateScalar.writes_ok :
    Forms.VectorArithmetic.SqshluImmediateScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshluImmediateScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrshrnVector.writes_ok :
    Forms.VectorArithmetic.SqrshrnVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrshrnVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Saddl.writes_ok :
    Forms.VectorArithmetic.Saddl.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Saddl.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Ssubw.writes_ok :
    Forms.VectorArithmetic.Ssubw.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Ssubw.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.UmlslElement.writes_ok :
    Forms.VectorArithmetic.UmlslElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UmlslElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Uadalp.writes_ok :
    Forms.VectorArithmetic.Uadalp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Uadalp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.MlsElement.writes_ok :
    Forms.VectorArithmetic.MlsElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.MlsElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SubScalar.writes_ok :
    Forms.VectorArithmetic.SubScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SubScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SminVector.writes_ok :
    Forms.VectorArithmetic.SminVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SminVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UshrScalar.writes_ok :
    Forms.VectorArithmetic.UshrScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UshrScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Umaxv.writes_ok :
    Forms.VectorArithmetic.Umaxv.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Umaxv.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqxtnScalar.writes_ok :
    Forms.VectorArithmetic.UqxtnScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqxtnScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Ummla.writes_ok :
    Forms.VectorArithmetic.Ummla.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Ummla.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Clz.writes_ok :
    Forms.VectorArithmetic.Clz.data.AllProgs (·.Writes Forms.VectorArithmetic.Clz.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Sadalp.writes_ok :
    Forms.VectorArithmetic.Sadalp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Sadalp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SdotElement.writes_ok :
    Forms.VectorArithmetic.SdotElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SdotElement.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.SliVector.writes_ok :
    Forms.VectorArithmetic.SliVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SliVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Subhn.writes_ok :
    Forms.VectorArithmetic.Subhn.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Subhn.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SabdVector.writes_ok :
    Forms.VectorArithmetic.SabdVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SabdVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UminVector.writes_ok :
    Forms.VectorArithmetic.UminVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UminVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Shrn.writes_ok :
    Forms.VectorArithmetic.Shrn.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Shrn.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SmaxVector.writes_ok :
    Forms.VectorArithmetic.SmaxVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SmaxVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmlahVector.writes_ok :
    Forms.VectorArithmetic.SqrdmlahVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlahVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqabsVector.writes_ok :
    Forms.VectorArithmetic.SqabsVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqabsVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SmlalElement.writes_ok :
    Forms.VectorArithmetic.SmlalElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SmlalElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmulhScalar.writes_ok :
    Forms.VectorArithmetic.SqrdmulhScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmulhScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UabdlVector.writes_ok :
    Forms.VectorArithmetic.UabdlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UabdlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmulhVector.writes_ok :
    Forms.VectorArithmetic.SqdmulhVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmulhVector.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.AddpVector.writes_ok :
    Forms.VectorArithmetic.AddpVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.AddpVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UabaVector.writes_ok :
    Forms.VectorArithmetic.UabaVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UabaVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UsqaddVector.writes_ok :
    Forms.VectorArithmetic.UsqaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UsqaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqxtnVector.writes_ok :
    Forms.VectorArithmetic.SqxtnVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqxtnVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SmlslVector.writes_ok :
    Forms.VectorArithmetic.SmlslVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SmlslVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SrshlScalar.writes_ok :
    Forms.VectorArithmetic.SrshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SrshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Rsubhn.writes_ok :
    Forms.VectorArithmetic.Rsubhn.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Rsubhn.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Rbit.writes_ok :
    Forms.VectorArithmetic.Rbit.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Rbit.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqsubScalar.writes_ok :
    Forms.VectorArithmetic.UqsubScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqsubScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqrshrnScalar.writes_ok :
    Forms.VectorArithmetic.UqrshrnScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqrshrnScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Addhn.writes_ok :
    Forms.VectorArithmetic.Addhn.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Addhn.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.MlaElement.writes_ok :
    Forms.VectorArithmetic.MlaElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.MlaElement.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.CmhsScalar.writes_ok :
    Forms.VectorArithmetic.CmhsScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmhsScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqshlImmediateScalar.writes_ok :
    Forms.VectorArithmetic.UqshlImmediateScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqshlImmediateScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmlahScalar.writes_ok :
    Forms.VectorArithmetic.SqrdmlahScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlahScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.AbsVector.writes_ok :
    Forms.VectorArithmetic.AbsVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.AbsVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqshrnScalar.writes_ok :
    Forms.VectorArithmetic.UqshrnScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqshrnScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Cnt.writes_ok :
    Forms.VectorArithmetic.Cnt.data.AllProgs (·.Writes Forms.VectorArithmetic.Cnt.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmulhScalar.writes_ok :
    Forms.VectorArithmetic.SqdmulhScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmulhScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SshrScalar.writes_ok :
    Forms.VectorArithmetic.SshrScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SshrScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SmlslElement.writes_ok :
    Forms.VectorArithmetic.SmlslElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SmlslElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Sshll.writes_ok :
    Forms.VectorArithmetic.Sshll.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Sshll.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UmlalElement.writes_ok :
    Forms.VectorArithmetic.UmlalElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UmlalElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgtZeroScalar.writes_ok :
    Forms.VectorArithmetic.CmgtZeroScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgtZeroScalar.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.SabalVector.writes_ok :
    Forms.VectorArithmetic.SabalVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SabalVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmullIndexedScalar.writes_ok :
    Forms.VectorArithmetic.SqdmullIndexedScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmullIndexedScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Rshrn.writes_ok :
    Forms.VectorArithmetic.Rshrn.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Rshrn.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgeZero.writes_ok :
    Forms.VectorArithmetic.CmgeZero.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgeZero.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Rev64.writes_ok :
    Forms.VectorArithmetic.Rev64.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Rev64.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Ushll.writes_ok :
    Forms.VectorArithmetic.Ushll.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Ushll.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Rev16.writes_ok :
    Forms.VectorArithmetic.Rev16.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Rev16.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UsraVector.writes_ok :
    Forms.VectorArithmetic.UsraVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UsraVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmlahElementScalar.writes_ok :
    Forms.VectorArithmetic.SqrdmlahElementScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlahElementScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqxtnVector.writes_ok :
    Forms.VectorArithmetic.UqxtnVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqxtnVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SrshrVector.writes_ok :
    Forms.VectorArithmetic.SrshrVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SrshrVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SriScalar.writes_ok :
    Forms.VectorArithmetic.SriScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SriScalar.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.SqaddVector.writes_ok :
    Forms.VectorArithmetic.SqaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SrsraVector.writes_ok :
    Forms.VectorArithmetic.SrsraVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SrsraVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmullScalar.writes_ok :
    Forms.VectorArithmetic.SqdmullScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmullScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqshlVector.writes_ok :
    Forms.VectorArithmetic.UqshlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqshlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqaddScalar.writes_ok :
    Forms.VectorArithmetic.UqaddScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqaddScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqnegVector.writes_ok :
    Forms.VectorArithmetic.SqnegVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqnegVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlalVector.writes_ok :
    Forms.VectorArithmetic.SqdmlalVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlalVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Cls.writes_ok :
    Forms.VectorArithmetic.Cls.data.AllProgs (·.Writes Forms.VectorArithmetic.Cls.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Uaddl.writes_ok :
    Forms.VectorArithmetic.Uaddl.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Uaddl.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UrshrScalar.writes_ok :
    Forms.VectorArithmetic.UrshrScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UrshrScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SrhaddVector.writes_ok :
    Forms.VectorArithmetic.SrhaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SrhaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Smaxv.writes_ok :
    Forms.VectorArithmetic.Smaxv.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Smaxv.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.CmeqReg.writes_ok :
    Forms.VectorArithmetic.CmeqReg.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmeqReg.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedScalar.writes_ok :
    Forms.VectorArithmetic.SqdmlslIndexedScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlslIndexedScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmtstScalar.writes_ok :
    Forms.VectorArithmetic.CmtstScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmtstScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.ShlVector.writes_ok :
    Forms.VectorArithmetic.ShlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.ShlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmulhElementScalar.writes_ok :
    Forms.VectorArithmetic.SqdmulhElementScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmulhElementScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.AddScalar.writes_ok :
    Forms.VectorArithmetic.AddScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.AddScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Saddw.writes_ok :
    Forms.VectorArithmetic.Saddw.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Saddw.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UsqaddScalar.writes_ok :
    Forms.VectorArithmetic.UsqaddScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UsqaddScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrshlVector.writes_ok :
    Forms.VectorArithmetic.SqrshlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrshlVector.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.SmlalVector.writes_ok :
    Forms.VectorArithmetic.SmlalVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SmlalVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqaddScalar.writes_ok :
    Forms.VectorArithmetic.SqaddScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqaddScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SmullVector.writes_ok :
    Forms.VectorArithmetic.SmullVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SmullVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqabsScalar.writes_ok :
    Forms.VectorArithmetic.SqabsScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqabsScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshrnScalar.writes_ok :
    Forms.VectorArithmetic.SqshrnScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshrnScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshrunScalar.writes_ok :
    Forms.VectorArithmetic.SqshrunScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshrunScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqrshlVector.writes_ok :
    Forms.VectorArithmetic.UqrshlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqrshlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.AddpScalar.writes_ok :
    Forms.VectorArithmetic.AddpScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.AddpScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Usubw.writes_ok :
    Forms.VectorArithmetic.Usubw.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Usubw.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UhsubVector.writes_ok :
    Forms.VectorArithmetic.UhsubVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UhsubVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SudotElement.writes_ok :
    Forms.VectorArithmetic.SudotElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SudotElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmlshElementScalar.writes_ok :
    Forms.VectorArithmetic.SqrdmlshElementScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlshElementScalar.data.writes) := by
  wk_walk


theorem Forms.VectorArithmetic.SqshlImmediateVector.writes_ok :
    Forms.VectorArithmetic.SqshlImmediateVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshlImmediateVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Ursqrte.writes_ok :
    Forms.VectorArithmetic.Ursqrte.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Ursqrte.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.ShsubVector.writes_ok :
    Forms.VectorArithmetic.ShsubVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.ShsubVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgeRegScalar.writes_ok :
    Forms.VectorArithmetic.CmgeRegScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgeRegScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SuqaddVector.writes_ok :
    Forms.VectorArithmetic.SuqaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SuqaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Xtn.writes_ok :
    Forms.VectorArithmetic.Xtn.data.AllProgs (·.Writes Forms.VectorArithmetic.Xtn.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlslVector.writes_ok :
    Forms.VectorArithmetic.SqdmlslVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlslVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Uaddw.writes_ok :
    Forms.VectorArithmetic.Uaddw.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Uaddw.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Usmmla.writes_ok :
    Forms.VectorArithmetic.Usmmla.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Usmmla.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UhaddVector.writes_ok :
    Forms.VectorArithmetic.UhaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UhaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UshrVector.writes_ok :
    Forms.VectorArithmetic.UshrVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UshrVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.NegScalar.writes_ok :
    Forms.VectorArithmetic.NegScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.NegScalar.data.writes) := by
  wk_walk


end
end IsaWitness.Forms.Impl
