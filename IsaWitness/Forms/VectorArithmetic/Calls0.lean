module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Calls.Table
public import IsaWitness.Forms.VectorArithmetic.Table1

/-! Coalesced Calls facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.VectorArithmetic.UsdotElement.calls_ok :
    Forms.VectorArithmetic.UsdotElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UsdotElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshrnVector.calls_ok :
    Forms.VectorArithmetic.SqshrnVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshrnVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Ushl.calls_ok :
    Forms.VectorArithmetic.Ushl.data.AllProgs (·.Calls Forms.VectorArithmetic.Ushl.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmlahElementVector.calls_ok :
    Forms.VectorArithmetic.SqrdmlahElementVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlahElementVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqshlScalar.calls_ok :
    Forms.VectorArithmetic.UqshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SshrVector.calls_ok :
    Forms.VectorArithmetic.SshrVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SshrVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UabdVector.calls_ok :
    Forms.VectorArithmetic.UabdVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UabdVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmulhElementVector.calls_ok :
    Forms.VectorArithmetic.SqrdmulhElementVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmulhElementVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshluImmediateScalar.calls_ok :
    Forms.VectorArithmetic.SqshluImmediateScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshluImmediateScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrshrnVector.calls_ok :
    Forms.VectorArithmetic.SqrshrnVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrshrnVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Saddl.calls_ok :
    Forms.VectorArithmetic.Saddl.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Saddl.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Ssubw.calls_ok :
    Forms.VectorArithmetic.Ssubw.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Ssubw.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UmlslElement.calls_ok :
    Forms.VectorArithmetic.UmlslElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UmlslElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Uadalp.calls_ok :
    Forms.VectorArithmetic.Uadalp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Uadalp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.MlsElement.calls_ok :
    Forms.VectorArithmetic.MlsElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.MlsElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SubScalar.calls_ok :
    Forms.VectorArithmetic.SubScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SubScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SminVector.calls_ok :
    Forms.VectorArithmetic.SminVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SminVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UshrScalar.calls_ok :
    Forms.VectorArithmetic.UshrScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UshrScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Umaxv.calls_ok :
    Forms.VectorArithmetic.Umaxv.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Umaxv.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqxtnScalar.calls_ok :
    Forms.VectorArithmetic.UqxtnScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqxtnScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Ummla.calls_ok :
    Forms.VectorArithmetic.Ummla.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Ummla.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Clz.calls_ok :
    Forms.VectorArithmetic.Clz.data.AllProgs (·.Calls Forms.VectorArithmetic.Clz.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Sadalp.calls_ok :
    Forms.VectorArithmetic.Sadalp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Sadalp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SdotElement.calls_ok :
    Forms.VectorArithmetic.SdotElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SdotElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SliVector.calls_ok :
    Forms.VectorArithmetic.SliVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SliVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Subhn.calls_ok :
    Forms.VectorArithmetic.Subhn.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Subhn.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SabdVector.calls_ok :
    Forms.VectorArithmetic.SabdVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SabdVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UminVector.calls_ok :
    Forms.VectorArithmetic.UminVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UminVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Shrn.calls_ok :
    Forms.VectorArithmetic.Shrn.data.AllProgs (·.Calls Forms.VectorArithmetic.Shrn.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SmaxVector.calls_ok :
    Forms.VectorArithmetic.SmaxVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SmaxVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmlahVector.calls_ok :
    Forms.VectorArithmetic.SqrdmlahVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlahVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqabsVector.calls_ok :
    Forms.VectorArithmetic.SqabsVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqabsVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SmlalElement.calls_ok :
    Forms.VectorArithmetic.SmlalElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SmlalElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmulhScalar.calls_ok :
    Forms.VectorArithmetic.SqrdmulhScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmulhScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UabdlVector.calls_ok :
    Forms.VectorArithmetic.UabdlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UabdlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmulhVector.calls_ok :
    Forms.VectorArithmetic.SqdmulhVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmulhVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.AddpVector.calls_ok :
    Forms.VectorArithmetic.AddpVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.AddpVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UabaVector.calls_ok :
    Forms.VectorArithmetic.UabaVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UabaVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UsqaddVector.calls_ok :
    Forms.VectorArithmetic.UsqaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UsqaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqxtnVector.calls_ok :
    Forms.VectorArithmetic.SqxtnVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqxtnVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SmlslVector.calls_ok :
    Forms.VectorArithmetic.SmlslVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SmlslVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SrshlScalar.calls_ok :
    Forms.VectorArithmetic.SrshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SrshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Rsubhn.calls_ok :
    Forms.VectorArithmetic.Rsubhn.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Rsubhn.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Rbit.calls_ok :
    Forms.VectorArithmetic.Rbit.data.AllProgs (·.Calls Forms.VectorArithmetic.Rbit.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqsubScalar.calls_ok :
    Forms.VectorArithmetic.UqsubScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqsubScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqrshrnScalar.calls_ok :
    Forms.VectorArithmetic.UqrshrnScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqrshrnScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Addhn.calls_ok :
    Forms.VectorArithmetic.Addhn.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Addhn.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.MlaElement.calls_ok :
    Forms.VectorArithmetic.MlaElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.MlaElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmhsScalar.calls_ok :
    Forms.VectorArithmetic.CmhsScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmhsScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqshlImmediateScalar.calls_ok :
    Forms.VectorArithmetic.UqshlImmediateScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqshlImmediateScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmlahScalar.calls_ok :
    Forms.VectorArithmetic.SqrdmlahScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlahScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.AbsVector.calls_ok :
    Forms.VectorArithmetic.AbsVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.AbsVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqshrnScalar.calls_ok :
    Forms.VectorArithmetic.UqshrnScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqshrnScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Cnt.calls_ok :
    Forms.VectorArithmetic.Cnt.data.AllProgs (·.Calls Forms.VectorArithmetic.Cnt.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmulhScalar.calls_ok :
    Forms.VectorArithmetic.SqdmulhScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmulhScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SshrScalar.calls_ok :
    Forms.VectorArithmetic.SshrScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SshrScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SmlslElement.calls_ok :
    Forms.VectorArithmetic.SmlslElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SmlslElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Sshll.calls_ok :
    Forms.VectorArithmetic.Sshll.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Sshll.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UmlalElement.calls_ok :
    Forms.VectorArithmetic.UmlalElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UmlalElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgtZeroScalar.calls_ok :
    Forms.VectorArithmetic.CmgtZeroScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgtZeroScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SabalVector.calls_ok :
    Forms.VectorArithmetic.SabalVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SabalVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmullIndexedScalar.calls_ok :
    Forms.VectorArithmetic.SqdmullIndexedScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmullIndexedScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Rshrn.calls_ok :
    Forms.VectorArithmetic.Rshrn.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Rshrn.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgeZero.calls_ok :
    Forms.VectorArithmetic.CmgeZero.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgeZero.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Rev64.calls_ok :
    Forms.VectorArithmetic.Rev64.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Rev64.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Ushll.calls_ok :
    Forms.VectorArithmetic.Ushll.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Ushll.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Rev16.calls_ok :
    Forms.VectorArithmetic.Rev16.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Rev16.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UsraVector.calls_ok :
    Forms.VectorArithmetic.UsraVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UsraVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmlahElementScalar.calls_ok :
    Forms.VectorArithmetic.SqrdmlahElementScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlahElementScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqxtnVector.calls_ok :
    Forms.VectorArithmetic.UqxtnVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqxtnVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SrshrVector.calls_ok :
    Forms.VectorArithmetic.SrshrVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SrshrVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SriScalar.calls_ok :
    Forms.VectorArithmetic.SriScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SriScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqaddVector.calls_ok :
    Forms.VectorArithmetic.SqaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SrsraVector.calls_ok :
    Forms.VectorArithmetic.SrsraVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SrsraVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmullScalar.calls_ok :
    Forms.VectorArithmetic.SqdmullScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmullScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqshlVector.calls_ok :
    Forms.VectorArithmetic.UqshlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqshlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqaddScalar.calls_ok :
    Forms.VectorArithmetic.UqaddScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqaddScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqnegVector.calls_ok :
    Forms.VectorArithmetic.SqnegVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqnegVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlalVector.calls_ok :
    Forms.VectorArithmetic.SqdmlalVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlalVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Cls.calls_ok :
    Forms.VectorArithmetic.Cls.data.AllProgs (·.Calls Forms.VectorArithmetic.Cls.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Uaddl.calls_ok :
    Forms.VectorArithmetic.Uaddl.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Uaddl.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UrshrScalar.calls_ok :
    Forms.VectorArithmetic.UrshrScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UrshrScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SrhaddVector.calls_ok :
    Forms.VectorArithmetic.SrhaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SrhaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Smaxv.calls_ok :
    Forms.VectorArithmetic.Smaxv.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Smaxv.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmeqReg.calls_ok :
    Forms.VectorArithmetic.CmeqReg.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmeqReg.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedScalar.calls_ok :
    Forms.VectorArithmetic.SqdmlslIndexedScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlslIndexedScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmtstScalar.calls_ok :
    Forms.VectorArithmetic.CmtstScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmtstScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.ShlVector.calls_ok :
    Forms.VectorArithmetic.ShlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.ShlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmulhElementScalar.calls_ok :
    Forms.VectorArithmetic.SqdmulhElementScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmulhElementScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.AddScalar.calls_ok :
    Forms.VectorArithmetic.AddScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.AddScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Saddw.calls_ok :
    Forms.VectorArithmetic.Saddw.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Saddw.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UsqaddScalar.calls_ok :
    Forms.VectorArithmetic.UsqaddScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UsqaddScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrshlVector.calls_ok :
    Forms.VectorArithmetic.SqrshlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrshlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SmlalVector.calls_ok :
    Forms.VectorArithmetic.SmlalVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SmlalVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqaddScalar.calls_ok :
    Forms.VectorArithmetic.SqaddScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqaddScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SmullVector.calls_ok :
    Forms.VectorArithmetic.SmullVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SmullVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqabsScalar.calls_ok :
    Forms.VectorArithmetic.SqabsScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqabsScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshrnScalar.calls_ok :
    Forms.VectorArithmetic.SqshrnScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshrnScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshrunScalar.calls_ok :
    Forms.VectorArithmetic.SqshrunScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshrunScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqrshlVector.calls_ok :
    Forms.VectorArithmetic.UqrshlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqrshlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.AddpScalar.calls_ok :
    Forms.VectorArithmetic.AddpScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.AddpScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Usubw.calls_ok :
    Forms.VectorArithmetic.Usubw.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Usubw.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UhsubVector.calls_ok :
    Forms.VectorArithmetic.UhsubVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UhsubVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SudotElement.calls_ok :
    Forms.VectorArithmetic.SudotElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SudotElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmlshElementScalar.calls_ok :
    Forms.VectorArithmetic.SqrdmlshElementScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlshElementScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshlImmediateVector.calls_ok :
    Forms.VectorArithmetic.SqshlImmediateVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshlImmediateVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Ursqrte.calls_ok :
    Forms.VectorArithmetic.Ursqrte.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Ursqrte.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.ShsubVector.calls_ok :
    Forms.VectorArithmetic.ShsubVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.ShsubVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgeRegScalar.calls_ok :
    Forms.VectorArithmetic.CmgeRegScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgeRegScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SuqaddVector.calls_ok :
    Forms.VectorArithmetic.SuqaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SuqaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Xtn.calls_ok :
    Forms.VectorArithmetic.Xtn.data.AllProgs (·.Calls Forms.VectorArithmetic.Xtn.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlslVector.calls_ok :
    Forms.VectorArithmetic.SqdmlslVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlslVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Uaddw.calls_ok :
    Forms.VectorArithmetic.Uaddw.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Uaddw.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Usmmla.calls_ok :
    Forms.VectorArithmetic.Usmmla.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Usmmla.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UhaddVector.calls_ok :
    Forms.VectorArithmetic.UhaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UhaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UshrVector.calls_ok :
    Forms.VectorArithmetic.UshrVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UshrVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.NegScalar.calls_ok :
    Forms.VectorArithmetic.NegScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.NegScalar.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
