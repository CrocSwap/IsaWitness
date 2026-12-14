module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.CallArgs.Table

/-! Consolidated `callArgs_ok` for VectorArithmetic chunk 0 (D906 cheap shape). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Forms.Kit.CallArgs.Rules
open IsaWitness.Forms.Kit.CallArgs.Walk
public section

theorem Forms.VectorArithmetic.UsdotElement.callArgs_ok :
    Forms.VectorArithmetic.UsdotElement.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqshrnVector.callArgs_ok :
    Forms.VectorArithmetic.SqshrnVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Ushl.callArgs_ok :
    Forms.VectorArithmetic.Ushl.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrdmlahElementVector.callArgs_ok :
    Forms.VectorArithmetic.SqrdmlahElementVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UqshlScalar.callArgs_ok :
    Forms.VectorArithmetic.UqshlScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SshrVector.callArgs_ok :
    Forms.VectorArithmetic.SshrVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UabdVector.callArgs_ok :
    Forms.VectorArithmetic.UabdVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrdmulhElementVector.callArgs_ok :
    Forms.VectorArithmetic.SqrdmulhElementVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqshluImmediateScalar.callArgs_ok :
    Forms.VectorArithmetic.SqshluImmediateScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrshrnVector.callArgs_ok :
    Forms.VectorArithmetic.SqrshrnVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Saddl.callArgs_ok :
    Forms.VectorArithmetic.Saddl.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Ssubw.callArgs_ok :
    Forms.VectorArithmetic.Ssubw.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UmlslElement.callArgs_ok :
    Forms.VectorArithmetic.UmlslElement.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Uadalp.callArgs_ok :
    Forms.VectorArithmetic.Uadalp.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.MlsElement.callArgs_ok :
    Forms.VectorArithmetic.MlsElement.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SubScalar.callArgs_ok :
    Forms.VectorArithmetic.SubScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SminVector.callArgs_ok :
    Forms.VectorArithmetic.SminVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UshrScalar.callArgs_ok :
    Forms.VectorArithmetic.UshrScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Umaxv.callArgs_ok :
    Forms.VectorArithmetic.Umaxv.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UqxtnScalar.callArgs_ok :
    Forms.VectorArithmetic.UqxtnScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Ummla.callArgs_ok :
    Forms.VectorArithmetic.Ummla.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Clz.callArgs_ok :
    Forms.VectorArithmetic.Clz.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Sadalp.callArgs_ok :
    Forms.VectorArithmetic.Sadalp.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SdotElement.callArgs_ok :
    Forms.VectorArithmetic.SdotElement.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SliVector.callArgs_ok :
    Forms.VectorArithmetic.SliVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Subhn.callArgs_ok :
    Forms.VectorArithmetic.Subhn.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SabdVector.callArgs_ok :
    Forms.VectorArithmetic.SabdVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UminVector.callArgs_ok :
    Forms.VectorArithmetic.UminVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Shrn.callArgs_ok :
    Forms.VectorArithmetic.Shrn.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SmaxVector.callArgs_ok :
    Forms.VectorArithmetic.SmaxVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrdmlahVector.callArgs_ok :
    Forms.VectorArithmetic.SqrdmlahVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqabsVector.callArgs_ok :
    Forms.VectorArithmetic.SqabsVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SmlalElement.callArgs_ok :
    Forms.VectorArithmetic.SmlalElement.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrdmulhScalar.callArgs_ok :
    Forms.VectorArithmetic.SqrdmulhScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UabdlVector.callArgs_ok :
    Forms.VectorArithmetic.UabdlVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmulhVector.callArgs_ok :
    Forms.VectorArithmetic.SqdmulhVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.AddpVector.callArgs_ok :
    Forms.VectorArithmetic.AddpVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UabaVector.callArgs_ok :
    Forms.VectorArithmetic.UabaVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UsqaddVector.callArgs_ok :
    Forms.VectorArithmetic.UsqaddVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqxtnVector.callArgs_ok :
    Forms.VectorArithmetic.SqxtnVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SmlslVector.callArgs_ok :
    Forms.VectorArithmetic.SmlslVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SrshlScalar.callArgs_ok :
    Forms.VectorArithmetic.SrshlScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Rsubhn.callArgs_ok :
    Forms.VectorArithmetic.Rsubhn.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Rbit.callArgs_ok :
    Forms.VectorArithmetic.Rbit.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UqsubScalar.callArgs_ok :
    Forms.VectorArithmetic.UqsubScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UqrshrnScalar.callArgs_ok :
    Forms.VectorArithmetic.UqrshrnScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Addhn.callArgs_ok :
    Forms.VectorArithmetic.Addhn.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.MlaElement.callArgs_ok :
    Forms.VectorArithmetic.MlaElement.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmhsScalar.callArgs_ok :
    Forms.VectorArithmetic.CmhsScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UqshlImmediateScalar.callArgs_ok :
    Forms.VectorArithmetic.UqshlImmediateScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrdmlahScalar.callArgs_ok :
    Forms.VectorArithmetic.SqrdmlahScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.AbsVector.callArgs_ok :
    Forms.VectorArithmetic.AbsVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UqshrnScalar.callArgs_ok :
    Forms.VectorArithmetic.UqshrnScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Cnt.callArgs_ok :
    Forms.VectorArithmetic.Cnt.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmulhScalar.callArgs_ok :
    Forms.VectorArithmetic.SqdmulhScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SshrScalar.callArgs_ok :
    Forms.VectorArithmetic.SshrScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SmlslElement.callArgs_ok :
    Forms.VectorArithmetic.SmlslElement.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Sshll.callArgs_ok :
    Forms.VectorArithmetic.Sshll.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UmlalElement.callArgs_ok :
    Forms.VectorArithmetic.UmlalElement.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmgtZeroScalar.callArgs_ok :
    Forms.VectorArithmetic.CmgtZeroScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SabalVector.callArgs_ok :
    Forms.VectorArithmetic.SabalVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmullIndexedScalar.callArgs_ok :
    Forms.VectorArithmetic.SqdmullIndexedScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Rshrn.callArgs_ok :
    Forms.VectorArithmetic.Rshrn.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmgeZero.callArgs_ok :
    Forms.VectorArithmetic.CmgeZero.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Rev64.callArgs_ok :
    Forms.VectorArithmetic.Rev64.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Ushll.callArgs_ok :
    Forms.VectorArithmetic.Ushll.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Rev16.callArgs_ok :
    Forms.VectorArithmetic.Rev16.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UsraVector.callArgs_ok :
    Forms.VectorArithmetic.UsraVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrdmlahElementScalar.callArgs_ok :
    Forms.VectorArithmetic.SqrdmlahElementScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UqxtnVector.callArgs_ok :
    Forms.VectorArithmetic.UqxtnVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SrshrVector.callArgs_ok :
    Forms.VectorArithmetic.SrshrVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SriScalar.callArgs_ok :
    Forms.VectorArithmetic.SriScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqaddVector.callArgs_ok :
    Forms.VectorArithmetic.SqaddVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SrsraVector.callArgs_ok :
    Forms.VectorArithmetic.SrsraVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmullScalar.callArgs_ok :
    Forms.VectorArithmetic.SqdmullScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

end
end IsaWitness.Forms.Impl
