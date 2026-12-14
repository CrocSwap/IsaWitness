module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.CallArgs.Table

/-! Consolidated `callArgs_ok` for VectorArithmetic chunk 1 (D906 cheap shape). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Forms.Kit.CallArgs.Rules
open IsaWitness.Forms.Kit.CallArgs.Walk
public section

theorem Forms.VectorArithmetic.UqshlVector.callArgs_ok :
    Forms.VectorArithmetic.UqshlVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UqaddScalar.callArgs_ok :
    Forms.VectorArithmetic.UqaddScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqnegVector.callArgs_ok :
    Forms.VectorArithmetic.SqnegVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmlalVector.callArgs_ok :
    Forms.VectorArithmetic.SqdmlalVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Cls.callArgs_ok :
    Forms.VectorArithmetic.Cls.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Uaddl.callArgs_ok :
    Forms.VectorArithmetic.Uaddl.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UrshrScalar.callArgs_ok :
    Forms.VectorArithmetic.UrshrScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SrhaddVector.callArgs_ok :
    Forms.VectorArithmetic.SrhaddVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Smaxv.callArgs_ok :
    Forms.VectorArithmetic.Smaxv.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmeqReg.callArgs_ok :
    Forms.VectorArithmetic.CmeqReg.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedScalar.callArgs_ok :
    Forms.VectorArithmetic.SqdmlslIndexedScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmtstScalar.callArgs_ok :
    Forms.VectorArithmetic.CmtstScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.ShlVector.callArgs_ok :
    Forms.VectorArithmetic.ShlVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmulhElementScalar.callArgs_ok :
    Forms.VectorArithmetic.SqdmulhElementScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.AddScalar.callArgs_ok :
    Forms.VectorArithmetic.AddScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Saddw.callArgs_ok :
    Forms.VectorArithmetic.Saddw.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UsqaddScalar.callArgs_ok :
    Forms.VectorArithmetic.UsqaddScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrshlVector.callArgs_ok :
    Forms.VectorArithmetic.SqrshlVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SmlalVector.callArgs_ok :
    Forms.VectorArithmetic.SmlalVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqaddScalar.callArgs_ok :
    Forms.VectorArithmetic.SqaddScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SmullVector.callArgs_ok :
    Forms.VectorArithmetic.SmullVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqabsScalar.callArgs_ok :
    Forms.VectorArithmetic.SqabsScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqshrnScalar.callArgs_ok :
    Forms.VectorArithmetic.SqshrnScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqshrunScalar.callArgs_ok :
    Forms.VectorArithmetic.SqshrunScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UqrshlVector.callArgs_ok :
    Forms.VectorArithmetic.UqrshlVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.AddpScalar.callArgs_ok :
    Forms.VectorArithmetic.AddpScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Usubw.callArgs_ok :
    Forms.VectorArithmetic.Usubw.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UhsubVector.callArgs_ok :
    Forms.VectorArithmetic.UhsubVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SudotElement.callArgs_ok :
    Forms.VectorArithmetic.SudotElement.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrdmlshElementScalar.callArgs_ok :
    Forms.VectorArithmetic.SqrdmlshElementScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqshlImmediateVector.callArgs_ok :
    Forms.VectorArithmetic.SqshlImmediateVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Ursqrte.callArgs_ok :
    Forms.VectorArithmetic.Ursqrte.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.ShsubVector.callArgs_ok :
    Forms.VectorArithmetic.ShsubVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmgeRegScalar.callArgs_ok :
    Forms.VectorArithmetic.CmgeRegScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SuqaddVector.callArgs_ok :
    Forms.VectorArithmetic.SuqaddVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Xtn.callArgs_ok :
    Forms.VectorArithmetic.Xtn.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmlslVector.callArgs_ok :
    Forms.VectorArithmetic.SqdmlslVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Uaddw.callArgs_ok :
    Forms.VectorArithmetic.Uaddw.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Usmmla.callArgs_ok :
    Forms.VectorArithmetic.Usmmla.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UhaddVector.callArgs_ok :
    Forms.VectorArithmetic.UhaddVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UshrVector.callArgs_ok :
    Forms.VectorArithmetic.UshrVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.NegScalar.callArgs_ok :
    Forms.VectorArithmetic.NegScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SuqaddScalar.callArgs_ok :
    Forms.VectorArithmetic.SuqaddScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.MlsVector.callArgs_ok :
    Forms.VectorArithmetic.MlsVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqxtnScalar.callArgs_ok :
    Forms.VectorArithmetic.SqxtnScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Sminv.callArgs_ok :
    Forms.VectorArithmetic.Sminv.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UdotElement.callArgs_ok :
    Forms.VectorArithmetic.UdotElement.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SshlVector.callArgs_ok :
    Forms.VectorArithmetic.SshlVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrshrunVector.callArgs_ok :
    Forms.VectorArithmetic.SqrshrunVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmeqZeroScalar.callArgs_ok :
    Forms.VectorArithmetic.CmeqZeroScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Saddlv.callArgs_ok :
    Forms.VectorArithmetic.Saddlv.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrdmulhVector.callArgs_ok :
    Forms.VectorArithmetic.SqrdmulhVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Rev32.callArgs_ok :
    Forms.VectorArithmetic.Rev32.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UrshrVector.callArgs_ok :
    Forms.VectorArithmetic.UrshrVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SmullElement.callArgs_ok :
    Forms.VectorArithmetic.SmullElement.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmlslScalar.callArgs_ok :
    Forms.VectorArithmetic.SqdmlslScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UrhaddVector.callArgs_ok :
    Forms.VectorArithmetic.UrhaddVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmgtRegScalar.callArgs_ok :
    Forms.VectorArithmetic.CmgtRegScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.MulVector.callArgs_ok :
    Forms.VectorArithmetic.MulVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.ShaddVector.callArgs_ok :
    Forms.VectorArithmetic.ShaddVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.ShlScalar.callArgs_ok :
    Forms.VectorArithmetic.ShlScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SabaVector.callArgs_ok :
    Forms.VectorArithmetic.SabaVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.MulElement.callArgs_ok :
    Forms.VectorArithmetic.MulElement.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UmaxVector.callArgs_ok :
    Forms.VectorArithmetic.UmaxVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmleZero.callArgs_ok :
    Forms.VectorArithmetic.CmleZero.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UrsraVector.callArgs_ok :
    Forms.VectorArithmetic.UrsraVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrdmlshElementVector.callArgs_ok :
    Forms.VectorArithmetic.SqrdmlshElementVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrshrunScalar.callArgs_ok :
    Forms.VectorArithmetic.SqrshrunScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Smaxp.callArgs_ok :
    Forms.VectorArithmetic.Smaxp.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Shll.callArgs_ok :
    Forms.VectorArithmetic.Shll.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UrshlVector.callArgs_ok :
    Forms.VectorArithmetic.UrshlVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UqaddVector.callArgs_ok :
    Forms.VectorArithmetic.UqaddVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UshlScalar.callArgs_ok :
    Forms.VectorArithmetic.UshlScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Uaddlp.callArgs_ok :
    Forms.VectorArithmetic.Uaddlp.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Addv.callArgs_ok :
    Forms.VectorArithmetic.Addv.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Usubl.callArgs_ok :
    Forms.VectorArithmetic.Usubl.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

end
end IsaWitness.Forms.Impl
