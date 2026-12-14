module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.CallArgs.Table

/-! Consolidated `callArgs_ok` for VectorArithmetic chunk 2 (D906 cheap shape). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Forms.Kit.CallArgs.Rules
open IsaWitness.Forms.Kit.CallArgs.Walk
public section

theorem Forms.VectorArithmetic.Cmhs.callArgs_ok :
    Forms.VectorArithmetic.Cmhs.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UabalVector.callArgs_ok :
    Forms.VectorArithmetic.UabalVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UdotVector.callArgs_ok :
    Forms.VectorArithmetic.UdotVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedScalar.callArgs_ok :
    Forms.VectorArithmetic.SqdmlalIndexedScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.PmulVector.callArgs_ok :
    Forms.VectorArithmetic.PmulVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrdmlshVector.callArgs_ok :
    Forms.VectorArithmetic.SqrdmlshVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmgeZeroScalar.callArgs_ok :
    Forms.VectorArithmetic.CmgeZeroScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqshlVector.callArgs_ok :
    Forms.VectorArithmetic.SqshlVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Cmhi.callArgs_ok :
    Forms.VectorArithmetic.Cmhi.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqxtunVector.callArgs_ok :
    Forms.VectorArithmetic.SqxtunVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.AddVector.callArgs_ok :
    Forms.VectorArithmetic.AddVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SabdlVector.callArgs_ok :
    Forms.VectorArithmetic.SabdlVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UmlslVector.callArgs_ok :
    Forms.VectorArithmetic.UmlslVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrdmulhElementScalar.callArgs_ok :
    Forms.VectorArithmetic.SqrdmulhElementScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Uminv.callArgs_ok :
    Forms.VectorArithmetic.Uminv.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Cmtst.callArgs_ok :
    Forms.VectorArithmetic.Cmtst.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqshlImmediateScalar.callArgs_ok :
    Forms.VectorArithmetic.SqshlImmediateScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SubVector.callArgs_ok :
    Forms.VectorArithmetic.SubVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.AbsScalar.callArgs_ok :
    Forms.VectorArithmetic.AbsScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UrshlScalar.callArgs_ok :
    Forms.VectorArithmetic.UrshlScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Uminp.callArgs_ok :
    Forms.VectorArithmetic.Uminp.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SrshlVector.callArgs_ok :
    Forms.VectorArithmetic.SrshlVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UqshlImmediateVector.callArgs_ok :
    Forms.VectorArithmetic.UqshlImmediateVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UsraScalar.callArgs_ok :
    Forms.VectorArithmetic.UsraScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmhiScalar.callArgs_ok :
    Forms.VectorArithmetic.CmhiScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmgtReg.callArgs_ok :
    Forms.VectorArithmetic.CmgtReg.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.MlaVector.callArgs_ok :
    Forms.VectorArithmetic.MlaVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Raddhn.callArgs_ok :
    Forms.VectorArithmetic.Raddhn.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UqrshlScalar.callArgs_ok :
    Forms.VectorArithmetic.UqrshlScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SliScalar.callArgs_ok :
    Forms.VectorArithmetic.SliScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Ssubl.callArgs_ok :
    Forms.VectorArithmetic.Ssubl.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Smmla.callArgs_ok :
    Forms.VectorArithmetic.Smmla.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Saddlp.callArgs_ok :
    Forms.VectorArithmetic.Saddlp.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmltZero.callArgs_ok :
    Forms.VectorArithmetic.CmltZero.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmulhElementVector.callArgs_ok :
    Forms.VectorArithmetic.SqdmulhElementVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqsubVector.callArgs_ok :
    Forms.VectorArithmetic.SqsubVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqxtunScalar.callArgs_ok :
    Forms.VectorArithmetic.SqxtunScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UrsraScalar.callArgs_ok :
    Forms.VectorArithmetic.UrsraScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmeqRegScalar.callArgs_ok :
    Forms.VectorArithmetic.CmeqRegScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmullIndexedVector.callArgs_ok :
    Forms.VectorArithmetic.SqdmullIndexedVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmgeReg.callArgs_ok :
    Forms.VectorArithmetic.CmgeReg.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SsraScalar.callArgs_ok :
    Forms.VectorArithmetic.SsraScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedVector.callArgs_ok :
    Forms.VectorArithmetic.SqdmlslIndexedVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Sminp.callArgs_ok :
    Forms.VectorArithmetic.Sminp.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.NegVector.callArgs_ok :
    Forms.VectorArithmetic.NegVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmlalScalar.callArgs_ok :
    Forms.VectorArithmetic.SqdmlalScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrshrnScalar.callArgs_ok :
    Forms.VectorArithmetic.SqrshrnScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Urecpe.callArgs_ok :
    Forms.VectorArithmetic.Urecpe.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UqshrnVector.callArgs_ok :
    Forms.VectorArithmetic.UqshrnVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqshlScalar.callArgs_ok :
    Forms.VectorArithmetic.SqshlScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqshluImmediateVector.callArgs_ok :
    Forms.VectorArithmetic.SqshluImmediateVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SdotVector.callArgs_ok :
    Forms.VectorArithmetic.SdotVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmeqZero.callArgs_ok :
    Forms.VectorArithmetic.CmeqZero.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqnegScalar.callArgs_ok :
    Forms.VectorArithmetic.SqnegScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UqsubVector.callArgs_ok :
    Forms.VectorArithmetic.UqsubVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrshlScalar.callArgs_ok :
    Forms.VectorArithmetic.SqrshlScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SsraVector.callArgs_ok :
    Forms.VectorArithmetic.SsraVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmgtZero.callArgs_ok :
    Forms.VectorArithmetic.CmgtZero.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UmullElement.callArgs_ok :
    Forms.VectorArithmetic.UmullElement.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmullVector.callArgs_ok :
    Forms.VectorArithmetic.SqdmullVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqrdmlshScalar.callArgs_ok :
    Forms.VectorArithmetic.SqrdmlshScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqsubScalar.callArgs_ok :
    Forms.VectorArithmetic.SqsubScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqshrunVector.callArgs_ok :
    Forms.VectorArithmetic.SqshrunVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedVector.callArgs_ok :
    Forms.VectorArithmetic.SqdmlalIndexedVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmleZeroScalar.callArgs_ok :
    Forms.VectorArithmetic.CmleZeroScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SriVector.callArgs_ok :
    Forms.VectorArithmetic.SriVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UmullVector.callArgs_ok :
    Forms.VectorArithmetic.UmullVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SshlScalar.callArgs_ok :
    Forms.VectorArithmetic.SshlScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SrsraScalar.callArgs_ok :
    Forms.VectorArithmetic.SrsraScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UqrshrnVector.callArgs_ok :
    Forms.VectorArithmetic.UqrshrnVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Uaddlv.callArgs_ok :
    Forms.VectorArithmetic.Uaddlv.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.SrshrScalar.callArgs_ok :
    Forms.VectorArithmetic.SrshrScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UsdotVector.callArgs_ok :
    Forms.VectorArithmetic.UsdotVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.Umaxp.callArgs_ok :
    Forms.VectorArithmetic.Umaxp.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.UmlalVector.callArgs_ok :
    Forms.VectorArithmetic.UmlalVector.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.VectorArithmetic.CmltZeroScalar.callArgs_ok :
    Forms.VectorArithmetic.CmltZeroScalar.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

end
end IsaWitness.Forms.Impl
