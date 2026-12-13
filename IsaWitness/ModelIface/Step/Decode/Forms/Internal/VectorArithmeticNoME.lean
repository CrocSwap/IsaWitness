/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorResultNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorHalves.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorLanes.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.Arch.Interface.UserView

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView
open IsaWitness.Std.Forms.VectorArithmetic

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

theorem addVector_noME {real : Type} [SailReal real] (x : AddVector.Fields) (s : State)
    (ready : UserReady AddVector.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set AddVector.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set AddVector.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (AddVector.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    AddVector.decode_eq AddVector.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [AddVector.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

theorem addv_noME {real : Type} [SailReal real] (x : Addv.Fields) (s : State)
    (ready : UserReady Addv.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Addv.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Addv.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Addv.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Addv.decode_eq Addv.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Addv.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem cmeqReg_noME {real : Type} [SailReal real] (x : CmeqReg.Fields) (s : State)
    (ready : UserReady CmeqReg.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (CmeqReg.decodeSites x) {s with regs := Register.SEE.set CmeqReg.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (CmeqReg.decodeSites x) {s with regs := Register.SEE.set CmeqReg.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (CmeqReg.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := CmeqReg.decodeSites)
    CmeqReg.decode_eq CmeqReg.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [CmeqReg.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem cmeqZero_noME {real : Type} [SailReal real] (x : CmeqZero.Fields) (s : State)
    (ready : UserReady CmeqZero.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (CmeqZero.decodeSites x) {s with regs := Register.SEE.set CmeqZero.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (CmeqZero.decodeSites x) {s with regs := Register.SEE.set CmeqZero.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (CmeqZero.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := CmeqZero.decodeSites)
    CmeqZero.decode_eq CmeqZero.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [CmeqZero.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem cmgeZero_noME {real : Type} [SailReal real] (x : CmgeZero.Fields) (s : State)
    (ready : UserReady CmgeZero.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (CmgeZero.decodeSites x) {s with regs := Register.SEE.set CmgeZero.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (CmgeZero.decodeSites x) {s with regs := Register.SEE.set CmgeZero.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (CmgeZero.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := CmgeZero.decodeSites)
    CmgeZero.decode_eq CmgeZero.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [CmgeZero.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem cmhi_noME {real : Type} [SailReal real] (x : Cmhi.Fields) (s : State)
    (ready : UserReady Cmhi.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (Cmhi.decodeSites x) {s with regs := Register.SEE.set Cmhi.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (Cmhi.decodeSites x) {s with regs := Register.SEE.set Cmhi.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Cmhi.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := Cmhi.decodeSites)
    Cmhi.decode_eq Cmhi.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Cmhi.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem cmltZero_noME {real : Type} [SailReal real] (x : CmltZero.Fields) (s : State)
    (ready : UserReady CmltZero.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (CmltZero.decodeSites x) {s with regs := Register.SEE.set CmltZero.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (CmltZero.decodeSites x) {s with regs := Register.SEE.set CmltZero.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (CmltZero.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := CmltZero.decodeSites)
    CmltZero.decode_eq CmltZero.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [CmltZero.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem cnt_noME {real : Type} [SailReal real] (x : Cnt.Fields) (s : State)
    (ready : UserReady Cnt.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Cnt.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Cnt.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Cnt.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Cnt.decode_eq Cnt.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Cnt.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

theorem shlVector_noME {real : Type} [SailReal real] (x : ShlVector.Fields) (s : State)
    (ready : UserReady ShlVector.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set ShlVector.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set ShlVector.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (ShlVector.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    ShlVector.decode_eq ShlVector.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [ShlVector.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem umaxp_noME {real : Type} [SailReal real] (x : Umaxp.Fields) (s : State)
    (ready : UserReady Umaxp.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Umaxp.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Umaxp.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Umaxp.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Umaxp.decode_eq Umaxp.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Umaxp.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem ushll_noME {real : Type} [SailReal real] (x : Ushll.Fields) (s : State)
    (ready : UserReady Ushll.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ushll.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ushll.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Ushll.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Ushll.decode_eq Ushll.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Ushll.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem xtn_noME {real : Type} [SailReal real] (x : Xtn.Fields) (s : State)
    (ready : UserReady Xtn.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Xtn.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Xtn.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Xtn.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Xtn.decode_eq Xtn.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Xtn.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem addpScalar_noME {real : Type} [SailReal real] (x : AddpScalar.Fields) (s : State)
    (ready : UserReady AddpScalar.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set AddpScalar.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set AddpScalar.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (AddpScalar.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    AddpScalar.decode_eq AddpScalar.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [AddpScalar.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem addpVector_noME {real : Type} [SailReal real] (x : AddpVector.Fields) (s : State)
    (ready : UserReady AddpVector.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set AddpVector.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set AddpVector.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (AddpVector.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    AddpVector.decode_eq AddpVector.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [AddpVector.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem cmgeZeroScalar_noME {real : Type} [SailReal real] (x : CmgeZeroScalar.Fields) (s : State)
    (ready : UserReady CmgeZeroScalar.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (CmgeZeroScalar.decodeSites x) {s with regs := Register.SEE.set CmgeZeroScalar.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (CmgeZeroScalar.decodeSites x) {s with regs := Register.SEE.set CmgeZeroScalar.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (CmgeZeroScalar.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := CmgeZeroScalar.decodeSites)
    CmgeZeroScalar.decode_eq CmgeZeroScalar.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [CmgeZeroScalar.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

theorem cmhs_noME {real : Type} [SailReal real] (x : Cmhs.Fields) (s : State)
    (ready : UserReady Cmhs.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (Cmhs.decodeSites x) {s with regs := Register.SEE.set Cmhs.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (Cmhs.decodeSites x) {s with regs := Register.SEE.set Cmhs.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Cmhs.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := Cmhs.decodeSites)
    Cmhs.decode_eq Cmhs.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Cmhs.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem rev32_noME {real : Type} [SailReal real] (x : Rev32.Fields) (s : State)
    (ready : UserReady Rev32.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Rev32.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Rev32.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Rev32.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Rev32.decode_eq Rev32.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Rev32.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

theorem rev64_noME {real : Type} [SailReal real] (x : Rev64.Fields) (s : State)
    (ready : UserReady Rev64.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Rev64.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Rev64.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Rev64.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Rev64.decode_eq Rev64.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Rev64.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

theorem saddl_noME {real : Type} [SailReal real] (x : Saddl.Fields) (s : State)
    (ready : UserReady Saddl.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Saddl.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Saddl.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Saddl.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Saddl.decode_eq Saddl.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Saddl.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem shrn_noME {real : Type} [SailReal real] (x : Shrn.Fields) (s : State)
    (ready : UserReady Shrn.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Shrn.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Shrn.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Shrn.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Shrn.decode_eq Shrn.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Shrn.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem sshll_noME {real : Type} [SailReal real] (x : Sshll.Fields) (s : State)
    (ready : UserReady Sshll.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Sshll.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Sshll.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Sshll.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Sshll.decode_eq Sshll.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Sshll.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem subVector_noME {real : Type} [SailReal real] (x : SubVector.Fields) (s : State)
    (ready : UserReady SubVector.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set SubVector.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set SubVector.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (SubVector.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    SubVector.decode_eq SubVector.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [SubVector.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

theorem uadalp_noME {real : Type} [SailReal real] (x : Uadalp.Fields) (s : State)
    (ready : UserReady Uadalp.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uadalp.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uadalp.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Uadalp.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Uadalp.decode_eq Uadalp.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Uadalp.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem uaddlp_noME {real : Type} [SailReal real] (x : Uaddlp.Fields) (s : State)
    (ready : UserReady Uaddlp.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uaddlp.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uaddlp.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Uaddlp.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Uaddlp.decode_eq Uaddlp.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Uaddlp.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem uaddw_noME {real : Type} [SailReal real] (x : Uaddw.Fields) (s : State)
    (ready : UserReady Uaddw.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uaddw.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uaddw.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Uaddw.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Uaddw.decode_eq Uaddw.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Uaddw.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem umaxv_noME {real : Type} [SailReal real] (x : Umaxv.Fields) (s : State)
    (ready : UserReady Umaxv.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Umaxv.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Umaxv.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Umaxv.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Umaxv.decode_eq Umaxv.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Umaxv.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem ushl_noME {real : Type} [SailReal real] (x : Ushl.Fields) (s : State)
    (ready : UserReady Ushl.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ushl.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ushl.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Ushl.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    Ushl.decode_eq Ushl.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [Ushl.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t cfg checked

theorem ushrVector_noME {real : Type} [SailReal real] (x : UshrVector.Fields) (s : State)
    (ready : UserReady UshrVector.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set UshrVector.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set UshrVector.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (UshrVector.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    UshrVector.decode_eq UshrVector.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [UshrVector.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

theorem ushrScalar_noME {real : Type} [SailReal real] (x : UshrScalar.Fields) (s : State)
    (ready : UserReady UshrScalar.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set UshrScalar.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set UshrScalar.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (UshrScalar.encode x)) s := by
  apply decodedAdvSimdProgram_noME (decodeSites := fun _ => [])
    UshrScalar.decode_eq UshrScalar.exec_eq x s ready off access taken
  intro t cfg checked
  simp only [UshrScalar.exec]
  split
  · exact vectorProgram_noME _ _ _ t cfg checked
  · exact undefinedProgram_noME t

end IsaWitness.Std.UserView.Decode
end
