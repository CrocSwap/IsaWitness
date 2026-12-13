/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorHalves.Defs
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.FpAccessNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorResultNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.ScalarFP

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

private theorem vectorWrite_noME {n : Nat} (dst : Fin 32) (value : Regs → BitVec n) (s : State) :
    NoME (SimdReg.writeV dst value).run s ∧ NoSee ((SimdReg.writeV dst value).run s) := by
  obtain ⟨finish, out⟩ := vectorWriter_returns dst value s
  exact ⟨noME_of_ok out, by rw [out]; trivial⟩

private theorem moveCheck_noME (fmt : Format) (dst : Fin 32) (source : Move.Source)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : FpAccessEdge s) :
    NoME (Move.program fmt dst source).run s ∧ NoSee ((Move.program fmt dst source).run s) := by
  apply fpCheckProgram_noME _ s cfg access
  intro t _
  exact outcomes_of_eq (BtiStep.run_bumps _ _ _) (vectorWrite_noME dst _ _)

private theorem fmovCheck_noME (fmt : Format) (dst src : Fin 32)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : FpAccessEdge s) :
    NoME (Fmov.move fmt dst src).run s ∧ NoSee ((Fmov.move fmt dst src).run s) := by
  apply fpCheckProgram_noME _ s cfg access
  intro t _
  have exactTail := Prog.run_peek (SimdReg.readV src fmt.bits) (finish fmt dst 0) t
  have checked : NoME (finish fmt dst 0 (SimdReg.readV src fmt.bits t.regs)).run t ∧
      NoSee ((finish fmt dst 0 (SimdReg.readV src fmt.bits t.regs)).run t) := by
    unfold finish
    exact vectorWrite_noME _ _ _
  exact outcomes_of_eq exactTail checked

private theorem formatDecode_noME (ftype : BitVec 2) (valid : Format → Prog) (invalid : Prog)
    (s : State) (accept : ∀ fmt, NoME (valid fmt).run s ∧ NoSee ((valid fmt).run s))
    (reject : NoME invalid.run s ∧ NoSee (invalid.run s)) :
    let body := match Format.select ftype with
      | none => invalid
      | some .half => testRegs (fun r => featureAt r .FEAT_FP16) (valid .half) invalid
      | some .single => valid .single
      | some .double => valid .double
    NoME body.run s ∧ NoSee (body.run s) := by
  cases h : Format.select ftype with
  | none => exact reject
  | some fmt =>
    cases fmt
    · cases hp : featureAt s.regs .FEAT_FP16
      · exact outcomes_of_eq
          (show (testRegs (fun r => featureAt r .FEAT_FP16) (valid .half) invalid).run s =
            invalid.run s by simp only [testRegs, Prog.run_test, hp, Bool.false_eq_true,
                                        ↓reduceIte]) reject
      · exact outcomes_of_eq
          (show (testRegs (fun r => featureAt r .FEAT_FP16) (valid .half) invalid).run s =
            (valid .half).run s by simp only [testRegs, Prog.run_test, hp,
                                              ↓reduceIte]) (accept .half)
    · exact accept .single
    · exact accept .double

theorem fmov_noME {real : Type} [SailReal real] (x : Fmov.Fields) (s : State)
    (ready : UserReady Fmov.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fmov.form.seeIndex s.regs})
    (validTaken : TakenBtiEdge (bumpState 4108 {s with regs := Register.SEE.set Fmov.form.seeIndex s.regs}))
    (access : FpAccessEdge (bumpState 4108 {s with regs := Register.SEE.set Fmov.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Fmov.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fmov.form.seeIndex s.regs}
  have source := Fmov.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_noME (Fmov.encode x) s off (Fmov.body bti x) t source
  apply formatDecode_noME x.ftype (Fmov.valid bti · x) (Fmov.invalid bti) t
  · intro fmt
    apply outcomes_of_eq (BtiStep.run_bumps [4108] _ t)
    apply eodProgram_noME bti _ (bumpState 4108 t) rfl validTaken
    intro _
    exact fmovCheck_noME fmt (Fmov.dst x) (Fmov.src x) _
      (ReadyBtiStep.preparedConfig ready _ [4108]) access
  · exact eodProgram_noME bti _ t rfl taken (fun _ => undefinedProgram_noME t)


theorem fcsel_noME {real : Type} [SailReal real] (x : Fcsel.Fields) (s : State)
    (ready : UserReady Fcsel.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Fcsel.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set Fcsel.form.seeIndex s.regs}) :
    NoME (__DecodeExecute (real := real) .__A64 (Fcsel.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Fcsel.form.seeIndex s.regs}
  have source := Fcsel.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_noME (Fcsel.encode x) s off (Fcsel.body bti x) t source
  apply formatDecode_noME x.ftype (Fcsel.valid bti · x) (Fcsel.invalid bti) t
  · intro fmt
    apply eodProgram_noME bti _ t rfl taken
    intro _
    exact moveCheck_noME fmt (Fcsel.dst x) (Fcsel.source x) t
      (ReadyBtiStep.preparedConfig ready _ []) access
  · exact eodProgram_noME bti _ t rfl taken (fun _ => undefinedProgram_noME t)


theorem fmovImm_noME {real : Type} [SailReal real] (x : FmovImm.Fields) (s : State)
    (ready : UserReady FmovImm.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set FmovImm.form.seeIndex s.regs})
    (access : FpAccessEdge {s with regs := Register.SEE.set FmovImm.form.seeIndex s.regs}) :
    NoME (__DecodeExecute (real := real) .__A64 (FmovImm.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set FmovImm.form.seeIndex s.regs}
  have source := FmovImm.decode_eq bti real x s.regs._PC.toNat s ready rfl
  apply decodeProgram_noME (FmovImm.encode x) s off (FmovImm.body bti x) t source
  apply formatDecode_noME x.ftype (FmovImm.valid bti · x) (FmovImm.invalid bti) t
  · intro fmt
    apply eodProgram_noME bti _ t rfl taken
    intro _
    exact moveCheck_noME fmt (FmovImm.dst x) (FmovImm.source x) t
      (ReadyBtiStep.preparedConfig ready _ []) access
  · exact eodProgram_noME bti _ t rfl taken (fun _ => undefinedProgram_noME t)


private theorem fmovGenWrite_noME (kind : FmovGen.Kind) (dst : BitVec 5)
    (value : BitVec kind.fw) (s : State) :
    NoME (FmovGen.writeF kind dst value).run s ∧ NoSee ((FmovGen.writeF kind dst value).run s) := by
  cases kind <;> simp only [FmovGen.writeF] <;> exact vectorWrite_noME _ _ _

theorem fmovGenProgram_noME (kind : FmovGen.Kind) (itoF : Bool) (dst src : BitVec 5)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : FpAccessEdge s) :
    NoME (FmovGen.program kind itoF dst src).run s ∧
      NoSee ((FmovGen.program kind itoF dst src).run s) := by
  apply fpCheckProgram_noME _ s cfg access
  intro t _
  let start := BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t
  let after := BtiStep.bumpsState [4196, 4197] start
  have exactRun : (Prog.peek fpcrAt (fun fpcr => askMerging (fun _ => fpcr) fun _ =>
      BtiStep.bumps [4196, 4197] (FmovGen.movBody kind itoF dst src))).run t =
      (FmovGen.movBody kind itoF dst src).run after := by
    simp only [Prog.run_peek, askMerging_run, BtiStep.run_bumps, start, after]
  apply outcomes_of_eq exactRun
  cases itoF
  · have outcome : ∃ finish, (FmovGen.movBody kind false dst src).run after = .ok () finish :=
    ⟨_, rfl⟩
    obtain ⟨finish, out⟩ := outcome
    exact ⟨noME_of_ok out, by rw [out]; trivial⟩
  · let value := Sail.BitVec.castWidth (m := kind.fw)
      (Sail.BitVec.extractLsb (FmovGen.readI kind src after.regs) (kind.fw - 1) 0)
    have output : (FmovGen.movBody kind true dst src).run after =
      (FmovGen.writeF kind dst value).run after := rfl
    exact outcomes_of_eq output (fmovGenWrite_noME kind dst value after)

theorem fmovGen_noME {real : Type} [SailReal real] [SailReal.Laws real]
    (x : FmovGen.Fields) (s : State) (ready : UserReady FmovGen.form s) (off : Debug.Off s)
    (access : FpAccessEdge
      (BtiStep.bumpsState FmovGen.sites {s with regs := Register.SEE.set FmovGen.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState FmovGen.sites {s with regs := Register.SEE.set FmovGen.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (FmovGen.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let decoded : State := {s with regs := Register.SEE.set FmovGen.form.seeIndex s.regs}
  let t := BtiStep.bumpsState FmovGen.sites decoded
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (FmovGen.encode x) : SailM Unit) s =
      (FmovGen.tail bti x).run t := by
    rw [(FmovGen.binding x).dispatch real _ s (BtiStep.ready_see FmovGen.form s ready)]
    have runBody := FmovGen.decode_run real bti x decoded rfl
        (ReadyBtiStep.preparedConfig ready _ [])
    rw [FmovGen.body, Case.ofLawful_prog, BtiStep.run_bumps] at runBody
    exact runBody
  apply decodeProgram_noME (FmovGen.encode x) s off _ t dispatch
  have enabled : featureAt t.regs .FEAT_BTI = bti := by
    rw [show t.regs = decoded.regs from BtiStep.bumpsState_regs _ _]
    rfl
  have accept (kind : FmovGen.Kind) :
      NoME (FmovGen.valid bti kind x).run t ∧ NoSee ((FmovGen.valid bti kind x).run t) :=
    eodProgram_noME bti _ t enabled taken (fun _ =>
      fmovGenProgram_noME kind (x.o == 1#1) x.rd x.rn t
        (ReadyBtiStep.preparedConfig ready _ FmovGen.sites) access)
  have reject : NoME (FmovGen.invalid bti).run t ∧ NoSee ((FmovGen.invalid bti).run t) :=
    eodProgram_noME bti _ t enabled taken (fun _ => undefinedProgram_noME t)
  let kind := if x.sf == 1#1 then FmovGen.Kind.halfX else FmovGen.Kind.halfW
  let half := testRegs (fun r => featureAt r .FEAT_FP16) (FmovGen.valid bti kind x)
      (FmovGen.invalid bti)
  have halfChecked : NoME half.run t ∧ NoSee (half.run t) := by
    cases h : featureAt t.regs .FEAT_FP16
    · have exactRun : half.run t = (FmovGen.invalid bti).run t := by
        simp only [half, testRegs, Prog.run_test, h, Bool.false_eq_true, ↓reduceIte]
      exact outcomes_of_eq exactRun reject
    · have exactRun : half.run t = (FmovGen.valid bti kind x).run t := by
        simp only [half, testRegs, Prog.run_test, h, ↓reduceIte]
      exact outcomes_of_eq exactRun (accept kind)
  unfold FmovGen.tail
  repeat' first | exact halfChecked | exact accept _ | exact reject | (split)



end IsaWitness.Std.UserView.Decode
end
