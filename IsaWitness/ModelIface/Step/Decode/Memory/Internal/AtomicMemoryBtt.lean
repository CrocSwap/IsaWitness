/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexedMemoryBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.AtomicTransferNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.AtomicMemoryNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.AtomicTransferNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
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
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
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
import IsaWitness.ModelIface.Step.Kit.Memory.Internal.MemFeatureGate
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ReleaseMemoryExecuteBtt
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem
    IsaWitness.Std.LdstKit
open IsaWitness.Std.LdstKit.MemFeatureGate IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Exception
    IsaWitness.Std.Regime
open IsaWitness.Std.Forms.LoadStore.Atomic

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

open IsaWitness.Std.UserView.Btt IsaWitness.Std.MemStep
set_option maxHeartbeats 1600000
private theorem guardSource (f : Feature) {action : SailM Unit} (source : BttKeep action) :
    BttKeep (FeatureGate.guard f action (sailThrow (.Error_Undefined ()))) := by
  apply (bttKeep_iff _).2
  intro s started
  unfold FeatureGate.guard
  cases h : featureAt s.regs f
  · exact started
  · exact (bttKeep_iff _).1 source s started

theorem checkedLseGuard (p : Prog) (s : State) (lse : featureAt s.regs .FEAT_LSE = true)
    (done : NoME p.run s ∧ NoSee (p.run s)) :
    NoME (featGuardProg .FEAT_LSE p).run s ∧ NoSee ((featGuardProg .FEAT_LSE p).run s) := by
  exact outcomes_of_eq (by simp only [featGuardProg, Prog.run_test, lse, ite_true]) done

private theorem atomicRangedBtt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (dispatch : RangedBtiStep.DecodeEq encode body form [])
    (execute : MemStep.ExecEqM body spec) (x : F) (source : BttKeep (body x)) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (taken : TakenBtiEdge (loadDecodeState form [] s))
    (ordinary : let cut := loadDecodeState form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      NoME (spec.prog x).run cut ∧ NoSee ((spec.prog x).run cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine btt_of_bti_source x s ready step (dispatch real x _ s ready) ?_ source
    taken
  dsimp only
  intro guard
  exact (outcomes_of_eq (execute x (loadDecodeState form [] s)
    (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))) (ordinary guard)).2

private theorem atomicLdBtt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {decode : Bool → F → Prog}
    (dispatch : EodCases.DecodeEq form encode decode [])
    (x : F) (s : State) (rn rs rt : BitVec 5) (op : MemAtomicOp) (acquire release isLoad : Bool)
    (site bits n : Nat) (word : bits = 8 * n) (width : n = 4 ∨ n = 8)
    (program : ∀ b, decode b x = lseBumpEodProg b site
     (atomicLdProg acquire release isLoad op bits bits rn rs rt))
    (ready : UserReady form s) (step : StepReady s)
    (lse : featureAt s.regs .FEAT_LSE = true)
    (taken : TakenBtiEdge (bumpState site (loadDecodeState form [] s)))
    (stack : LoadStackEntry rn (atomicBaseState 4367 (bumpState site (loadDecodeState form [] s))))
    (payload : let cut := bumpState site (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      AtomicPayloadReady bits rn (atomicBaseState 4367 cut)
        (atomicAccess op acquire release (rn.toNat != 31) 4367 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let flag := featureAt s.regs .FEAT_BTI
  let decoded := loadDecodeState form [] s
  let cut := bumpState site decoded
  let action := atomicLdProg acquire release isLoad op bits bits rn rs rt
  have result : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s = (decode flag x).run
      decoded := by
    simpa only [decoded, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps]
      using dispatch flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ decoded result (fun h => h) ?_
  have atCut : cut.regs = decoded.regs := rfl
  have lseAt : featureAt decoded.regs .FEAT_LSE = true := by
    dsimp only [decoded, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    exact lse
  rw [program]
  have exactGate : (lseBumpEodProg flag site action).run decoded = (EodCases.eodW flag action).run
      cut :=
    by
    simp only [lseBumpEodProg, Prog.run_test, lseAt, ite_true, Prog.run_bump, cut]
  refine keepsAndClean_of_eq exactGate (fun h => h)
      (eodProgram_keepsBtt flag action cut ?_ ?_ ⟨step.user.el0, step.btt⟩ step.user.aarch64 ?_)
  · rw [atCut]; dsimp only [decoded, loadDecodeState]; rw [BtiStep.bumpsState_regs]; rfl
  · exact taken
  · intro guard
    have bits_ok : bits = 32 ∨ bits = 64 := by omega
    have hm : MemStep.MemReady cut := memReady_regs atCut (memReady_decode _ _ (memReady_of ready))
    have executed := atomicLd_run acquire release isLoad op bits bits (by omega) bits_ok (by omega)
        rn rs rt cut hm
    refine ⟨?_, (atomicLdProg_noME acquire release isLoad op bits bits rn rs rt cut
      stack (payload guard)).2⟩
    intro started
    rw [← executed]
    exact toKeeps
        (BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_atomicops_ld _ _ _ _ _ _ _ _ _ _)
            cut started

theorem cas_btt {real : Type} [SailReal real] (x : CAS.Fields) (s : State)
    (ready : UserReady CAS.form s) (step : StepReady s)
    (lse : featureAt s.regs .FEAT_LSE = true)
    (taken : TakenBtiEdge (loadDecodeState CAS.form [] s))
    (stack : LoadStackEntry x.Rn (atomicBaseState 4027 (loadDecodeState CAS.form [] s)))
    (payload : let cut := loadDecodeState CAS.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      AtomicPayloadReady (CAS.dsz x) x.Rn (atomicBaseState 4027 cut)
        (atomicAccess .MemAtomicOp_CAS (x.L == 1#1) (x.o0 == 1#1) (x.Rn.toNat != 31) 4027 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (CAS.encode x)) s := by
  refine atomicRangedBtt CAS.decode_eq CAS.exec_eq x
    (guardSource _
     (BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_atomicops_cas_single _ _ _ _ _ _ _ _))
     s ready step taken ?_
  dsimp only
  let cut := loadDecodeState CAS.form [] s
  have lseAt : featureAt cut.regs .FEAT_LSE = true := by
    dsimp only [cut, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    exact lse
  intro guard
  exact checkedLseGuard _ cut lseAt
      (casSingleProg_noME (x.L == 1#1) (x.o0 == 1#1) (CAS.dsz x) (CAS.dsz x)
    x.Rn x.Rs x.Rt cut stack (payload guard))

theorem swp_btt {real : Type} [SailReal real] (x : SWP.Fields) (s : State)
    (ready : UserReady SWP.form s) (step : StepReady s)
    (lse : featureAt s.regs .FEAT_LSE = true)
    (taken : TakenBtiEdge (loadDecodeState SWP.form [] s))
    (stack : LoadStackEntry x.Rn (atomicBaseState 5017 (loadDecodeState SWP.form [] s)))
    (payload : let cut := loadDecodeState SWP.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      AtomicPayloadReady (SWP.dsz x) x.Rn (atomicBaseState 5017 cut)
        (atomicAccess .MemAtomicOp_SWP ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
         (x.Rn.toNat != 31) 5017 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (SWP.encode x)) s := by
  refine atomicRangedBtt SWP.decode_eq SWP.exec_eq x
    (guardSource _
     (BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_atomicops_swp _ _ _ _ _ _ _ _)) s
     ready step taken ?_
  dsimp only
  let cut := loadDecodeState SWP.form [] s
  have lseAt : featureAt cut.regs .FEAT_LSE = true := by
    dsimp only [cut, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    exact lse
  intro guard
  exact checkedLseGuard _ cut lseAt
      (swpSingleProg_noME ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (SWP.dsz x) (SWP.dsz x)
    x.Rn x.Rs x.Rt cut stack (payload guard))

theorem ldadd_btt {real : Type} [SailReal real] (x : LDADD.Fields) (s : State)
    (ready : UserReady LDADD.form s) (step : StepReady s)
    (lse : featureAt s.regs .FEAT_LSE = true)
    (taken : TakenBtiEdge (bumpState 4368 (loadDecodeState LDADD.form [] s)))
    (stack : LoadStackEntry x.Rn
     (atomicBaseState 4367 (bumpState 4368 (loadDecodeState LDADD.form [] s))))
    (payload : let cut := bumpState 4368 (loadDecodeState LDADD.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      AtomicPayloadReady (LDADD.dsz x) x.Rn (atomicBaseState 4367 cut)
        (atomicAccess AtomicOp.add.toMem ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
         (x.Rn.toNat != 31) 4367 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDADD.encode x)) s := by
  have word : LDADD.dsz x = 8 * dbytes (LDADD.dsz x) := by
    unfold LDADD.dsz
    split <;> decide
  have width : dbytes (LDADD.dsz x) = 4 ∨ dbytes (LDADD.dsz x) = 8 := by
    unfold LDADD.dsz
    split <;> decide
  exact atomicLdBtt LDADD.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.add.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4368 (LDADD.dsz x) (dbytes (LDADD.dsz x)) word width (fun _ => rfl) ready step lse taken stack
        payload

theorem ldclr_btt {real : Type} [SailReal real] (x : LDCLR.Fields) (s : State)
    (ready : UserReady LDCLR.form s) (step : StepReady s)
    (lse : featureAt s.regs .FEAT_LSE = true)
    (taken : TakenBtiEdge (bumpState 4371 (loadDecodeState LDCLR.form [] s)))
    (stack : LoadStackEntry x.Rn
     (atomicBaseState 4367 (bumpState 4371 (loadDecodeState LDCLR.form [] s))))
    (payload : let cut := bumpState 4371 (loadDecodeState LDCLR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      AtomicPayloadReady (LDCLR.dsz x) x.Rn (atomicBaseState 4367 cut)
        (atomicAccess AtomicOp.clr.toMem ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
         (x.Rn.toNat != 31) 4367 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDCLR.encode x)) s := by
  have word : LDCLR.dsz x = 8 * dbytes (LDCLR.dsz x) := by
    unfold LDCLR.dsz
    split <;> decide
  have width : dbytes (LDCLR.dsz x) = 4 ∨ dbytes (LDCLR.dsz x) = 8 := by
    unfold LDCLR.dsz
    split <;> decide
  exact atomicLdBtt LDCLR.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.clr.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4371 (LDCLR.dsz x) (dbytes (LDCLR.dsz x)) word width (fun _ => rfl) ready step lse taken stack
        payload

theorem ldeor_btt {real : Type} [SailReal real] (x : LDEOR.Fields) (s : State)
    (ready : UserReady LDEOR.form s) (step : StepReady s)
    (lse : featureAt s.regs .FEAT_LSE = true)
    (taken : TakenBtiEdge (bumpState 4374 (loadDecodeState LDEOR.form [] s)))
    (stack : LoadStackEntry x.Rn
     (atomicBaseState 4367 (bumpState 4374 (loadDecodeState LDEOR.form [] s))))
    (payload : let cut := bumpState 4374 (loadDecodeState LDEOR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      AtomicPayloadReady (LDEOR.dsz x) x.Rn (atomicBaseState 4367 cut)
        (atomicAccess AtomicOp.eor.toMem ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
         (x.Rn.toNat != 31) 4367 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDEOR.encode x)) s := by
  have word : LDEOR.dsz x = 8 * dbytes (LDEOR.dsz x) := by
    unfold LDEOR.dsz
    split <;> decide
  have width : dbytes (LDEOR.dsz x) = 4 ∨ dbytes (LDEOR.dsz x) = 8 := by
    unfold LDEOR.dsz
    split <;> decide
  exact atomicLdBtt LDEOR.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.eor.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4374 (LDEOR.dsz x) (dbytes (LDEOR.dsz x)) word width (fun _ => rfl) ready step lse taken stack
        payload

theorem ldset_btt {real : Type} [SailReal real] (x : LDSET.Fields) (s : State)
    (ready : UserReady LDSET.form s) (step : StepReady s)
    (lse : featureAt s.regs .FEAT_LSE = true)
    (taken : TakenBtiEdge (bumpState 4377 (loadDecodeState LDSET.form [] s)))
    (stack : LoadStackEntry x.Rn
     (atomicBaseState 4367 (bumpState 4377 (loadDecodeState LDSET.form [] s))))
    (payload : let cut := bumpState 4377 (loadDecodeState LDSET.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      AtomicPayloadReady (LDSET.dsz x) x.Rn (atomicBaseState 4367 cut)
        (atomicAccess AtomicOp.set.toMem ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
         (x.Rn.toNat != 31) 4367 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDSET.encode x)) s := by
  have word : LDSET.dsz x = 8 * dbytes (LDSET.dsz x) := by
    unfold LDSET.dsz
    split <;> decide
  have width : dbytes (LDSET.dsz x) = 4 ∨ dbytes (LDSET.dsz x) = 8 := by
    unfold LDSET.dsz
    split <;> decide
  exact atomicLdBtt LDSET.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.set.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4377 (LDSET.dsz x) (dbytes (LDSET.dsz x)) word width (fun _ => rfl) ready step lse taken stack
        payload

end IsaWitness.Std.UserView.Decode
end
