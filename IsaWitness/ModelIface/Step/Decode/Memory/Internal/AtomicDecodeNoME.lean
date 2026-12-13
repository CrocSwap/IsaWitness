/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.AtomicMemoryBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.AtomicMemoryBtt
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
public section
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
set_option maxHeartbeats 2000000
private theorem atomicRangedNoME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (dispatch : RangedBtiStep.DecodeEq encode body form [])
    (execute : MemStep.ExecEqM body spec) (x : F) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (taken : TakenBtiEdge (loadDecodeState form [] s))
    (ordinary : let cut := loadDecodeState form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      NoME (spec.prog x).run cut ∧ NoSee ((spec.prog x).run cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine noME_a64_bti_at_of_guard x s ready off (dispatch real x _ s ready) ?_
    ((takenBtiEdge_iff _).1 taken)
  dsimp only
  intro guard
  exact (outcomes_of_eq (execute x (loadDecodeState form [] s)
    (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))) (ordinary guard))

private theorem atomicLdNoME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {decode : Bool → F → Prog}
    (dispatch : EodCases.DecodeEq form encode decode [])
    (x : F) (s : State) (rn rs rt : BitVec 5) (op : MemAtomicOp) (acquire release isLoad : Bool)
    (site bits n : Nat) (_word : bits = 8 * n) (_width : n = 4 ∨ n = 8)
    (program : ∀ b, decode b x = lseBumpEodProg b site
     (atomicLdProg acquire release isLoad op bits bits rn rs rt))
    (ready : UserReady form s) (off : Debug.Off s)
    (lse : featureAt s.regs .FEAT_LSE = true)
    (taken : TakenBtiEdge (bumpState site (loadDecodeState form [] s)))
    (stack : LoadStackEntry rn (atomicBaseState 4367 (bumpState site (loadDecodeState form [] s))))
    (payload : let cut := bumpState site (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      AtomicPayloadReady bits rn (atomicBaseState 4367 cut)
        (atomicAccess op acquire release (rn.toNat != 31) 4367 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let flag := featureAt s.regs .FEAT_BTI
  let decoded := loadDecodeState form [] s
  let cut := bumpState site decoded
  let action := atomicLdProg acquire release isLoad op bits bits rn rs rt
  have result : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s = (decode flag x).run
      decoded := by
    simpa only [decoded, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps]
      using dispatch flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ decoded result ?_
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
  refine outcomes_of_eq exactGate (eodProgram_noME flag action cut ?_ taken ?_)
  · rw [atCut]; dsimp only [decoded, loadDecodeState]; rw [BtiStep.bumpsState_regs]; rfl
  · intro guard
    exact atomicLdProg_noME acquire release isLoad op bits bits rn rs rt cut stack (payload guard)

private theorem cas_noME {real : Type} [SailReal real] (x : CAS.Fields) (s : State)
    (ready : UserReady CAS.form s) (off : Debug.Off s)
    (lse : featureAt s.regs .FEAT_LSE = true)
    (taken : TakenBtiEdge (loadDecodeState CAS.form [] s))
    (stack : LoadStackEntry x.Rn (atomicBaseState 4027 (loadDecodeState CAS.form [] s)))
    (payload : let cut := loadDecodeState CAS.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      AtomicPayloadReady (CAS.dsz x) x.Rn (atomicBaseState 4027 cut)
        (atomicAccess .MemAtomicOp_CAS (x.L == 1#1) (x.o0 == 1#1) (x.Rn.toNat != 31) 4027 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (CAS.encode x)) s := by
  refine atomicRangedNoME CAS.decode_eq CAS.exec_eq x s ready off taken ?_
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

private theorem swp_noME {real : Type} [SailReal real] (x : SWP.Fields) (s : State)
    (ready : UserReady SWP.form s) (off : Debug.Off s)
    (lse : featureAt s.regs .FEAT_LSE = true)
    (taken : TakenBtiEdge (loadDecodeState SWP.form [] s))
    (stack : LoadStackEntry x.Rn (atomicBaseState 5017 (loadDecodeState SWP.form [] s)))
    (payload : let cut := loadDecodeState SWP.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      AtomicPayloadReady (SWP.dsz x) x.Rn (atomicBaseState 5017 cut)
        (atomicAccess .MemAtomicOp_SWP ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
         (x.Rn.toNat != 31) 5017 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (SWP.encode x)) s := by
  refine atomicRangedNoME SWP.decode_eq SWP.exec_eq x s ready off taken ?_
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

private theorem ldadd_noME {real : Type} [SailReal real] (x : LDADD.Fields) (s : State)
    (ready : UserReady LDADD.form s) (off : Debug.Off s)
    (lse : featureAt s.regs .FEAT_LSE = true)
    (taken : TakenBtiEdge (bumpState 4368 (loadDecodeState LDADD.form [] s)))
    (stack : LoadStackEntry x.Rn
     (atomicBaseState 4367 (bumpState 4368 (loadDecodeState LDADD.form [] s))))
    (payload : let cut := bumpState 4368 (loadDecodeState LDADD.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      AtomicPayloadReady (LDADD.dsz x) x.Rn (atomicBaseState 4367 cut)
        (atomicAccess AtomicOp.add.toMem ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
         (x.Rn.toNat != 31) 4367 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDADD.encode x)) s := by
  have word : LDADD.dsz x = 8 * dbytes (LDADD.dsz x) := by
    unfold LDADD.dsz
    split <;> decide
  have width : dbytes (LDADD.dsz x) = 4 ∨ dbytes (LDADD.dsz x) = 8 := by
    unfold LDADD.dsz
    split <;> decide
  exact atomicLdNoME LDADD.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.add.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4368 (LDADD.dsz x) (dbytes (LDADD.dsz x)) word width (fun _ => rfl) ready off lse taken stack
        payload

private theorem ldclr_noME {real : Type} [SailReal real] (x : LDCLR.Fields) (s : State)
    (ready : UserReady LDCLR.form s) (off : Debug.Off s)
    (lse : featureAt s.regs .FEAT_LSE = true)
    (taken : TakenBtiEdge (bumpState 4371 (loadDecodeState LDCLR.form [] s)))
    (stack : LoadStackEntry x.Rn
     (atomicBaseState 4367 (bumpState 4371 (loadDecodeState LDCLR.form [] s))))
    (payload : let cut := bumpState 4371 (loadDecodeState LDCLR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      AtomicPayloadReady (LDCLR.dsz x) x.Rn (atomicBaseState 4367 cut)
        (atomicAccess AtomicOp.clr.toMem ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
         (x.Rn.toNat != 31) 4367 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDCLR.encode x)) s := by
  have word : LDCLR.dsz x = 8 * dbytes (LDCLR.dsz x) := by
    unfold LDCLR.dsz
    split <;> decide
  have width : dbytes (LDCLR.dsz x) = 4 ∨ dbytes (LDCLR.dsz x) = 8 := by
    unfold LDCLR.dsz
    split <;> decide
  exact atomicLdNoME LDCLR.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.clr.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4371 (LDCLR.dsz x) (dbytes (LDCLR.dsz x)) word width (fun _ => rfl) ready off lse taken stack
        payload

private theorem ldeor_noME {real : Type} [SailReal real] (x : LDEOR.Fields) (s : State)
    (ready : UserReady LDEOR.form s) (off : Debug.Off s)
    (lse : featureAt s.regs .FEAT_LSE = true)
    (taken : TakenBtiEdge (bumpState 4374 (loadDecodeState LDEOR.form [] s)))
    (stack : LoadStackEntry x.Rn
     (atomicBaseState 4367 (bumpState 4374 (loadDecodeState LDEOR.form [] s))))
    (payload : let cut := bumpState 4374 (loadDecodeState LDEOR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      AtomicPayloadReady (LDEOR.dsz x) x.Rn (atomicBaseState 4367 cut)
        (atomicAccess AtomicOp.eor.toMem ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
         (x.Rn.toNat != 31) 4367 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDEOR.encode x)) s := by
  have word : LDEOR.dsz x = 8 * dbytes (LDEOR.dsz x) := by
    unfold LDEOR.dsz
    split <;> decide
  have width : dbytes (LDEOR.dsz x) = 4 ∨ dbytes (LDEOR.dsz x) = 8 := by
    unfold LDEOR.dsz
    split <;> decide
  exact atomicLdNoME LDEOR.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.eor.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4374 (LDEOR.dsz x) (dbytes (LDEOR.dsz x)) word width (fun _ => rfl) ready off lse taken stack
        payload

private theorem ldset_noME {real : Type} [SailReal real] (x : LDSET.Fields) (s : State)
    (ready : UserReady LDSET.form s) (off : Debug.Off s)
    (lse : featureAt s.regs .FEAT_LSE = true)
    (taken : TakenBtiEdge (bumpState 4377 (loadDecodeState LDSET.form [] s)))
    (stack : LoadStackEntry x.Rn
     (atomicBaseState 4367 (bumpState 4377 (loadDecodeState LDSET.form [] s))))
    (payload : let cut := bumpState 4377 (loadDecodeState LDSET.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      AtomicPayloadReady (LDSET.dsz x) x.Rn (atomicBaseState 4367 cut)
        (atomicAccess AtomicOp.set.toMem ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
         (x.Rn.toNat != 31) 4367 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDSET.encode x)) s := by
  have word : LDSET.dsz x = 8 * dbytes (LDSET.dsz x) := by
    unfold LDSET.dsz
    split <;> decide
  have width : dbytes (LDSET.dsz x) = 4 ∨ dbytes (LDSET.dsz x) = 8 := by
    unfold LDSET.dsz
    split <;> decide
  exact atomicLdNoME LDSET.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.set.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4377 (LDSET.dsz x) (dbytes (LDSET.dsz x)) word width (fun _ => rfl) ready off lse taken stack
        payload

variable {context : State → Prop}
    {physicalBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}

private theorem cas_branch_noME {real : Type} [SailReal real]
    (configuration : AtomicMemoryBranchScope context physicalBacking) (x : CAS.Fields) (s : State)
    (ready : UserReady CAS.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState CAS.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4027 cut) va before →
        physicalBacking before va (dbytes (CAS.dsz x))
          (atomicAccess .MemAtomicOp_CAS (x.L == 1#1)
            (x.o0 == 1#1) (x.Rn.toNat != 31) 4027 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (CAS.encode x)) s := by
  have word : CAS.dsz x = 8 * dbytes (CAS.dsz x) := by
    unfold CAS.dsz
    split <;> decide
  have width : dbytes (CAS.dsz x) = 4 ∨ dbytes (CAS.dsz x) = 8 := by
    unfold CAS.dsz
    split <;> decide
  let cut := loadDecodeState CAS.form [] s
  have lse : featureAt s.regs .FEAT_LSE = true :=
    configuration.lse s matched
  refine cas_noME x s ready off lse
    (configuration.bumpedBti s cut rfl ready off encoding matched)
    (configuration.stackEntry 4027 cut x.Rn s rfl ready off encoding matched) ?_
  dsimp only
  intro guard
  exact configuration.payloadReady 4027 cut x.Rn s .MemAtomicOp_CAS (x.L == 1#1) (x.o0 == 1#1)
    word width rfl ready off encoding matched (backing guard)

private theorem swp_branch_noME {real : Type} [SailReal real]
    (configuration : AtomicMemoryBranchScope context physicalBacking) (x : SWP.Fields) (s : State)
    (ready : UserReady SWP.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState SWP.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 5017 cut) va before →
        physicalBacking before va (dbytes (SWP.dsz x))
          (atomicAccess .MemAtomicOp_SWP ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 5017 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (SWP.encode x)) s := by
  have word : SWP.dsz x = 8 * dbytes (SWP.dsz x) := by
    unfold SWP.dsz
    split <;> decide
  have width : dbytes (SWP.dsz x) = 4 ∨ dbytes (SWP.dsz x) = 8 := by
    unfold SWP.dsz
    split <;> decide
  let cut := loadDecodeState SWP.form [] s
  have lse : featureAt s.regs .FEAT_LSE = true :=
    configuration.lse s matched
  refine swp_noME x s ready off lse
    (configuration.bumpedBti s cut rfl ready off encoding matched)
    (configuration.stackEntry 5017 cut x.Rn s rfl ready off encoding matched) ?_
  dsimp only
  intro guard
  exact configuration.payloadReady 5017 cut x.Rn s .MemAtomicOp_SWP ((x.A == 1#1) && (x.Rt != 31#5))
      (x.R == 1#1)
    word width rfl ready off encoding matched (backing guard)

private theorem ldadd_branch_noME {real : Type} [SailReal real]
    (configuration : AtomicMemoryBranchScope context physicalBacking) (x : LDADD.Fields) (s : State)
    (ready : UserReady LDADD.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := bumpState 4368 (loadDecodeState LDADD.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        physicalBacking before va (dbytes (LDADD.dsz x))
          (atomicAccess AtomicOp.add.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDADD.encode x)) s := by
  have word : LDADD.dsz x = 8 * dbytes (LDADD.dsz x) := by
    unfold LDADD.dsz
    split <;> decide
  have width : dbytes (LDADD.dsz x) = 4 ∨ dbytes (LDADD.dsz x) = 8 := by
    unfold LDADD.dsz
    split <;> decide
  let cut := bumpState 4368 (loadDecodeState LDADD.form [] s)
  have lse : featureAt s.regs .FEAT_LSE = true :=
    configuration.lse s matched
  refine ldadd_noME x s ready off lse
    (configuration.bumpedBti s cut rfl ready off encoding matched)
    (configuration.stackEntry 4367 cut x.Rn s rfl ready off encoding matched) ?_
  dsimp only
  intro guard
  exact configuration.payloadReady 4367 cut x.Rn s AtomicOp.add.toMem
      ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
    word width rfl ready off encoding matched (backing guard)

private theorem ldclr_branch_noME {real : Type} [SailReal real]
    (configuration : AtomicMemoryBranchScope context physicalBacking) (x : LDCLR.Fields) (s : State)
    (ready : UserReady LDCLR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := bumpState 4371 (loadDecodeState LDCLR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        physicalBacking before va (dbytes (LDCLR.dsz x))
          (atomicAccess AtomicOp.clr.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDCLR.encode x)) s := by
  have word : LDCLR.dsz x = 8 * dbytes (LDCLR.dsz x) := by
    unfold LDCLR.dsz
    split <;> decide
  have width : dbytes (LDCLR.dsz x) = 4 ∨ dbytes (LDCLR.dsz x) = 8 := by
    unfold LDCLR.dsz
    split <;> decide
  let cut := bumpState 4371 (loadDecodeState LDCLR.form [] s)
  have lse : featureAt s.regs .FEAT_LSE = true :=
    configuration.lse s matched
  refine ldclr_noME x s ready off lse
    (configuration.bumpedBti s cut rfl ready off encoding matched)
    (configuration.stackEntry 4367 cut x.Rn s rfl ready off encoding matched) ?_
  dsimp only
  intro guard
  exact configuration.payloadReady 4367 cut x.Rn s AtomicOp.clr.toMem
      ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
    word width rfl ready off encoding matched (backing guard)

private theorem ldeor_branch_noME {real : Type} [SailReal real]
    (configuration : AtomicMemoryBranchScope context physicalBacking) (x : LDEOR.Fields) (s : State)
    (ready : UserReady LDEOR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := bumpState 4374 (loadDecodeState LDEOR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        physicalBacking before va (dbytes (LDEOR.dsz x))
          (atomicAccess AtomicOp.eor.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDEOR.encode x)) s := by
  have word : LDEOR.dsz x = 8 * dbytes (LDEOR.dsz x) := by
    unfold LDEOR.dsz
    split <;> decide
  have width : dbytes (LDEOR.dsz x) = 4 ∨ dbytes (LDEOR.dsz x) = 8 := by
    unfold LDEOR.dsz
    split <;> decide
  let cut := bumpState 4374 (loadDecodeState LDEOR.form [] s)
  have lse : featureAt s.regs .FEAT_LSE = true :=
    configuration.lse s matched
  refine ldeor_noME x s ready off lse
    (configuration.bumpedBti s cut rfl ready off encoding matched)
    (configuration.stackEntry 4367 cut x.Rn s rfl ready off encoding matched) ?_
  dsimp only
  intro guard
  exact configuration.payloadReady 4367 cut x.Rn s AtomicOp.eor.toMem
      ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
    word width rfl ready off encoding matched (backing guard)

private theorem ldset_branch_noME {real : Type} [SailReal real]
    (configuration : AtomicMemoryBranchScope context physicalBacking) (x : LDSET.Fields) (s : State)
    (ready : UserReady LDSET.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := bumpState 4377 (loadDecodeState LDSET.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        physicalBacking before va (dbytes (LDSET.dsz x))
          (atomicAccess AtomicOp.set.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDSET.encode x)) s := by
  have word : LDSET.dsz x = 8 * dbytes (LDSET.dsz x) := by
    unfold LDSET.dsz
    split <;> decide
  have width : dbytes (LDSET.dsz x) = 4 ∨ dbytes (LDSET.dsz x) = 8 := by
    unfold LDSET.dsz
    split <;> decide
  let cut := bumpState 4377 (loadDecodeState LDSET.form [] s)
  have lse : featureAt s.regs .FEAT_LSE = true :=
    configuration.lse s matched
  refine ldset_noME x s ready off lse
    (configuration.bumpedBti s cut rfl ready off encoding matched)
    (configuration.stackEntry 4367 cut x.Rn s rfl ready off encoding matched) ?_
  dsimp only
  intro guard
  exact configuration.payloadReady 4367 cut x.Rn s AtomicOp.set.toMem
      ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
    word width rfl ready off encoding matched (backing guard)

/-- Atomic release rows use the same LSE, stack and exact atomic-payload outcomes. -/
theorem atomicMemoryForms_noModelError
    (configuration : AtomicMemoryBranchScope context physicalBacking) :
    ∀ row ∈ atomicMemoryBranchForms configuration, row.NoModelError := by
  unfold atomicMemoryBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact cas_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact swp_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldadd_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldclr_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldeor_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldset_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  intro row present
  exact (List.not_mem_nil present).elim

end IsaWitness.Std.UserView.Decode
end
