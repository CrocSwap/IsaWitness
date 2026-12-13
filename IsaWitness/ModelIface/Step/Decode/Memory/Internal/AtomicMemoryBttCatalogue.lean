/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.AtomicMemoryBtt
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Regime
open IsaWitness.Std.Forms.LoadStore.Atomic

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

/-- Architectural effects needed at the atomic decoder prefix. -/
structure AtomicMemoryBranchScope (context : State → Prop)
    (backing : State → BitVec 64 → Nat → AccessDescriptor → Prop) : Prop where
  bumpedBti : ∀ {form : Form} (s cut : State), cut.regs = (loadDecodeState form [] s).regs →
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s → TakenBtiEdge cut
  lse : ∀ s, context s → featureAt s.regs .FEAT_LSE = true
  stackEntry : ∀ {form : Form} (site : Nat) (cut : State) (rn : BitVec 5) (s : State)
    (_decoded : cut.regs = (loadDecodeState form [] s).regs)
    (_ready : UserReady form s) (_off : Debug.Off s)
    (_encoding : ThisInstrA64 s.regs) (_matched : context s),
    LoadStackEntry rn (atomicBaseState site cut)
  payloadReady : ∀ {form : Form} (site : Nat) (cut : State) (rn : BitVec 5) (s : State)
    (op : MemAtomicOp) (acquire release : Bool) {bits n : Nat} (_word : bits = 8 * n)
    (_width : n = 4 ∨ n = 8)
    (_decoded : cut.regs = (loadDecodeState form [] s).regs)
    (_ready : UserReady form s) (_off : Debug.Off s)
    (_encoding : ThisInstrA64 s.regs) (_matched : context s)
    (_backing : ∀ va before, SimdMemoryAddress rn (atomicBaseState site cut) va before →
      backing before va n (atomicAccess op acquire release (rn.toNat != 31) site cut)),
    AtomicPayloadReady bits rn (atomicBaseState site cut)
      (atomicAccess op acquire release (rn.toNat != 31) site cut)

variable {context : State → Prop}
    {physicalBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}

theorem cas_branch_btt {real : Type} [SailReal real]
    (configuration : AtomicMemoryBranchScope context physicalBacking) (x : CAS.Fields) (s : State)
    (ready : UserReady CAS.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState CAS.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4027 cut) va before →
        physicalBacking before va (dbytes (CAS.dsz x))
          (atomicAccess .MemAtomicOp_CAS (x.L == 1#1)
            (x.o0 == 1#1) (x.Rn.toNat != 31) 4027 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (CAS.encode x)) s := by
  have word : CAS.dsz x = 8 * dbytes (CAS.dsz x) := by
    unfold CAS.dsz
    split <;> decide
  have width : dbytes (CAS.dsz x) = 4 ∨ dbytes (CAS.dsz x) = 8 := by
    unfold CAS.dsz
    split <;> decide
  let cut := loadDecodeState CAS.form [] s
  have lse : featureAt s.regs .FEAT_LSE = true :=
    configuration.lse s matched
  refine Decode.cas_btt x s ready step lse
    (configuration.bumpedBti s cut rfl ready step.off encoding matched)
    (configuration.stackEntry 4027 cut x.Rn s rfl ready step.off encoding matched) ?_
  dsimp only
  intro guard
  exact configuration.payloadReady 4027 cut x.Rn s .MemAtomicOp_CAS (x.L == 1#1) (x.o0 == 1#1)
    word width rfl ready step.off encoding matched (backing guard)

theorem swp_branch_btt {real : Type} [SailReal real]
    (configuration : AtomicMemoryBranchScope context physicalBacking) (x : SWP.Fields) (s : State)
    (ready : UserReady SWP.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState SWP.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 5017 cut) va before →
        physicalBacking before va (dbytes (SWP.dsz x))
          (atomicAccess .MemAtomicOp_SWP ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 5017 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (SWP.encode x)) s := by
  have word : SWP.dsz x = 8 * dbytes (SWP.dsz x) := by
    unfold SWP.dsz
    split <;> decide
  have width : dbytes (SWP.dsz x) = 4 ∨ dbytes (SWP.dsz x) = 8 := by
    unfold SWP.dsz
    split <;> decide
  let cut := loadDecodeState SWP.form [] s
  have lse : featureAt s.regs .FEAT_LSE = true :=
    configuration.lse s matched
  refine Decode.swp_btt x s ready step lse
    (configuration.bumpedBti s cut rfl ready step.off encoding matched)
    (configuration.stackEntry 5017 cut x.Rn s rfl ready step.off encoding matched) ?_
  dsimp only
  intro guard
  exact configuration.payloadReady 5017 cut x.Rn s .MemAtomicOp_SWP ((x.A == 1#1) && (x.Rt != 31#5))
      (x.R == 1#1)
    word width rfl ready step.off encoding matched (backing guard)

theorem ldadd_branch_btt {real : Type} [SailReal real]
    (configuration : AtomicMemoryBranchScope context physicalBacking) (x : LDADD.Fields) (s : State)
    (ready : UserReady LDADD.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := bumpState 4368 (loadDecodeState LDADD.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        physicalBacking before va (dbytes (LDADD.dsz x))
          (atomicAccess AtomicOp.add.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDADD.encode x)) s := by
  have word : LDADD.dsz x = 8 * dbytes (LDADD.dsz x) := by
    unfold LDADD.dsz
    split <;> decide
  have width : dbytes (LDADD.dsz x) = 4 ∨ dbytes (LDADD.dsz x) = 8 := by
    unfold LDADD.dsz
    split <;> decide
  let cut := bumpState 4368 (loadDecodeState LDADD.form [] s)
  have lse : featureAt s.regs .FEAT_LSE = true :=
    configuration.lse s matched
  refine Decode.ldadd_btt x s ready step lse
    (configuration.bumpedBti s cut rfl ready step.off encoding matched)
    (configuration.stackEntry 4367 cut x.Rn s rfl ready step.off encoding matched) ?_
  dsimp only
  intro guard
  exact configuration.payloadReady 4367 cut x.Rn s AtomicOp.add.toMem
      ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
    word width rfl ready step.off encoding matched (backing guard)

theorem ldclr_branch_btt {real : Type} [SailReal real]
    (configuration : AtomicMemoryBranchScope context physicalBacking) (x : LDCLR.Fields) (s : State)
    (ready : UserReady LDCLR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := bumpState 4371 (loadDecodeState LDCLR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        physicalBacking before va (dbytes (LDCLR.dsz x))
          (atomicAccess AtomicOp.clr.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDCLR.encode x)) s := by
  have word : LDCLR.dsz x = 8 * dbytes (LDCLR.dsz x) := by
    unfold LDCLR.dsz
    split <;> decide
  have width : dbytes (LDCLR.dsz x) = 4 ∨ dbytes (LDCLR.dsz x) = 8 := by
    unfold LDCLR.dsz
    split <;> decide
  let cut := bumpState 4371 (loadDecodeState LDCLR.form [] s)
  have lse : featureAt s.regs .FEAT_LSE = true :=
    configuration.lse s matched
  refine Decode.ldclr_btt x s ready step lse
    (configuration.bumpedBti s cut rfl ready step.off encoding matched)
    (configuration.stackEntry 4367 cut x.Rn s rfl ready step.off encoding matched) ?_
  dsimp only
  intro guard
  exact configuration.payloadReady 4367 cut x.Rn s AtomicOp.clr.toMem
      ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
    word width rfl ready step.off encoding matched (backing guard)

theorem ldeor_branch_btt {real : Type} [SailReal real]
    (configuration : AtomicMemoryBranchScope context physicalBacking) (x : LDEOR.Fields) (s : State)
    (ready : UserReady LDEOR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := bumpState 4374 (loadDecodeState LDEOR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        physicalBacking before va (dbytes (LDEOR.dsz x))
          (atomicAccess AtomicOp.eor.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDEOR.encode x)) s := by
  have word : LDEOR.dsz x = 8 * dbytes (LDEOR.dsz x) := by
    unfold LDEOR.dsz
    split <;> decide
  have width : dbytes (LDEOR.dsz x) = 4 ∨ dbytes (LDEOR.dsz x) = 8 := by
    unfold LDEOR.dsz
    split <;> decide
  let cut := bumpState 4374 (loadDecodeState LDEOR.form [] s)
  have lse : featureAt s.regs .FEAT_LSE = true :=
    configuration.lse s matched
  refine Decode.ldeor_btt x s ready step lse
    (configuration.bumpedBti s cut rfl ready step.off encoding matched)
    (configuration.stackEntry 4367 cut x.Rn s rfl ready step.off encoding matched) ?_
  dsimp only
  intro guard
  exact configuration.payloadReady 4367 cut x.Rn s AtomicOp.eor.toMem
      ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
    word width rfl ready step.off encoding matched (backing guard)

theorem ldset_branch_btt {real : Type} [SailReal real]
    (configuration : AtomicMemoryBranchScope context physicalBacking) (x : LDSET.Fields) (s : State)
    (ready : UserReady LDSET.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := bumpState 4377 (loadDecodeState LDSET.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        physicalBacking before va (dbytes (LDSET.dsz x))
          (atomicAccess AtomicOp.set.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDSET.encode x)) s := by
  have word : LDSET.dsz x = 8 * dbytes (LDSET.dsz x) := by
    unfold LDSET.dsz
    split <;> decide
  have width : dbytes (LDSET.dsz x) = 4 ∨ dbytes (LDSET.dsz x) = 8 := by
    unfold LDSET.dsz
    split <;> decide
  let cut := bumpState 4377 (loadDecodeState LDSET.form [] s)
  have lse : featureAt s.regs .FEAT_LSE = true :=
    configuration.lse s matched
  refine Decode.ldset_btt x s ready step lse
    (configuration.bumpedBti s cut rfl ready step.off encoding matched)
    (configuration.stackEntry 4367 cut x.Rn s rfl ready step.off encoding matched) ?_
  dsimp only
  intro guard
  exact configuration.payloadReady 4367 cut x.Rn s AtomicOp.set.toMem
      ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
    word width rfl ready step.off encoding matched (backing guard)

@[expose] def atomicMemoryBranchForms
    (configuration : AtomicMemoryBranchScope context physicalBacking) : List
        (BranchDecodeForm context) :=
      [
  scopedBranchForm Forms.LoadStore.Atomic.CAS.form Forms.LoadStore.Atomic.CAS.encode _
    (fun real _ x s ready step latch configured backing =>
      cas_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Atomic.SWP.form Forms.LoadStore.Atomic.SWP.encode _
    (fun real _ x s ready step latch configured backing =>
      swp_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Atomic.LDADD.form Forms.LoadStore.Atomic.LDADD.encode _
    (fun real _ x s ready step latch configured backing =>
      ldadd_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Atomic.LDCLR.form Forms.LoadStore.Atomic.LDCLR.encode _
    (fun real _ x s ready step latch configured backing =>
      ldclr_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Atomic.LDEOR.form Forms.LoadStore.Atomic.LDEOR.encode _
    (fun real _ x s ready step latch configured backing =>
      ldeor_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Atomic.LDSET.form Forms.LoadStore.Atomic.LDSET.encode _
    (fun real _ x s ready step latch configured backing =>
      ldset_branch_btt (real := real) configuration x s ready step latch configured backing)
]

end IsaWitness.Std.UserView.Decode
end
