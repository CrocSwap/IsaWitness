/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedMemoryBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ExclusiveMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedTransferNoME
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Regime
open IsaWitness.Std.Forms.LoadStore.Ordered IsaWitness.Std.Forms.LoadStore.Exclusive
open IsaWitness.Std.LdstKit.ExclStoreCU

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

variable {context : State → Prop}
    {readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {loadBacking : BitVec 5 → Nat → Bool → State → Prop}
    {storeBacking : BitVec 5 → Nat → Bool → Bool → State → Prop}

theorem ldar_branch_btt {real : Type} [SailReal real]
    (configuration : OrderedMemoryBranchScope context readBacking writeBacking) (x : LDAR.Fields)
        (s : State)
    (ready : UserReady LDAR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState LDAR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        readBacking before va (dbytes (LDAR.dsz x))
          (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDAR.encode x)) s := by
  have width : dbytes (LDAR.dsz x) = 1 ∨ dbytes (LDAR.dsz x) = 2 ∨ dbytes (LDAR.dsz x) = 4 ∨
      dbytes (LDAR.dsz x) = 8 ∨ dbytes (LDAR.dsz x) = 16 := by
    unfold LDAR.dsz
    split <;> decide
  let cut := loadDecodeState LDAR.form [] s
  refine ldar_btt x s ready step
    (configuration.takenBti s ready step.off encoding matched)
    (configuration.stackEntry x.Rn s ready step.off encoding matched) ?_
  dsimp only
  intro guard va before selected
  exact configuration.read s x.Rn (LDAR.dsz x) va before ready step.off encoding matched
    width selected (backing guard va before selected)

theorem ldarb_branch_btt {real : Type} [SailReal real]
    (configuration : OrderedMemoryBranchScope context readBacking writeBacking) (x : LDARB.Fields)
        (s : State)
    (ready : UserReady LDARB.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState LDARB.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        readBacking before va (dbytes 8)
          (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDARB.encode x)) s := by
  have width : dbytes 8 = 1 ∨ dbytes 8 = 2 ∨ dbytes 8 = 4 ∨
      dbytes 8 = 8 ∨ dbytes 8 = 16 := by
    decide
  let cut := loadDecodeState LDARB.form [] s
  refine ldarb_btt x s ready step
    (configuration.takenBti s ready step.off encoding matched)
    (configuration.stackEntry x.Rn s ready step.off encoding matched) ?_
  dsimp only
  intro guard va before selected
  exact configuration.read s x.Rn 8 va before ready step.off encoding matched
    width selected (backing guard va before selected)

theorem stlr_branch_btt {real : Type} [SailReal real]
    (configuration : OrderedMemoryBranchScope context readBacking writeBacking) (x : STLR.Fields)
        (s : State)
    (ready : UserReady STLR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState STLR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        writeBacking before (BitVec.addInt va 0) (dbytes (STLR.dsz x))
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (STLR.encode x)) s := by
  have width : dbytes (STLR.dsz x) = 1 ∨ dbytes (STLR.dsz x) = 2 ∨ dbytes (STLR.dsz x) = 4 ∨
      dbytes (STLR.dsz x) = 8 ∨ dbytes (STLR.dsz x) = 16 := by
    unfold STLR.dsz
    split <;> decide
  let cut := loadDecodeState STLR.form [] s
  refine stlr_btt x s ready step
    (configuration.takenBti s ready step.off encoding matched)
    (configuration.stackEntry x.Rn s ready step.off encoding matched) ?_
  dsimp only
  intro guard va before selected
  exact configuration.write s x.Rn x.Rt (STLR.dsz x) va before ready step.off encoding matched
    width selected (backing guard va before selected)

theorem stlrb_branch_btt {real : Type} [SailReal real]
    (configuration : OrderedMemoryBranchScope context readBacking writeBacking) (x : STLRB.Fields)
        (s : State)
    (ready : UserReady STLRB.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState STLRB.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        writeBacking before (BitVec.addInt va 0) (dbytes 8)
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (STLRB.encode x)) s := by
  have width : dbytes 8 = 1 ∨ dbytes 8 = 2 ∨ dbytes 8 = 4 ∨
      dbytes 8 = 8 ∨ dbytes 8 = 16 := by
    decide
  let cut := loadDecodeState STLRB.form [] s
  refine stlrb_btt x s ready step
    (configuration.takenBti s ready step.off encoding matched)
    (configuration.stackEntry x.Rn s ready step.off encoding matched) ?_
  dsimp only
  intro guard va before selected
  exact configuration.write s x.Rn x.Rt 8 va before ready step.off encoding matched
    width selected (backing guard va before selected)

theorem ldxr_branch_btt {real : Type} [SailReal real]
    (configuration : ExclusiveMemoryBranchScope context loadBacking storeBacking)
        (x : LDXR.Fields) (s : State)
    (ready : UserReady LDXR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState LDXR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      loadBacking x.Rn (dbytes (LDXR.dsz x)) false cut) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDXR.encode x)) s := by
  have width : dbytes (LDXR.dsz x) = 4 ∨ dbytes (LDXR.dsz x) = 8 := by
    unfold LDXR.dsz
    split <;> decide
  refine ldxr_btt x s ready step
    (configuration.takenBti s (loadDecodeState LDXR.form [] s) rfl ready step.off encoding matched) ?_
  dsimp only
  intro guard
  exact configuration.load s (loadDecodeState LDXR.form [] s) x.Rn x.Rt false (LDXR.dsz x)
    width rfl ready step.off encoding matched (backing guard)

theorem ldaxr_branch_btt {real : Type} [SailReal real]
    (configuration : ExclusiveMemoryBranchScope context loadBacking storeBacking)
        (x : LDAXR.Fields) (s : State)
    (ready : UserReady LDAXR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := loadDecodeState LDAXR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      loadBacking x.Rn (dbytes (LDAXR.dsz x)) true cut) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDAXR.encode x)) s := by
  have width : dbytes (LDAXR.dsz x) = 4 ∨ dbytes (LDAXR.dsz x) = 8 := by
    unfold LDAXR.dsz
    split <;> decide
  refine ldaxr_btt x s ready step
    (configuration.takenBti s (loadDecodeState LDAXR.form [] s) rfl ready step.off encoding matched) ?_
  dsimp only
  intro guard
  exact configuration.load s (loadDecodeState LDAXR.form [] s) x.Rn x.Rt true (LDAXR.dsz x)
    width rfl ready step.off encoding matched (backing guard)

theorem stxr_branch_btt {real : Type} [SailReal real]
    (configuration : ExclusiveMemoryBranchScope context loadBacking storeBacking)
        (x : STXR.Fields) (s : State)
    (ready : UserReady STXR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let decoded := loadDecodeState STXR.form [] s
      let afterRt := if x.Rs.toNat == x.Rt.toNat then bumpState 1193 decoded else decoded
      let cut := if (x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31) then bumpState 1190 afterRt else afterRt
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      storeBacking x.Rn (dbytes (STXR.dsz x)) false
        ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)) cut) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (STXR.encode x)) s := by
  have width : dbytes (STXR.dsz x) = 4 ∨ dbytes (STXR.dsz x) = 8 := by
    unfold STXR.dsz
    split <;> decide
  refine stxr_btt x s ready step
    (fun t regs => configuration.takenBti s t regs ready step.off encoding matched) ?_
  dsimp only
  intro guard
  let decoded := loadDecodeState STXR.form [] s
  let afterRt := if x.Rs.toNat == x.Rt.toNat then bumpState 1193 decoded else decoded
  let cut := if (x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31) then bumpState 1190 afterRt else afterRt
  have regs : cut.regs = (loadDecodeState STXR.form [] s).regs := by
    dsimp only [cut, afterRt]
    split <;> split <;> rfl
  exact configuration.store s cut x.Rn x.Rs x.Rt false ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31))
    (x.Rs.toNat == x.Rt.toNat) (STXR.dsz x) width regs ready step.off encoding matched
        (backing guard)

theorem stlxr_branch_btt {real : Type} [SailReal real]
    (configuration : ExclusiveMemoryBranchScope context loadBacking storeBacking)
        (x : STLXR.Fields) (s : State)
    (ready : UserReady STLXR.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let decoded := loadDecodeState STLXR.form [] s
      let afterRt := if x.Rs.toNat == x.Rt.toNat then bumpState 1193 decoded else decoded
      let cut := if (x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31) then bumpState 1190 afterRt else afterRt
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      storeBacking x.Rn (dbytes (STLXR.dsz x)) true
        ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)) cut) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (STLXR.encode x)) s := by
  have width : dbytes (STLXR.dsz x) = 4 ∨ dbytes (STLXR.dsz x) = 8 := by
    unfold STLXR.dsz
    split <;> decide
  refine stlxr_btt x s ready step
    (fun t regs => configuration.takenBti s t regs ready step.off encoding matched) ?_
  dsimp only
  intro guard
  let decoded := loadDecodeState STLXR.form [] s
  let afterRt := if x.Rs.toNat == x.Rt.toNat then bumpState 1193 decoded else decoded
  let cut := if (x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31) then bumpState 1190 afterRt else afterRt
  have regs : cut.regs = (loadDecodeState STLXR.form [] s).regs := by
    dsimp only [cut, afterRt]
    split <;> split <;> rfl
  exact configuration.store s cut x.Rn x.Rs x.Rt true ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31))
    (x.Rs.toNat == x.Rt.toNat) (STLXR.dsz x) width regs ready step.off encoding matched
        (backing guard)

@[expose] def orderedMemoryBranchForms
    (configuration : OrderedMemoryBranchScope context readBacking writeBacking) :
    List (BranchDecodeForm context) := [
  scopedBranchForm Forms.LoadStore.Ordered.LDAR.form Forms.LoadStore.Ordered.LDAR.encode
    (fun x s => let cut := loadDecodeState Forms.LoadStore.Ordered.LDAR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        readBacking before va (dbytes (Forms.LoadStore.Ordered.LDAR.dsz x))
          (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut))
    (fun real _ x s ready step latch configured backing =>
      ldar_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Ordered.LDARB.form Forms.LoadStore.Ordered.LDARB.encode
    (fun x s => let cut := loadDecodeState Forms.LoadStore.Ordered.LDARB.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        readBacking before va (dbytes 8)
          (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut))
    (fun real _ x s ready step latch configured backing =>
      ldarb_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Ordered.STLR.form Forms.LoadStore.Ordered.STLR.encode
    (fun x s => let cut := loadDecodeState Forms.LoadStore.Ordered.STLR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        writeBacking before (BitVec.addInt va 0) (dbytes (Forms.LoadStore.Ordered.STLR.dsz x))
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut))
    (fun real _ x s ready step latch configured backing =>
      stlr_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Ordered.STLRB.form Forms.LoadStore.Ordered.STLRB.encode
    (fun x s => let cut := loadDecodeState Forms.LoadStore.Ordered.STLRB.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        writeBacking before (BitVec.addInt va 0) (dbytes 8)
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut))
    (fun real _ x s ready step latch configured backing =>
      stlrb_branch_btt (real := real) configuration x s ready step latch configured backing)
]

@[expose] def exclusiveMemoryBranchForms
    (configuration : ExclusiveMemoryBranchScope context loadBacking storeBacking) :
    List (BranchDecodeForm context) := [
  scopedBranchForm Forms.LoadStore.Exclusive.LDXR.form Forms.LoadStore.Exclusive.LDXR.encode _ (fun real _ x s ready step latch configured backing =>
      ldxr_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Exclusive.LDAXR.form Forms.LoadStore.Exclusive.LDAXR.encode _ (fun real _ x s ready step latch configured backing =>
      ldaxr_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Exclusive.STXR.form Forms.LoadStore.Exclusive.STXR.encode _ (fun real _ x s ready step latch configured backing =>
      stxr_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.Exclusive.STLXR.form Forms.LoadStore.Exclusive.STLXR.encode _ (fun real _ x s ready step latch configured backing =>
      stlxr_branch_btt (real := real) configuration x s ready step latch configured backing)
]

end IsaWitness.Std.UserView.Decode
end
