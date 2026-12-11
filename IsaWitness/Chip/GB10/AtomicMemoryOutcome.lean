/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprPairLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicTransferNoME
import IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicMemoryNoME
import IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprPairLiveness
import all IsaWitness.Chip.GB10.ScalarIndexLiveness
import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicTransferNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.MemFeatureGate
public import IsaWitness.Std.Forms.LoadStore.Atomic.CAS
public import IsaWitness.Std.Forms.LoadStore.Atomic.SWP
public import IsaWitness.Std.Forms.LoadStore.Atomic.LDADD
public import IsaWitness.Std.Forms.LoadStore.Atomic.LDCLR
public import IsaWitness.Std.Forms.LoadStore.Atomic.LDEOR
public import IsaWitness.Std.Forms.LoadStore.Atomic.LDSET
import all IsaWitness.Std.Forms.LoadStore.Atomic.CAS
import all IsaWitness.Std.Forms.LoadStore.Atomic.SWP
import all IsaWitness.Std.Forms.LoadStore.Atomic.LDADD
import all IsaWitness.Std.Forms.LoadStore.Atomic.LDCLR
import all IsaWitness.Std.Forms.LoadStore.Atomic.LDEOR
import all IsaWitness.Std.Forms.LoadStore.Atomic.LDSET

public import IsaWitness.Chip.GB10.AtomicMemoryLiveness
public import IsaWitness.Chip.GB10.GprIndexOutcome
public import IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicBodyOutcome
public import IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicTransferTerminal
import all IsaWitness.Chip.GB10.GprIndexOutcome
import all IsaWitness.Chip.GB10.AtomicMemoryLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PlainMemoryOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem IsaWitness.Std.LdstKit
open IsaWitness.Std.LdstKit.MemFeatureGate IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Forms.LoadStore.Atomic

namespace IsaWitness.Chip.GB10
set_option autoImplicit false


private theorem atomicStack_ready (site : Nat) (cut : State) (rn : BitVec 5)
    (phase : CycleExecReady cut) (matched : MatchesChipFull gb10 cut.regs) :
    AtomicStackOutcome rn (atomicBaseState site cut) := by
  intro _ _
  have regs := atomicBaseState_regs site cut
  exact gb10_stackFault_ready (cycleExecReady_sameRegs regs phase) (regs.symm ▸ matched)

private theorem atomicPayload_ready (site : Nat) (cut : State) (rn : BitVec 5)
    (op : MemAtomicOp) (acquire release : Bool) {bits n : Nat} (word : bits = 8 * n)
    (width : n = 4 ∨ n = 8)
    (phase : CycleExecReady cut) (encoding : ThisInstrA64 cut.regs) (matched : MatchesChipFull gb10 cut.regs)
    (backing : ∀ va before, SimdMemoryAddress rn (atomicBaseState site cut) va before →
      AtomicReleaseBacking before va n (atomicAccess op acquire release (rn.toNat != 31) site cut)) :
    AtomicPayloadOutcome bits rn (atomicBaseState site cut)
      (atomicAccess op acquire release (rn.toNat != 31) site cut) := by
  subst bits
  intro va before selected cmp operand payloadAt sameRegs sameMem
  let acc := atomicAccess op acquire release (rn.toNat != 31) site cut
  have desc : AtomicAcc acc := atomicAcc_of_builder _ _ _ _ _ _
  have regs := sameRegs.trans (selected.regs.trans (atomicBaseState_regs site cut))
  have profile : MatchesChipFull gb10 payloadAt.regs := regs.symm ▸ matched
  obtain ⟨c, scope, memory, little, ram⟩ := backing va before selected
  have atCut := inScope_same_regs_mem scope sameRegs sameMem
  have atMemory : MemPremises payloadAt :=
    ⟨sameRegs ▸ memory.lse2, sameRegs ▸ memory.noMTE2,
      (runVal_regs (alignmentEnforced_det before scope.execEL0) sameRegs).trans memory.noAlignCheck⟩
  have noStoreOnly : featureAt payloadAt.regs .FEAT_MTE_STORE_ONLY = false :=
    featureAt_of_commonFeature (matchesChip_of_full profile) (by decide)
  have backingAt : memOf payloadAt = memOf before := by unfold memOf; rw [sameMem]
  exact memAtomic_normal_or_fault_with_terminal cmp operand atCut desc atMemory noStoreOnly (sameRegs ▸ little)
    (by omega) (by
      rw [backingAt]
      intro alt member pa attrs ng gp result
      obtain ⟨ordinary, _, bytes⟩ := releaseRead_backedConditions (by omega) (ram alt member pa attrs ng gp result)
      exact ⟨ordinary, by simpa only [Kit.Closure.UserOnly.ReadBacked, sameMem] using bytes⟩)
    (gb10_dataAbortEntry_ready (by rw [desc.gpr]; rfl) (cycleExecReady_sameRegs regs phase)
      (regs.symm ▸ encoding) profile)

private theorem atomicLd_selected {F real : Type} [SailReal real] {form : Form} {Extra : State → Prop}
    {encode : F → BitVec 32} {decode : Bool → F → Prog}
    (dispatch : EodCases.DecodeEq form encode decode [])
    (x : F) (s : State) (rn rs rt : BitVec 5) (op : MemAtomicOp) (acquire release isLoad : Bool)
    (site bits n : Nat) (word : bits = 8 * n) (width : n = 4 ∨ n = 8)
    (program : ∀ b, decode b x = lseBumpEodProg b site (atomicLdProg acquire release isLoad op bits bits rn rs rt))
    (ready : UserReady form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := bumpState site (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va n (atomicAccess op acquire release (rn.toNat != 31) 4367 cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let flag := featureAt s.regs .FEAT_BTI
  let decoded := loadDecodeState form [] s
  let cut := bumpState site decoded
  let action := atomicLdProg acquire release isLoad op bits bits rn rs rt
  have result : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s = (decode flag x).run decoded := by
    simpa only [decoded, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps]
      using dispatch flag real x s.regs._PC.toNat s ready rfl
  apply gb10_memoryDecode_selected (encode x) s ((cycleExecReady_iff s).1 phase).1.off ?_ extra
  rw [result]
  have atCut : cut.regs = decoded.regs := rfl
  obtain ⟨hPhase, hEnc, profile⟩ := gprIndexedPrefix (form := form) [] s cut atCut phase encoding matched
  have lse : featureAt decoded.regs .FEAT_LSE = true := featureAt_of_commonFeature (matchesChip_of_full profile) (by decide)
  rw [program]
  have exactGate : (lseBumpEodProg flag site action).run decoded = (EodCases.eodW flag action).run cut := by
    simp only [lseBumpEodProg, Prog.run_test, lse, ite_true, Prog.run_bump, cut]
  rw [exactGate]
  have ordinary (guard : featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) :
      MemoryBodyOutcome CycleExecReady (action.run cut) :=
    atomicLdProg_ready acquire release isLoad op bits bits rn rs rt cut hPhase
      (atomicStack_ready 4367 cut rn hPhase profile)
      (atomicPayload_ready 4367 cut rn op acquire release word width hPhase hEnc profile (backing guard))
  have feature : featureAt cut.regs .FEAT_BTI = flag := rfl
  cases b : flag
  · simpa only [EodCases.eodW, Bool.false_eq_true, ite_false] using ordinary (.inl (feature.trans b))
  · cases fault : btiFault cut
    · simpa only [EodCases.eodW, ite_true, Prog.run_test, fault, Bool.false_eq_true, ite_false] using ordinary (.inr fault)
    · obtain ⟨t, taken, ended⟩ := gb10_branchTargetException_outcome (pcBits cut) cut hPhase hEnc profile
      simp only [EodCases.eodW, ite_true, Prog.run_test, fault, EodCases.bteCall, Prog.run_call,
        IsaWitness.Std.Call.run, Exc.run, taken]
      exact .inr ⟨t, rfl, ended⟩

theorem gb10_cas_selected {real : Type} [SailReal real] {Extra : State → Prop} (x : CAS.Fields) (s : State)
    (ready : UserReady CAS.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState CAS.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4027 cut) va before →
        AtomicReleaseBacking before va (dbytes (CAS.dsz x))
          (atomicAccess .MemAtomicOp_CAS (x.L == 1#1)
            (x.o0 == 1#1) (x.Rn.toNat != 31) 4027 cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (CAS.encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (CAS.encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (CAS.encode x) : SailM Unit) s) := by
  have word : CAS.dsz x = 8 * dbytes (CAS.dsz x) := by unfold CAS.dsz; split <;> decide
  have width : dbytes (CAS.dsz x) = 4 ∨ dbytes (CAS.dsz x) = 8 := by unfold CAS.dsz; split <;> decide
  apply gb10_memoryDecode_selected (CAS.encode x) s ((cycleExecReady_iff s).1 phase).1.off ?_ extra
  refine gb10_memoryBti_outcome (sites := []) (body := _) x s ready phase encoding matched
    (CAS.decode_eq real x _ s ready) ?_
  dsimp only
  intro guard
  let cut := loadDecodeState CAS.form [] s
  have executed := CAS.exec_eq x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))
  rw [executed]
  obtain ⟨atCut, enc, profile⟩ := gprIndexedPrefix (form := CAS.form) [] s cut rfl phase encoding matched
  have lse : featureAt cut.regs .FEAT_LSE = true := featureAt_of_commonFeature (matchesChip_of_full profile) (by decide)
  change MemoryBodyOutcome CycleExecReady ((featGuardProg .FEAT_LSE _).run cut)
  simp only [featGuardProg, Prog.run_test, lse, ite_true]
  exact casSingleProg_ready (x.L == 1#1) (x.o0 == 1#1) (CAS.dsz x) (CAS.dsz x)
    x.Rn x.Rs x.Rt cut atCut (atomicStack_ready 4027 cut x.Rn atCut profile)
    (atomicPayload_ready 4027 cut x.Rn .MemAtomicOp_CAS (x.L == 1#1) (x.o0 == 1#1)
      word width atCut enc profile (backing guard))

theorem gb10_swp_selected {real : Type} [SailReal real] {Extra : State → Prop} (x : SWP.Fields) (s : State)
    (ready : UserReady SWP.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState SWP.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 5017 cut) va before →
        AtomicReleaseBacking before va (dbytes (SWP.dsz x))
          (atomicAccess .MemAtomicOp_SWP ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 5017 cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (SWP.encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (SWP.encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (SWP.encode x) : SailM Unit) s) := by
  have word : SWP.dsz x = 8 * dbytes (SWP.dsz x) := by unfold SWP.dsz; split <;> decide
  have width : dbytes (SWP.dsz x) = 4 ∨ dbytes (SWP.dsz x) = 8 := by unfold SWP.dsz; split <;> decide
  apply gb10_memoryDecode_selected (SWP.encode x) s ((cycleExecReady_iff s).1 phase).1.off ?_ extra
  refine gb10_memoryBti_outcome (sites := []) (body := _) x s ready phase encoding matched
    (SWP.decode_eq real x _ s ready) ?_
  dsimp only
  intro guard
  let cut := loadDecodeState SWP.form [] s
  have executed := SWP.exec_eq x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))
  rw [executed]
  obtain ⟨atCut, enc, profile⟩ := gprIndexedPrefix (form := SWP.form) [] s cut rfl phase encoding matched
  have lse : featureAt cut.regs .FEAT_LSE = true := featureAt_of_commonFeature (matchesChip_of_full profile) (by decide)
  change MemoryBodyOutcome CycleExecReady ((featGuardProg .FEAT_LSE _).run cut)
  simp only [featGuardProg, Prog.run_test, lse, ite_true]
  exact swpSingleProg_ready ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (SWP.dsz x) (SWP.dsz x)
    x.Rn x.Rs x.Rt cut atCut (atomicStack_ready 5017 cut x.Rn atCut profile)
    (atomicPayload_ready 5017 cut x.Rn .MemAtomicOp_SWP ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
      word width atCut enc profile (backing guard))

theorem gb10_ldadd_selected {real : Type} [SailReal real] {Extra : State → Prop} (x : LDADD.Fields) (s : State)
    (ready : UserReady LDADD.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := bumpState 4368 (loadDecodeState LDADD.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDADD.dsz x))
          (atomicAccess AtomicOp.add.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (LDADD.encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (LDADD.encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (LDADD.encode x) : SailM Unit) s) := by
  have word : LDADD.dsz x = 8 * dbytes (LDADD.dsz x) := by unfold LDADD.dsz; split <;> decide
  have width : dbytes (LDADD.dsz x) = 4 ∨ dbytes (LDADD.dsz x) = 8 := by unfold LDADD.dsz; split <;> decide
  exact atomicLd_selected LDADD.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.add.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4368 (LDADD.dsz x) (dbytes (LDADD.dsz x)) word width (fun _ => rfl) ready phase encoding matched backing extra

theorem gb10_ldclr_selected {real : Type} [SailReal real] {Extra : State → Prop} (x : LDCLR.Fields) (s : State)
    (ready : UserReady LDCLR.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := bumpState 4371 (loadDecodeState LDCLR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDCLR.dsz x))
          (atomicAccess AtomicOp.clr.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (LDCLR.encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (LDCLR.encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (LDCLR.encode x) : SailM Unit) s) := by
  have word : LDCLR.dsz x = 8 * dbytes (LDCLR.dsz x) := by unfold LDCLR.dsz; split <;> decide
  have width : dbytes (LDCLR.dsz x) = 4 ∨ dbytes (LDCLR.dsz x) = 8 := by unfold LDCLR.dsz; split <;> decide
  exact atomicLd_selected LDCLR.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.clr.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4371 (LDCLR.dsz x) (dbytes (LDCLR.dsz x)) word width (fun _ => rfl) ready phase encoding matched backing extra

theorem gb10_ldeor_selected {real : Type} [SailReal real] {Extra : State → Prop} (x : LDEOR.Fields) (s : State)
    (ready : UserReady LDEOR.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := bumpState 4374 (loadDecodeState LDEOR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDEOR.dsz x))
          (atomicAccess AtomicOp.eor.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (LDEOR.encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (LDEOR.encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (LDEOR.encode x) : SailM Unit) s) := by
  have word : LDEOR.dsz x = 8 * dbytes (LDEOR.dsz x) := by unfold LDEOR.dsz; split <;> decide
  have width : dbytes (LDEOR.dsz x) = 4 ∨ dbytes (LDEOR.dsz x) = 8 := by unfold LDEOR.dsz; split <;> decide
  exact atomicLd_selected LDEOR.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.eor.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4374 (LDEOR.dsz x) (dbytes (LDEOR.dsz x)) word width (fun _ => rfl) ready phase encoding matched backing extra

theorem gb10_ldset_selected {real : Type} [SailReal real] {Extra : State → Prop} (x : LDSET.Fields) (s : State)
    (ready : UserReady LDSET.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := bumpState 4377 (loadDecodeState LDSET.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDSET.dsz x))
          (atomicAccess AtomicOp.set.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (LDSET.encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (LDSET.encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (LDSET.encode x) : SailM Unit) s) := by
  have word : LDSET.dsz x = 8 * dbytes (LDSET.dsz x) := by unfold LDSET.dsz; split <;> decide
  have width : dbytes (LDSET.dsz x) = 4 ∨ dbytes (LDSET.dsz x) = 8 := by unfold LDSET.dsz; split <;> decide
  exact atomicLd_selected LDSET.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.set.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4377 (LDSET.dsz x) (dbytes (LDSET.dsz x)) word width (fun _ => rfl) ready phase encoding matched backing extra


end IsaWitness.Chip.GB10
end
