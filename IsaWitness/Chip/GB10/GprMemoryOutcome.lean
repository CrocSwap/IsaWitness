/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprStoreLiveness
public import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
public import IsaWitness.Chip.GB10.ReleaseBtiOutcome
import IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoME
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprStoreLiveness
import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PlainMemoryOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
import IsaWitness.Std.Kit.LoadStore.WbDecode
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
import all IsaWitness.Std.Forms.LoadStore.Unsigned.Ldr
import all IsaWitness.Std.Forms.LoadStore.Unsigned.Ldrh
import all IsaWitness.Std.Forms.LoadStore.Unscaled.Ldur
import all IsaWitness.Std.Forms.LoadStore.Unsigned.Str
import all IsaWitness.Std.Forms.LoadStore.Unscaled.Stur

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Exception
open IsaWitness.Std.MemStep
open IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

theorem gb10_dataAbortEntry_ready {s : State} {acc : AccessDescriptor}
    (isData : (acc.acctype == .AccessType_IFETCH) = false) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DataAbortEntryWith CycleEpilogueReady s acc := by
  intro va fault before shape access regs
  exact gb10_dataAbort_outcome va fault before (cycleExecReady_sameRegs regs phase) shape
    (by rw [access]; exact isData) (regs.symm ▸ latch) (regs.symm ▸ matched)

theorem gb10_stackFault_ready {s : State} (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs) :
    ∃ t, AArch64_SPAlignmentFault () (spCheckState s) = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t := by
  have regs := spChecked_regs s
  exact gb10_spAlignmentFault_outcome _ (cycleExecReady_sameRegs regs phase) (regs.symm ▸ matched)

private theorem releaseRead_transferOutcome {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (backing : GprReadReleaseBacking s va n acc) (gpr : acc.acctype = .AccessType_GPR)
    (data : DataLoadAcc acc) (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    Register.SPESampleInFlight.get s.regs = false ∧
      MemoryTransferOutcome (Mem_read va n acc) s CycleEpilogueReady := by
  obtain ⟨c, scope, lanes, memory, little, whole, bytes⟩ := backing
  have step := ((cycleExecReady_iff s).1 phase).1
  have quiet := catchQuiet_of_off s s step.off (same_refl' s)
  have prepared := plainGprReadReady_of_releaseBacking (by omega) scope lanes memory little gpr
    step.user (haltedAt_of_off step.off) quiet latch matched whole bytes
  exact ⟨scope.noSPE, prepared.transferOutcome gpr data unordered width (fun t regs =>
    gb10_dataAbortEntry_ready (by rw [gpr]; rfl) (cycleExecReady_sameRegs regs phase)
      (regs.symm ▸ latch) (regs.symm ▸ matched))⟩

private theorem releaseStore_transferOutcome {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (backing : GprStoreReleaseScope s va n acc) (gpr : acc.acctype = .AccessType_GPR)
    (store : StoreAcc acc) (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    Register.SPESampleInFlight.get s.regs = false ∧
      MemoryTransferOutcome (Mem_set va n acc value) s CycleEpilogueReady := by
  obtain ⟨c, scope, lanes, memory, little, whole, bytes⟩ := backing
  refine ⟨scope.noSPE, plainStore_transferOutcome scope store gpr memory little value width lanes
    (fun qty alt member pa attrs ng gp result => ordinaryRamSpan (by omega) (whole qty alt member pa attrs ng gp result))
    ?_ (fun t regs => gb10_dataAbortEntry_ready (by rw [gpr]; rfl)
      (cycleExecReady_sameRegs regs phase) (regs.symm ▸ latch) (regs.symm ▸ matched))⟩
  intro crosses i hi aligned t regs stable alt member pa attrs ng gp result
  obtain ⟨ram, away⟩ := bytes crosses i hi aligned t regs stable alt member pa attrs ng gp result
  obtain ⟨ordinary, bound⟩ := ordinaryRamSpan (pa := pa) (n := 1) (by decide) (fun j hj => by
    simpa only [show j = 0 by omega, Nat.add_zero] using ram)
  exact ⟨by simpa only [Nat.add_zero] using ordinary 0 (by decide), bound, away⟩

/-- Use a checked decode result to retain readiness and exclude SError at the instruction latch. -/
theorem gb10_memoryDecode_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (word : BitVec 32) (s : State) (off : Debug.Off s)
    (decoded : MemoryBodyOutcome CycleExecReady
      ((__DecodeA64 (real := real) s.regs._PC.toNat word : SailM Unit) s))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 word : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 word) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 word : SailM Unit) s) := by
  have noSee := (MemoryBodyOutcome.checked (s := s) decoded).2.1
  have routed := decodeExecute_eq_of_noSee word s off noSee
  have h : MemoryBodyOutcome CycleExecReady ((__DecodeExecute (real := real) .__A64 word : SailM Unit) s) := by
    rw [routed]
    exact decoded
  have checked := (h.strengthen (fun value t returned => by cases value; exact extra t returned)).checked
  exact ⟨checked.1, checked.2.2⟩

theorem gb10_memoryBti_outcome {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (x : F) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x) (loadDecodeState form sites s))
    (ordinary : let cut := loadDecodeState form sites s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      MemoryBodyOutcome CycleExecReady (body x cut)) :
    MemoryBodyOutcome CycleExecReady ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := by
  let cut := loadDecodeState form sites s
  have regs : cut.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  rcases decodeA64_bti_outcome_at x s ready dispatch with ⟨guard, exactBody⟩ | ⟨_, _, exactTaken⟩
  · rw [exactBody]
    exact ordinary guard
  · have atCut := cycleExecReady_sameRegs regs (cycleExecReady_see s form.seeIndex phase)
    have encoding : ThisInstrA64 cut.regs := by rw [regs]; exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
    have chip : MatchesChipFull gb10 cut.regs := by rw [regs]; exact matched
    obtain ⟨t, taken, ready⟩ := gb10_branchTargetException_outcome (pcBits cut) cut atCut encoding chip
    dsimp only [cut, loadDecodeState] at taken
    exact .inr ⟨t, by rw [exactTaken, EStateM.bind, taken], ready⟩

private theorem gprLoadBody_outcome {form : Form} (sites : List Nat) (s : State)
    (first second : Nat) (tag : Bool) (dsz regsize : Nat) (signed : Bool) (rn rt : BitVec 5) (offset : BitVec 64)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form sites s
      ∀ va before, SimdMemoryAddress rn (loadBaseState first second cut) va before →
        GprReadReleaseBacking before (va + offset) (dbytes dsz) (loadAccess first second tag cut)) :
    MemoryBodyOutcome CycleExecReady
      ((loadProg first second dsz regsize signed rn rt offset false false false tag).run (loadDecodeState form sites s)) := by
  let cut := loadDecodeState form sites s
  have regs : cut.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have atCut := cycleExecReady_sameRegs regs (cycleExecReady_see s form.seeIndex phase)
  have latchCut : ThisInstrA64 cut.regs := by rw [regs]; exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have chip : MatchesChipFull gb10 cut.regs := by rw [regs]; exact matched
  have baseRegs := loadBaseState_regs first second cut
  refine loadNoWritebackProg_memoryOutcome first second tag dsz regsize signed rn rt offset cut atCut
    (fun _ _ => gb10_stackFault_ready (cycleExecReady_sameRegs baseRegs atCut) (baseRegs.symm ▸ chip)) ?_
  intro va before selected
  have beforeRegs := selected.regs.trans baseRegs
  exact releaseRead_transferOutcome (backing va before selected) rfl
    ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl width (cycleExecReady_sameRegs beforeRegs atCut)
      (beforeRegs.symm ▸ latchCut) (beforeRegs.symm ▸ chip)

private theorem gprStoreBody_outcome {form : Form} (sites : List Nat) (s : State)
    (first second : Nat) (tag : Bool) (dsz : Nat) (rn rt : BitVec 5) (offset : BitVec 64)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form sites s
      ∀ va before, SimdMemoryAddress rn (loadBaseState first second cut) va before →
        GprStoreReleaseScope before (va + offset) (dbytes dsz) (storeAccess first second tag cut)) :
    MemoryBodyOutcome CycleExecReady
      ((storeProg first second dsz rn rt offset false false false false tag).run (loadDecodeState form sites s)) := by
  let cut := loadDecodeState form sites s
  have regs : cut.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have atCut := cycleExecReady_sameRegs regs (cycleExecReady_see s form.seeIndex phase)
  have latchCut : ThisInstrA64 cut.regs := by rw [regs]; exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have chip : MatchesChipFull gb10 cut.regs := by rw [regs]; exact matched
  have baseRegs := loadBaseState_regs first second cut
  refine storeNoWritebackProg_memoryOutcome first second tag dsz rn rt offset cut atCut
    (fun _ _ => gb10_stackFault_ready (cycleExecReady_sameRegs baseRegs atCut) (baseRegs.symm ▸ chip)) ?_
  intro va before selected
  have beforeRegs := selected.regs.trans baseRegs
  exact releaseStore_transferOutcome (backing va before selected) rfl
    ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ _ width (cycleExecReady_sameRegs beforeRegs atCut)
      (beforeRegs.symm ▸ latchCut) (beforeRegs.symm ▸ chip)

open Forms.LoadStore.LdrImmU in
theorem gb10_ldrImmU_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4471, 4472, 4473] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 (x.Rn.toNat != 31) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; split <;> decide
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  refine gb10_memoryBti_outcome (sites := [4471, 4472, 4473]) x s ready phase latch matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_
  dsimp only
  intro guard
  have executed := exec_eq x (loadDecodeState form [4471, 4472, 4473] s) (memReady_decode form.seeIndex [4471, 4472, 4473] (memReady_of ready))
  rw [executed]
  simpa only [execSpec, loadUProg, loadProg, wbTail, Bool.false_eq_true, ite_false] using
    (gprLoadBody_outcome [4471, 4472, 4473] s 4463 4464 (x.Rn.toNat != 31) (dsz x) (regsz x) false x.Rn x.Rt
    (offset x) width phase latch matched (backing guard))

open Forms.LoadStore.LdrhImmU in
theorem gb10_ldrhImmU_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4489, 4490, 4491] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 (x.Rn.toNat != 31) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; decide
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  refine gb10_memoryBti_outcome (sites := [4489, 4490, 4491]) x s ready phase latch matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_
  dsimp only
  intro guard
  have executed := exec_eq x (loadDecodeState form [4489, 4490, 4491] s) (memReady_decode form.seeIndex [4489, 4490, 4491] (memReady_of ready))
  rw [executed]
  simpa only [execSpec, loadUProg, loadProg, wbTail, Bool.false_eq_true, ite_false] using
    (gprLoadBody_outcome [4489, 4490, 4491] s 4463 4464 (x.Rn.toNat != 31) (dsz x) (regsz x) false x.Rn x.Rt
    (offset x) width phase latch matched (backing guard))

open Forms.LoadStore.Ldur in
theorem gb10_ldur_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4616, 4617, 4618] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4614 4615 (tc x) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; split <;> decide
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  let after := loadDecodeState form [4616, 4617, 4618] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have config : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag code.run code after feature config.nRW config.aa64el0 rfl).symm
  refine gb10_memoryBti_outcome (sites := [4616, 4617, 4618]) (body := fun _ => code.run) x s ready phase latch matched dispatch ?_
  dsimp only
  intro guard
  exact gprLoadBody_outcome [4616, 4617, 4618] s 4614 4615 (tc x) (dsz x) (regsz x) false x.Rn x.Rt
    (offset x) width phase latch matched (backing guard)

open Forms.LoadStore.StrImmU in
theorem gb10_strImmU_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4525, 4526, 4527] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprStoreReleaseScope before (va + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 (x.Rn.toNat != 31) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; split <;> decide
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  refine gb10_memoryBti_outcome (sites := [4525, 4526, 4527]) x s ready phase latch matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_
  dsimp only
  intro guard
  have executed := exec_eq x (loadDecodeState form [4525, 4526, 4527] s) (memReady_decode form.seeIndex [4525, 4526, 4527] (memReady_of ready))
  rw [executed]
  simpa only [execSpec, storeUProg, storeProg, storeDataProg, wbTail, Bool.false_eq_true, ite_false] using
    (gprStoreBody_outcome [4525, 4526, 4527] s 4463 4464 (x.Rn.toNat != 31) (dsz x) x.Rn x.Rt
    (offset x) width phase latch matched (backing guard))

open Forms.LoadStore.Stur in
theorem gb10_stur_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4637, 4638, 4639] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprStoreReleaseScope before (va + offset x) (dbytes (dsz x))
          (storeAccess 4614 4615 (tc x) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; split <;> decide
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  let after := loadDecodeState form [4637, 4638, 4639] s
  let code := storeProg 4614 4615 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have config : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapST,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag code.run code after feature config.nRW config.aa64el0 rfl).symm
  refine gb10_memoryBti_outcome (sites := [4637, 4638, 4639]) (body := fun _ => code.run) x s ready phase latch matched dispatch ?_
  dsimp only
  intro guard
  exact gprStoreBody_outcome [4637, 4638, 4639] s 4614 4615 (tc x) (dsz x) x.Rn x.Rt
    (offset x) width phase latch matched (backing guard)


end IsaWitness.Chip.GB10
end
