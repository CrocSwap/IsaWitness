/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprMemoryOutcome
public import IsaWitness.Chip.GB10.ScalarIndexLiveness
public import IsaWitness.Chip.GB10.IndexedMemoryBodyOutcome
import all IsaWitness.Chip.GB10.GprMemoryOutcome
import all IsaWitness.Chip.GB10.IndexedMemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
import IsaWitness.Std.Kit.LoadStore.WbDecode

import all IsaWitness.Std.Forms.LoadStore.Index.LdrPost
import all IsaWitness.Std.Forms.LoadStore.Index.LdrPre
import all IsaWitness.Std.Forms.LoadStore.Index.LdrbPost
import all IsaWitness.Std.Forms.LoadStore.Index.LdrbPre
import all IsaWitness.Std.Forms.LoadStore.Index.StrPost
import all IsaWitness.Std.Forms.LoadStore.Index.StrPre
import all IsaWitness.Std.Forms.LoadStore.Index.StrbPost
import all IsaWitness.Std.Forms.LoadStore.Index.StrbPre
import all IsaWitness.Std.Forms.LoadStore.Index.LdrhPost
import all IsaWitness.Std.Forms.LoadStore.Index.LdrhPre
import all IsaWitness.Std.Forms.LoadStore.Index.LdrsbPost
import all IsaWitness.Std.Forms.LoadStore.Index.LdrsbPre
import all IsaWitness.Std.Forms.LoadStore.Index.LdrshPost
import all IsaWitness.Std.Forms.LoadStore.Index.LdrswPost
import all IsaWitness.Std.Forms.LoadStore.Index.LdrswPre
import all IsaWitness.Std.Forms.LoadStore.Index.StrhPost
import all IsaWitness.Std.Forms.LoadStore.Index.StrhPre

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Regime IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Exception

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

theorem gb10_memoryDecode_selected_with_undefined {real : Type} [SailReal real] {Extra : State → Prop}
    (word : BitVec 32) (s : State) (off : Debug.Off s)
    (decoded : MemoryDecodeOutcome CycleExecReady
      ((__DecodeA64 (real := real) s.regs._PC.toNat word : SailM Unit) s))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 word : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 word) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 word : SailM Unit) s) := by
  have noSee := (MemoryDecodeOutcome.checked (s := s) decoded).2.1
  have routed := decodeExecute_eq_of_noSee word s off noSee
  have h : MemoryDecodeOutcome CycleExecReady ((__DecodeExecute (real := real) .__A64 word : SailM Unit) s) := by
    rw [routed]
    exact decoded
  have checked := (h.strengthen (fun t outcome => extra t (by
    rcases outcome with ⟨v, returned⟩ | undefined
    · cases v
      exact .inl returned
    · exact .inr undefined))).checked
  exact ⟨checked.1, checked.2.2⟩

private theorem gprIndexLoadBody_outcome (cut : State)
    (first second : Nat) (tag : Bool) (dsz regsize : Nat) (signed : Bool) (rn rt : BitVec 5)
    (offset : BitVec 64) (post wb wbUnknown : Bool)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (phase : CycleExecReady cut) (latch : ThisInstrA64 cut.regs) (matched : MatchesChipFull gb10 cut.regs)
    (backing : ∀ va before, SimdMemoryAddress rn (loadBaseState first second cut) va before →
      GprReadReleaseBacking before (if post then va else va + offset) (dbytes dsz) (loadAccess first second tag cut)) :
    MemoryBodyOutcome CycleExecReady
      ((loadProg first second dsz regsize signed rn rt offset post wb wbUnknown tag).run cut) := by
  have baseRegs := loadBaseState_regs first second cut
  refine indexLoadProg_memoryOutcome first second dsz regsize signed rn rt offset post wb wbUnknown tag phase
    (fun _ _ => gb10_stackFault_ready (cycleExecReady_sameRegs baseRegs phase) (baseRegs.symm ▸ matched)) ?_
  intro va before selected
  have regs := selected.regs.trans baseRegs
  exact releaseRead_transferOutcome (backing va before selected) rfl
    ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl width (cycleExecReady_sameRegs regs phase)
      (regs.symm ▸ latch) (regs.symm ▸ matched)

private theorem gprIndexStoreBody_outcome (cut : State)
    (first second : Nat) (tag : Bool) (dsz : Nat) (rn rt : BitVec 5)
    (offset : BitVec 64) (post wb rtUnknown : Bool)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (phase : CycleExecReady cut) (latch : ThisInstrA64 cut.regs) (matched : MatchesChipFull gb10 cut.regs)
    (backing : ∀ va before, SimdMemoryAddress rn (loadBaseState first second cut) va before →
      let atWrite := if rtUnknown then bumpState 6 before else before
      GprStoreReleaseScope atWrite (if post then va else va + offset) (dbytes dsz) (storeAccess first second tag cut)) :
    MemoryBodyOutcome CycleExecReady
      ((storeProg first second dsz rn rt offset post wb false rtUnknown tag).run cut) := by
  have baseRegs := loadBaseState_regs first second cut
  refine indexStoreProg_memoryOutcome first second dsz rn rt offset post wb rtUnknown tag phase
    (fun _ _ => gb10_stackFault_ready (cycleExecReady_sameRegs baseRegs phase) (baseRegs.symm ▸ matched)) ?_
  intro va before selected
  let atWrite := if rtUnknown then bumpState 6 before else before
  have regs : atWrite.regs = cut.regs := by
    dsimp only [atWrite]
    split <;> exact selected.regs.trans baseRegs
  have outcome : ∀ value, Register.SPESampleInFlight.get atWrite.regs = false ∧
      MemoryTransferOutcome (Mem_set (if post then va else va + offset) (dbytes dsz) (storeAccess first second tag cut) value)
        atWrite CycleEpilogueReady := fun value =>
    releaseStore_transferOutcome (backing va before selected) rfl
      ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ value width
      (cycleExecReady_sameRegs regs phase) (regs.symm ▸ latch) (regs.symm ▸ matched)
  exact ⟨(outcome 0).1, fun value => (outcome value).2⟩

private theorem gprIndexedPrefix {form : Form} (sites : List Nat) (s t : State)
    (regs : t.regs = (loadDecodeState form sites s).regs)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    CycleExecReady t ∧ ThisInstrA64 t.regs ∧ MatchesChipFull gb10 t.regs := by
  have atSee : t.regs = Register.SEE.set form.seeIndex s.regs := by
    simpa only [loadDecodeState, BtiStep.bumpsState_regs] using regs
  refine ⟨cycleExecReady_sameRegs atSee (cycleExecReady_see s form.seeIndex phase), ?_, ?_⟩
  · rw [atSee]; exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  · rw [atSee]; exact matched

private theorem gprIndexedLoad_selected {F real : Type} [SailReal real] {form : Form}
    {word : F → BitVec 32} {modelProg : Bool → F → Prog} {sites : List Nat} {Extra : State → Prop}
    (dispatch : EodCases.DecodeEq form word modelProg sites)
    (x : F) (s : State) (overlap : Bool) (first second : Nat) (tag : Bool)
    (dsz regsize : Nat) (signed : Bool) (rn rt : BitVec 5) (offset : BitVec 64) (post : Bool)
    (program : ∀ b, modelProg b x = wbOverlapLD b overlap
      (fun wb wbU => loadProg first second dsz regsize signed rn rt offset post wb wbU tag))
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := indexedEodState 1208 overlap (loadDecodeState form sites s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress rn (loadBaseState first second cut) va before →
        GprReadReleaseBacking before (if post then va else va + offset) (dbytes dsz) (loadAccess first second tag cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (word x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (word x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (word x) : SailM Unit) s) := by
  let after := loadDecodeState form sites s
  let cut := indexedEodState 1208 overlap after
  let feature := featureAt s.regs .FEAT_BTI
  let body wb wbU := loadProg first second dsz regsize signed rn rt offset post wb wbU tag
  have regs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have equal : featureAt after.regs .FEAT_BTI = feature := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = feature := by rw [regs]; exact equal
  have execute : (__DecodeA64 (real := real) s.regs._PC.toNat (word x) : SailM Unit) s =
      (wbOverlapLD feature overlap body).run after := by
    simpa only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, after, loadDecodeState, program, body]
      using dispatch feature real x s.regs._PC.toNat s ready rfl
  obtain ⟨afterPhase, _, _⟩ := gprIndexedPrefix sites s after rfl phase latch matched
  obtain ⟨cutPhase, cutLatch, cutChip⟩ := gprIndexedPrefix sites s cut regs phase latch matched
  apply gb10_memoryDecode_selected_with_undefined (word x) s ((cycleExecReady_iff s).1 phase).1.off ?_ extra
  rw [execute]
  refine loadIndexOverlap_memoryOutcome feature overlap body after equal afterPhase
    (fun _ _ => gb10_branchTargetException_outcome (pcBits cut) cut cutPhase cutLatch cutChip) ?_
  intro wb wbUnknown
  dsimp only
  intro guard
  exact gprIndexLoadBody_outcome cut first second tag dsz regsize signed rn rt offset post wb wbUnknown
    width cutPhase cutLatch cutChip (backing (guard.imp (fun no => atCut.trans no) id))

private theorem gprIndexedStore_selected {F real : Type} [SailReal real] {form : Form}
    {word : F → BitVec 32} {modelProg : Bool → F → Prog} {sites : List Nat} {Extra : State → Prop}
    (dispatch : EodCases.DecodeEq form word modelProg sites)
    (x : F) (s : State) (overlap : Bool) (first second : Nat) (tag : Bool)
    (dsz : Nat) (rn rt : BitVec 5) (offset : BitVec 64) (post : Bool)
    (program : ∀ b, modelProg b x = wbOverlapST b overlap
      (fun rtU => storeProg first second dsz rn rt offset post true false rtU tag))
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ rtUnknown : Bool, let cut := indexedEodState 1209 overlap (loadDecodeState form sites s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress rn (loadBaseState first second cut) va before →
        let atWrite := if rtUnknown then bumpState 6 before else before
        GprStoreReleaseScope atWrite (if post then va else va + offset) (dbytes dsz) (storeAccess first second tag cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (word x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (word x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (word x) : SailM Unit) s) := by
  let after := loadDecodeState form sites s
  let cut := indexedEodState 1209 overlap after
  let feature := featureAt s.regs .FEAT_BTI
  let body rtU := storeProg first second dsz rn rt offset post true false rtU tag
  have regs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have equal : featureAt after.regs .FEAT_BTI = feature := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = feature := by rw [regs]; exact equal
  have execute : (__DecodeA64 (real := real) s.regs._PC.toNat (word x) : SailM Unit) s =
      (wbOverlapST feature overlap body).run after := by
    simpa only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, after, loadDecodeState, program, body]
      using dispatch feature real x s.regs._PC.toNat s ready rfl
  obtain ⟨afterPhase, _, _⟩ := gprIndexedPrefix sites s after rfl phase latch matched
  obtain ⟨cutPhase, cutLatch, cutChip⟩ := gprIndexedPrefix sites s cut regs phase latch matched
  apply gb10_memoryDecode_selected_with_undefined (word x) s ((cycleExecReady_iff s).1 phase).1.off ?_ extra
  rw [execute]
  refine storeIndexOverlap_memoryOutcome feature overlap body after equal afterPhase
    (fun _ _ => gb10_branchTargetException_outcome (pcBits cut) cut cutPhase cutLatch cutChip) ?_
  intro rtUnknown
  dsimp only
  intro guard
  exact gprIndexStoreBody_outcome cut first second tag dsz rn rt offset post true rtUnknown
    width cutPhase cutLatch cutChip (backing rtUnknown (guard.imp (fun no => atCut.trans no) id))

open Forms.LoadStore.LdrImmPost in
theorem gb10_ldrPost_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before va (dbytes (dsz x)) (loadAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedLoad_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) (regsz x) false x.Rn x.Rt (offset x) true (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.LdrImmPre in
theorem gb10_ldrPre_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedLoad_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) (regsz x) false x.Rn x.Rt (offset x) false (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.LdrbImmPost in
theorem gb10_ldrbPost_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before va (dbytes (dsz x)) (loadAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedLoad_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) (regsz x) false x.Rn x.Rt (offset x) true (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.LdrbImmPre in
theorem gb10_ldrbPre_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedLoad_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) (regsz x) false x.Rn x.Rt (offset x) false (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.StrImmPost in
theorem gb10_strPost_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ rtUnknown : Bool, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        let atWrite := if rtUnknown then bumpState 6 before else before
        GprStoreReleaseScope atWrite va (dbytes (dsz x)) (storeAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedStore_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) x.Rn x.Rt (offset x) true (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.StrImmPre in
theorem gb10_strPre_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ rtUnknown : Bool, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        let atWrite := if rtUnknown then bumpState 6 before else before
        GprStoreReleaseScope atWrite (va + offset x) (dbytes (dsz x)) (storeAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedStore_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) x.Rn x.Rt (offset x) false (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.StrbImmPost in
theorem gb10_strbPost_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ rtUnknown : Bool, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        let atWrite := if rtUnknown then bumpState 6 before else before
        GprStoreReleaseScope atWrite va (dbytes (dsz x)) (storeAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedStore_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) x.Rn x.Rt (offset x) true (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.StrbImmPre in
theorem gb10_strbPre_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ rtUnknown : Bool, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        let atWrite := if rtUnknown then bumpState 6 before else before
        GprStoreReleaseScope atWrite (va + offset x) (dbytes (dsz x)) (storeAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedStore_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) x.Rn x.Rt (offset x) false (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.LdrhImmPost in
theorem gb10_ldrhPost_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before va (dbytes (dsz x)) (loadAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedLoad_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) (regsz x) false x.Rn x.Rt (offset x) true (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.LdrhImmPre in
theorem gb10_ldrhPre_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedLoad_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) (regsz x) false x.Rn x.Rt (offset x) false (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.LdrsbImmPost in
theorem gb10_ldrsbPost_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before va (dbytes (dsz x)) (loadAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedLoad_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) (regsz x) true x.Rn x.Rt (offset x) true (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.LdrsbImmPre in
theorem gb10_ldrsbPre_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedLoad_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) (regsz x) true x.Rn x.Rt (offset x) false (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.LdrshImmPost in
theorem gb10_ldrshPost_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before va (dbytes (dsz x)) (loadAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedLoad_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) (regsz x) true x.Rn x.Rt (offset x) true (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.LdrswImmPost in
theorem gb10_ldrswPost_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before va (dbytes (dsz x)) (loadAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedLoad_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) (regsz x) true x.Rn x.Rt (offset x) true (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.LdrswImmPre in
theorem gb10_ldrswPre_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x)) (loadAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedLoad_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) (regsz x) true x.Rn x.Rt (offset x) false (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.StrhImmPost in
theorem gb10_strhPost_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ rtUnknown : Bool, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        let atWrite := if rtUnknown then bumpState 6 before else before
        GprStoreReleaseScope atWrite va (dbytes (dsz x)) (storeAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedStore_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) x.Rn x.Rt (offset x) true (fun _ => rfl)
    width ready phase latch matched backing extra

open Forms.LoadStore.StrhImmPre in
theorem gb10_strhPre_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ rtUnknown : Bool, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        let atWrite := if rtUnknown then bumpState 6 before else before
        GprStoreReleaseScope atWrite (va + offset x) (dbytes (dsz x)) (storeAccess 4463 4464 true cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  exact gprIndexedStore_selected decode_eq x s (overlap x) 4463 4464 true
    (dsz x) x.Rn x.Rt (offset x) false (fun _ => rfl)
    width ready phase latch matched backing extra


end IsaWitness.Chip.GB10
end
