/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprPairTransferOutcome
public import IsaWitness.Chip.GB10.GprIndexOutcome
public import IsaWitness.Chip.GB10.PairIndexLiveness
public import IsaWitness.Chip.GB10.LdpswLiveness
public import IsaWitness.Chip.GB10.PairBodyOutcome
import all IsaWitness.Chip.GB10.LdpswLiveness
import all IsaWitness.Chip.GB10.GprIndexOutcome
import all IsaWitness.Chip.GB10.GprMemoryOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairIndexNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdpswNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PlainMemoryOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
import IsaWitness.Std.Arch.LoadStore.PairDecode
import IsaWitness.Std.Kit.LoadStore.WbDecode

import all IsaWitness.Std.Forms.LoadStore.Pair.LdpOffset
import all IsaWitness.Std.Forms.LoadStore.Pair.LdpPost
import all IsaWitness.Std.Forms.LoadStore.Pair.LdpPre
import all IsaWitness.Std.Forms.LoadStore.Pair.StpOffset
import all IsaWitness.Std.Forms.LoadStore.Pair.StpPost
import all IsaWitness.Std.Forms.LoadStore.Pair.StpPre
import all IsaWitness.Std.Forms.LoadStore.Pair.LdpswOffset

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Exception
open IsaWitness.Std.Regime IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private theorem pairStack_ready {s : State} (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs) :
    ∃ t, AArch64_SPAlignmentFault () (spCheckState (pairBaseState s)) = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t := by
  have regs := pairBaseState_regs s
  exact gb10_stackFault_ready (cycleExecReady_sameRegs regs phase) (regs.symm ▸ matched)

private theorem pairLoadBody_outcome (cut : State)
    (dsz : Nat) (rn rt rt2 : BitVec 5) (offset : BitVec 64) (tag rtUnknown post wb wbUnknown : Bool)
    (width : pbytes2 dsz = 8 ∨ pbytes2 dsz = 16) (phase : CycleExecReady cut)
    (latch : ThisInstrA64 cut.regs) (matched : MatchesChipFull gb10 cut.regs)
    (backing : ∀ va before, SimdMemoryAddress rn (pairBaseState cut) va before →
      GprPairReadReleaseBacking before (if post then va else va + offset) (pbytes2 dsz) (pairLoadAccess tag cut)) :
    MemoryBodyOutcome CycleExecReady ((pairLoadProg dsz false rn rt rt2 offset post wb wbUnknown rtUnknown tag).run cut) := by
  have lse : featureAt cut.regs .FEAT_LSE2 = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  refine pairLoadProg_memoryOutcome dsz rn rt rt2 offset tag rtUnknown post wb wbUnknown cut lse width phase
    (fun _ _ => pairStack_ready phase matched) ?_
  intro va before selected
  have same := selected.regs.trans (pairBaseState_regs cut)
  exact pairRead_transferOutcome (backing va before selected) ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl width (cycleExecReady_sameRegs same phase) (same.symm ▸ latch) (same.symm ▸ matched)

private theorem pairStoreBody_outcome (cut : State)
    (dsz : Nat) (rn rt rt2 : BitVec 5) (offset : BitVec 64) (tag rtUnknown post wb : Bool)
    (width : pbytes2 dsz = 8 ∨ pbytes2 dsz = 16) (phase : CycleExecReady cut)
    (latch : ThisInstrA64 cut.regs) (matched : MatchesChipFull gb10 cut.regs)
    (backing : ∀ va before, SimdMemoryAddress rn (pairBaseState cut) va before →
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState rn rt rt2 rtUnknown before))
      GprPairStoreReleaseScope atWrite (if post then va else va + offset) (pbytes2 dsz) (pairStoreAccess tag cut)) :
    MemoryBodyOutcome CycleExecReady ((pairStoreProg dsz rn rt rt2 offset post wb false rtUnknown tag).run cut) := by
  have lse : featureAt cut.regs .FEAT_LSE2 = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  refine pairStoreProg_memoryOutcome dsz rn rt rt2 offset tag rtUnknown post wb cut lse phase
    (fun _ _ => pairStack_ready phase matched) ?_
  intro va before selected
  have same := (frame_bigEndState _).1.trans ((bump_regs 4459 _).trans
    ((pairStoreDataState_regs rn rt rt2 rtUnknown before).trans (selected.regs.trans (pairBaseState_regs cut))))
  have outcome := fun value => pairStore_transferOutcome (backing va before selected)
    ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl value width
    (cycleExecReady_sameRegs same phase) (same.symm ▸ latch) (same.symm ▸ matched)
  exact ⟨(outcome 0).1, fun value => (outcome value).2⟩

private theorem pairIndexedLoad_selected {F real : Type} [SailReal real] {form : Form}
    {word : F → BitVec 32} {modelProg : Bool → F → Prog} {Extra : State → Prop}
    (dispatch : EodCases.DecodeEq form word modelProg []) (x : F) (s : State)
    (wbOverlap rtOverlap : Bool) (dsz : Nat) (rn rt rt2 : BitVec 5) (offset : BitVec 64) (post tag : Bool)
    (program : ∀ b, modelProg b x = pairOverlapLD b wbOverlap rtOverlap true
      (fun rtU wbU wb => pairLoadProg dsz false rn rt rt2 offset post wb wbU rtU tag))
    (width : pbytes2 dsz = 8 ∨ pbytes2 dsz = 16) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := pairIndexLoadEntry wbOverlap rtOverlap (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress rn (pairBaseState cut) va before →
      GprPairReadReleaseBacking before (if post then va else va + offset) (pbytes2 dsz) (pairLoadAccess tag cut))
    (extra : ∀ t, let out := (__DecodeExecute (real := real) .__A64 (word x) : SailM Unit) s
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (word x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (word x) : SailM Unit) s) := by
  let after := loadDecodeState form [] s
  let early := indexedEodState 1208 wbOverlap after
  let cut := pairIndexLoadEntry wbOverlap rtOverlap after
  let flag := featureAt s.regs .FEAT_BTI
  let body rtU wbU wb := pairLoadProg dsz false rn rt rt2 offset post wb wbU rtU tag
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have regs := pairIndexLoadEntry_regs wbOverlap rtOverlap after
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [regs]; exact feature
  have exactRun : (__DecodeA64 (real := real) s.regs._PC.toNat (word x) : SailM Unit) s =
      (pairOverlapLD flag wbOverlap rtOverlap true body).run after := by
    simpa only [after, loadDecodeState, program, body, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps]
      using dispatch flag real x s.regs._PC.toNat s ready rfl
  obtain ⟨afterPhase, _, _⟩ := gprIndexedPrefix [] s after rfl phase latch matched
  obtain ⟨earlyPhase, earlyLatch, earlyChip⟩ :=
    gprIndexedPrefix [] s early (indexedEodState_regs _ _ _) phase latch matched
  obtain ⟨cutPhase, cutLatch, cutChip⟩ := gprIndexedPrefix [] s cut regs phase latch matched
  apply gb10_memoryDecode_selected_with_undefined (word x) s ((cycleExecReady_iff s).1 phase).1.off ?_ extra
  rw [exactRun]
  refine pairIndexOverlap_memoryOutcome flag wbOverlap rtOverlap body after feature afterPhase
    (gb10_branchTargetException_outcome (pcBits early) early earlyPhase earlyLatch earlyChip)
    (gb10_branchTargetException_outcome (pcBits cut) cut cutPhase cutLatch cutChip) ?_
  intro rtU wbU wb
  dsimp only
  intro guard
  exact pairLoadBody_outcome cut dsz rn rt rt2 offset tag rtU post wb wbU width cutPhase cutLatch cutChip
    (backing (guard.imp (fun no => atCut.trans no) id))

private theorem pairIndexedStore_selected {F real : Type} [SailReal real] {form : Form}
    {word : F → BitVec 32} {modelProg : Bool → F → Prog} {Extra : State → Prop}
    (dispatch : EodCases.DecodeEq form word modelProg []) (x : F) (s : State)
    (overlap : Bool) (dsz : Nat) (rn rt rt2 : BitVec 5) (offset : BitVec 64) (post tag : Bool)
    (program : ∀ b, modelProg b x = wbOverlapST b overlap
      (fun rtU => pairStoreProg dsz rn rt rt2 offset post true false rtU tag))
    (width : pbytes2 dsz = 8 ∨ pbytes2 dsz = 16) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ rtU : Bool, let cut := indexedEodState 1209 overlap (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress rn (pairBaseState cut) va before →
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState rn rt rt2 rtU before))
      GprPairStoreReleaseScope atWrite (if post then va else va + offset) (pbytes2 dsz) (pairStoreAccess tag cut))
    (extra : ∀ t, let out := (__DecodeExecute (real := real) .__A64 (word x) : SailM Unit) s
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (word x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (word x) : SailM Unit) s) := by
  let after := loadDecodeState form [] s
  let cut := indexedEodState 1209 overlap after
  let flag := featureAt s.regs .FEAT_BTI
  let body rtU := pairStoreProg dsz rn rt rt2 offset post true false rtU tag
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have regs := indexedEodState_regs 1209 overlap after
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [regs]; exact feature
  have exactRun : (__DecodeA64 (real := real) s.regs._PC.toNat (word x) : SailM Unit) s =
      (wbOverlapST flag overlap body).run after := by
    simpa only [after, loadDecodeState, program, body, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps]
      using dispatch flag real x s.regs._PC.toNat s ready rfl
  obtain ⟨afterPhase, _, _⟩ := gprIndexedPrefix [] s after rfl phase latch matched
  obtain ⟨cutPhase, cutLatch, cutChip⟩ := gprIndexedPrefix [] s cut regs phase latch matched
  apply gb10_memoryDecode_selected_with_undefined (word x) s ((cycleExecReady_iff s).1 phase).1.off ?_ extra
  rw [exactRun]
  refine storeIndexOverlap_memoryOutcome flag overlap body after feature afterPhase
    (fun _ _ => gb10_branchTargetException_outcome (pcBits cut) cut cutPhase cutLatch cutChip) ?_
  intro rtU
  dsimp only
  intro guard
  exact pairStoreBody_outcome cut dsz rn rt rt2 offset tag rtU post true width cutPhase cutLatch cutChip
    (backing rtU (guard.imp (fun no => atCut.trans no) id))

open Forms.LoadStore.LdpPre in
theorem gb10_ldpPre_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress x.Rn (pairBaseState cut) va before →
      GprPairReadReleaseBacking before (va + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut))
    (extra : ∀ t, let out := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : pbytes2 (dsz x) = 8 ∨ pbytes2 (dsz x) = 16 := by unfold dsz; split <;> decide
  exact pairIndexedLoad_selected decode_eq x s (ovWB x) (ovLDP x) (dsz x) x.Rn x.Rt x.Rt2 (offset x) false (tc x)
    (fun _ => rfl) width ready phase latch matched backing extra

open Forms.LoadStore.LdpPost in
theorem gb10_ldpPost_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress x.Rn (pairBaseState cut) va before →
      GprPairReadReleaseBacking before va (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut))
    (extra : ∀ t, let out := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : pbytes2 (dsz x) = 8 ∨ pbytes2 (dsz x) = 16 := by unfold dsz; split <;> decide
  exact pairIndexedLoad_selected decode_eq x s (ovWB x) (ovLDP x) (dsz x) x.Rn x.Rt x.Rt2 (offset x) true (tc x)
    (fun _ => rfl) width ready phase latch matched backing extra

open Forms.LoadStore.StpPre in
theorem gb10_stpPre_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ rtU : Bool, let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress x.Rn (pairBaseState cut) va before →
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU before))
      GprPairStoreReleaseScope atWrite (va + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut))
    (extra : ∀ t, let out := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : pbytes2 (dsz x) = 8 ∨ pbytes2 (dsz x) = 16 := by unfold dsz; split <;> decide
  exact pairIndexedStore_selected decode_eq x s (ovST x) (dsz x) x.Rn x.Rt x.Rt2 (offset x) false (tc x)
    (fun _ => rfl) width ready phase latch matched backing extra

open Forms.LoadStore.StpPost in
theorem gb10_stpPost_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ rtU : Bool, let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress x.Rn (pairBaseState cut) va before →
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU before))
      GprPairStoreReleaseScope atWrite va (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut))
    (extra : ∀ t, let out := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : pbytes2 (dsz x) = 8 ∨ pbytes2 (dsz x) = 16 := by unfold dsz; split <;> decide
  exact pairIndexedStore_selected decode_eq x s (ovST x) (dsz x) x.Rn x.Rt x.Rt2 (offset x) true (tc x)
    (fun _ => rfl) width ready phase latch matched backing extra


open Forms.LoadStore.StpOffset in
theorem gb10_stpOffset_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress x.Rn (pairBaseState cut) va before →
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 false before))
      GprPairStoreReleaseScope atWrite (va + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut))
    (extra : ∀ t, let out := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let cut := loadDecodeState form [] s
  let flag := featureAt s.regs .FEAT_BTI
  let body := pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) false false false false (tc x)
  have feature : featureAt cut.regs .FEAT_BTI = flag := rfl
  have exactRun : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      (EodCases.eodW flag body).run cut := by
    rw [decode_eq flag real x _ s ready rfl]
    rfl
  have width : pbytes2 (dsz x) = 8 ∨ pbytes2 (dsz x) = 16 := by unfold dsz; split <;> decide
  obtain ⟨cutPhase, cutLatch, cutChip⟩ := gprIndexedPrefix [] s cut rfl phase latch matched
  apply gb10_memoryDecode_selected_with_undefined (encode x) s ((cycleExecReady_iff s).1 phase).1.off ?_ extra
  rw [exactRun]
  refine eodProgram_memoryOutcome flag body cut
    (fun _ _ => gb10_branchTargetException_outcome (pcBits cut) cut cutPhase cutLatch cutChip) feature ?_
  intro guard
  exact .inl (pairStoreBody_outcome cut (dsz x) x.Rn x.Rt x.Rt2 (offset x) (tc x) false false false width
    cutPhase cutLatch cutChip (backing (guard.imp (fun no => feature.trans no) id)))

open Forms.LoadStore.LdpOffset in
theorem gb10_ldpOffset_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := ldpEntryState x s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress x.Rn (pairBaseState cut) va before →
      GprPairReadReleaseBacking before (va + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut))
    (extra : ∀ t, let out := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let after := loadDecodeState form [] s
  let cut := ldpEntryState x s
  let flag := featureAt s.regs .FEAT_BTI
  let body rtU := pairLoadProg (dsz x) false x.Rn x.Rt x.Rt2 (offset x) false false false rtU (tc x)
  have regs : cut.regs = after.regs := by unfold cut ldpEntryState; split <;> rfl
  have feature : featureAt after.regs .FEAT_BTI = flag := rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [regs]; exact feature
  have exactRun : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      (ldpOverlap flag (ovLDP x) body).run after := decode_eq flag real x _ s ready rfl
  have width : pbytes2 (dsz x) = 8 ∨ pbytes2 (dsz x) = 16 := by unfold dsz; split <;> decide
  obtain ⟨afterPhase, _, _⟩ := gprIndexedPrefix [] s after rfl phase latch matched
  obtain ⟨cutPhase, cutLatch, cutChip⟩ := gprIndexedPrefix [] s cut regs phase latch matched
  apply gb10_memoryDecode_selected_with_undefined (encode x) s ((cycleExecReady_iff s).1 phase).1.off ?_ extra
  rw [exactRun]
  refine ldpOverlap_memoryOutcome flag _ body after feature afterPhase
    (gb10_branchTargetException_outcome (pcBits cut) cut cutPhase cutLatch cutChip) ?_
  intro rtU
  dsimp only
  intro guard
  exact pairLoadBody_outcome cut (dsz x) x.Rn x.Rt x.Rt2 (offset x) (tc x) rtU false false false width
    cutPhase cutLatch cutChip (backing (guard.imp (fun no => atCut.trans no) id))

open Forms.LoadStore.LdpswOffset in
theorem gb10_ldpswOffset_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := ldpswEntryState x s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) → ∀ va before,
      SimdMemoryAddress x.Rn (pairBaseState cut) va before →
      SignedPairReleaseBacking (va + offset x) (pairLoadAccess (tc x) cut) before)
    (extra : ∀ t, let out := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      out = .ok () t ∨ out = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let after := loadDecodeState form [] s
  let cut := ldpswEntryState x s
  let flag := featureAt s.regs .FEAT_BTI
  let body rtU := pairLoadProg 32 true x.Rn x.Rt x.Rt2 (offset x) false false false rtU (tc x)
  have regs : cut.regs = after.regs := by unfold cut ldpswEntryState; split <;> rfl
  have feature : featureAt after.regs .FEAT_BTI = flag := rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [regs]; exact feature
  have exactRun : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      (ldpOverlap flag (ovLDP x) body).run after := decode_eq flag real x _ s ready rfl
  obtain ⟨afterPhase, _, _⟩ := gprIndexedPrefix [] s after rfl phase latch matched
  obtain ⟨cutPhase, cutLatch, cutChip⟩ := gprIndexedPrefix [] s cut regs phase latch matched
  apply gb10_memoryDecode_selected_with_undefined (encode x) s ((cycleExecReady_iff s).1 phase).1.off ?_ extra
  rw [exactRun]
  refine ldpOverlap_memoryOutcome flag _ body after feature afterPhase
    (gb10_branchTargetException_outcome (pcBits cut) cut cutPhase cutLatch cutChip) ?_
  intro rtU
  dsimp only
  intro guard
  refine signedPairLoadProg_memoryOutcome x.Rn x.Rt x.Rt2 (offset x) rtU (tc x) cut cutPhase
    (fun _ _ => pairStack_ready cutPhase cutChip) ?_
  intro va before selected
  have same := selected.regs.trans (pairBaseState_regs cut)
  have beforePhase := cycleExecReady_sameRegs same cutPhase
  have beforeLatch := same.symm ▸ cutLatch
  have beforeChip := same.symm ▸ cutChip
  obtain ⟨first, second⟩ := backing (guard.imp (fun no => atCut.trans no) id) va before selected
  have left := releaseRead_transferOutcome first rfl ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
    (by decide) beforePhase beforeLatch beforeChip
  refine ⟨left.1, left.2, ?_⟩
  intro v t returned
  have regs : t.regs = before.regs := by
    rcases left.2 with ⟨w, u, read, regs⟩ | ⟨u, fault, _⟩
    · rw [read] at returned
      cases returned
      exact regs
    · rw [fault] at returned
      cases returned
  exact (releaseRead_transferOutcome (second v t returned) rfl ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
    (by decide) (cycleExecReady_sameRegs regs beforePhase) (regs.symm ▸ beforeLatch) (regs.symm ▸ beforeChip)).2


end IsaWitness.Chip.GB10
end
