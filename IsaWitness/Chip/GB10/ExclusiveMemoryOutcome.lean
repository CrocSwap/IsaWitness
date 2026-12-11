/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprPairLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferNoME
import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusivePayloadNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprPairLiveness
import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Chip.GB10.ScalarIndexLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
public import IsaWitness.Std.Forms.LoadStore.Exclusive.LDXR
public import IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXR
public import IsaWitness.Std.Forms.LoadStore.Exclusive.STXR
public import IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDXR
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXR
import all IsaWitness.Std.Forms.LoadStore.Exclusive.STXR
import all IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR

public import IsaWitness.Chip.GB10.ExclusiveMemoryLiveness
public import IsaWitness.Chip.GB10.GprIndexOutcome
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveBodyOutcome
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferTerminal
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorTerminal
import all IsaWitness.Chip.GB10.GprIndexOutcome
import all IsaWitness.Chip.GB10.ExclusiveMemoryLiveness
import all IsaWitness.Chip.GB10.IndexedMemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PlainMemoryOutcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.ExclStoreCU IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Forms.LoadStore.Exclusive

namespace IsaWitness.Chip.GB10
set_option autoImplicit false


private theorem exclusiveStack_ready (cut : State) (rn : BitVec 5) (phase : CycleExecReady cut)
    (matched : MatchesChipFull gb10 cut.regs) : AtomicStackOutcome rn (exclusiveBaseState cut) := by
  intro _ _
  have regs := exclusiveBaseState_regs cut
  exact gb10_stackFault_ready (cycleExecReady_sameRegs regs phase) (regs.symm ▸ matched)

private theorem exclusiveLoad_ready (cut : State) (rn rt : BitVec 5) (acquire : Bool) (dsz : Nat)
    (width : dbytes dsz = 4 ∨ dbytes dsz = 8)
    (phase : CycleExecReady cut) (encoding : ThisInstrA64 cut.regs) (matched : MatchesChipFull gb10 cut.regs)
    (backing : ExclusiveLoadRelease rn (dbytes dsz) acquire cut) :
    MemoryBodyOutcome CycleExecReady ((exclLoadSingleProg acquire dsz dsz rn rt).run cut) := by
  refine exclLoadSingleProg_ready acquire dsz dsz rn rt cut phase (exclusiveStack_ready _ _ phase matched) ?_ ?_
  · intro va before selected
    have regs := selected.regs.trans (exclusiveBaseState_regs cut)
    have start := cycleExecReady_monitorSet before (cycleExecReady_sameRegs regs phase)
    have profile : MatchesChipFull gb10 before.regs := regs.symm ▸ matched
    obtain ⟨c, scope, memory⟩ := (backing va before selected).1
    exact setExclusive_normal_or_fault_with_terminal (n := dbytes dsz) scope memory
      ((cycleExecReady_iff _).1 start).1.user.securityEncoding (by omega)
      (gb10_dataAbortEntry_ready rfl start (monitorSet_encoding (regs.symm ▸ encoding)) profile)
  · intro va before t selected returned effect
    have regs := selected.regs.trans (exclusiveBaseState_regs cut)
    have start := cycleExecReady_monitorSet before (cycleExecReady_sameRegs regs phase)
    have enc := monitorSet_encoding (regs.symm ▸ encoding)
    have profile : MatchesChipFull gb10 (monitorSetState before).regs := (show MatchesChipFull gb10 before.regs from regs.symm ▸ matched)
    obtain ⟨c, scope, memory, little, ram⟩ := (backing va before selected).2 t returned
    exact exclusiveMemRead_normal_or_fault_with_terminal scope rfl rfl rfl memory little (by omega)
      (fun qty alt member pa attrs ng gp result =>
        releaseRead_backedConditions (by omega) (ram qty alt member pa attrs ng gp result))
      (fun u same => gb10_dataAbortEntry_ready rfl (cycleExecReady_sameRegs (same.trans effect) start)
        ((same.trans effect).symm ▸ enc) ((same.trans effect).symm ▸ profile))

private theorem exclusiveStore_ready (cut : State) (rn rs rt : BitVec 5)
    (release rnUnknown rtUnknown : Bool) (dsz : Nat) (width : dbytes dsz = 4 ∨ dbytes dsz = 8)
    (phase : CycleExecReady cut) (encoding : ThisInstrA64 cut.regs) (matched : MatchesChipFull gb10 cut.regs)
    (backing : ExclusiveStoreRelease rn (dbytes dsz) release rnUnknown cut) :
    MemoryBodyOutcome CycleExecReady ((exclStoreSingleProg release dsz rnUnknown rtUnknown rn rs rt).run cut) := by
  refine exclStoreSingleProg_ready release dsz rnUnknown rtUnknown rn rs rt cut phase
    (exclusiveStack_ready _ _ phase matched) ?_
  intro va before selected prepared preparation regsMem
  have regs := preparation.trans (selected.regs.trans (exclusiveBaseState_regs cut))
  have preparedPhase := cycleExecReady_sameRegs regs phase
  obtain ⟨⟨c, scope, memory⟩, payload⟩ := backing va before selected prepared preparation regsMem
  refine ⟨exclusivePass_normal_or_fault_with_terminal (n := dbytes dsz) scope memory
    ((cycleExecReady_iff _).1 preparedPhase).1.user.securityEncoding (by omega)
    (gb10_dataAbortEntry_ready rfl preparedPhase (regs.symm ▸ encoding) (regs.symm ▸ matched)), ?_⟩
  intro t value pass tRegs
  obtain ⟨c, path, mem, little, ram⟩ := payload t pass
  rcases exclusiveMemStore_normal_or_fault_with_terminal path rfl rfl rfl mem value little (by omega)
    (fun qty alt member pa attrs ng gp result => ordinaryRamSpan (by omega) (ram qty alt member pa attrs ng gp result))
    (fun u same => gb10_dataAbortEntry_ready rfl (cycleExecReady_sameRegs (same.trans (tRegs.trans regs)) phase)
      ((same.trans (tRegs.trans regs)).symm ▸ encoding) ((same.trans (tRegs.trans regs)).symm ▸ matched)) with ⟨u, written, kept⟩ | abort
  · exact .inl ⟨(), u, written, kept⟩
  · exact .inr abort

private theorem exclusiveCu_selected_ready (site : Nat) (overlap bti : Bool) (k : Bool → Prog) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = bti) (phase : CycleExecReady s)
    (entry : ∀ t : State, t.regs = s.regs → ∃ u, AArch64_BranchTargetException (pcBits t) t =
      .error (.User (.Error_ExceptionTaken ())) u ∧ CycleEpilogueReady u)
    (ordinary : let t := if overlap then bumpState site s else s
      MemoryDecodeOutcome CycleExecReady ((k overlap).run t)) :
    MemoryDecodeOutcome CycleExecReady ((cuStep site overlap bti k).run s) := by
  cases overlap
  · exact ordinary
  · let after := bumpState site s
    have isBti : featureAt after.regs .FEAT_BTI = bti := (bump_regs site s) ▸ feature
    let choice : Undef Int := .range 0 2
    have valid : choice.Safe := by change (0 : Int) ≤ 2; decide
    obtain ⟨rank, draw⟩ := undef_pure choice valid (nextLabel site s) after
    let selected := match pairAction rank with
      | .stop => EodCases.eodW bti (.raise fun _ => .Error_ExceptionTaken ())
      | .undefined => EodCases.eodW bti (.raise fun _ => .Error_Undefined ())
      | .transfer unknown => k unknown
    have result : (cuStep site true bti k).run s = selected.run after := by
      simp only [cuStep, ite_true, Prog.run_choose]
      rw [show (Undef.range 0 2) = choice from rfl, draw]
      rfl
    rw [result]
    have afterPhase := cycleExecReady_sameRegs (bump_regs site s) phase
    dsimp only [selected]
    split
    · exact eodProgram_memoryOutcome bti _ after (fun _ _ => entry after (bump_regs _ _)) isBti
        (fun _ => .inl (.inr ⟨after, rfl, exec_to_end afterPhase⟩))
    · exact eodProgram_memoryOutcome bti _ after (fun _ _ => entry after (bump_regs _ _)) isBti
        (fun _ => .inr ⟨after, rfl, afterPhase⟩)
    · rename_i unknown picked
      have actual : unknown = true := by
        unfold pairAction at picked
        split at picked
        · cases picked
        · split at picked <;> cases picked
          rfl
      subst unknown
      exact ordinary

private theorem exclusiveLoad_selected {F real : Type} [SailReal real] {form : Form} {Extra : State → Prop}
    {encode : F → BitVec 32} {body : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex []) (execute : MemStep.ExecEqM body spec)
    (x : F) (s : State) (rn rt : BitVec 5) (acquire : Bool) (dsz : Nat)
    (program : spec.prog x = exclLoadSingleProg acquire dsz dsz rn rt)
    (width : dbytes dsz = 4 ∨ dbytes dsz = 8)
    (ready : UserReady form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveLoadRelease rn (dbytes dsz) acquire cut)
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  apply gb10_memoryDecode_selected (encode x) s ((cycleExecReady_iff s).1 phase).1.off ?_ extra
  refine gb10_memoryBti_outcome (sites := []) (body := body) x s ready phase encoding matched
    (dispatch real x _ s (BtiStep.ready_see form s ready)) ?_
  dsimp only
  intro guard
  let cut := loadDecodeState form [] s
  have result := execute x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))
  rw [program] at result
  obtain ⟨cutPhase, latch, profile⟩ := gprIndexedPrefix (form := form) [] s cut rfl phase encoding matched
  rw [result]
  exact exclusiveLoad_ready cut rn rt acquire dsz width cutPhase latch profile (backing guard)

private theorem exclusiveStore_selected {F real : Type} [SailReal real] {form : Form} {Extra : State → Prop}
    {encode : F → BitVec 32} {decode : Bool → F → Prog}
    (dispatch : EodCases.DecodeEq form encode decode [])
    (x : F) (s : State) (rn rs rt : BitVec 5) (release : Bool) (dsz : Nat)
    (program : ∀ b, decode b x = exclStoreCUProg b release dsz rn rs rt)
    (width : dbytes dsz = 4 ∨ dbytes dsz = 8)
    (ready : UserReady form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := exclusiveStoreEodState rn rs rt (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveStoreRelease rn (dbytes dsz) release ((rs.toNat == rn.toNat) && (rn.toNat != 31)) cut)
    (extra : ∀ t, let result := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      result = .ok () t ∨ result = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let flag := featureAt s.regs .FEAT_BTI
  let decoded := loadDecodeState form [] s
  let afterRt := if rs.toNat == rt.toNat then bumpState 1193 decoded else decoded
  let cut := exclusiveStoreEodState rn rs rt decoded
  have result : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s = (decode flag x).run decoded := by
    simpa only [decoded, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps]
      using dispatch flag real x s.regs._PC.toNat s ready rfl
  apply gb10_memoryDecode_selected_with_undefined (encode x) s ((cycleExecReady_iff s).1 phase).1.off ?_ extra
  rw [result]
  have decodedFeature : featureAt decoded.regs .FEAT_BTI = flag := by
    dsimp only [decoded, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have rtRegs : afterRt.regs = decoded.regs := by dsimp only [afterRt]; split <;> rfl
  have endRegs : cut.regs = afterRt.regs := by dsimp only [cut, exclusiveStoreEodState, afterRt]; split <;> rfl
  have atPrefix (t : State) (regs : t.regs = decoded.regs) :=
    gprIndexedPrefix (form := form) [] s t regs phase encoding matched
  have bti (t : State) (regs : t.regs = decoded.regs) :=
    gb10_branchTargetException_outcome (pcBits t) t (atPrefix t regs).1 (atPrefix t regs).2.1 (atPrefix t regs).2.2
  rw [program]
  unfold exclStoreCUProg
  let rtUnknown := rs.toNat == rt.toNat
  let rnUnknown := (rs.toNat == rn.toNat) && (rn.toNat != 31)
  refine exclusiveCu_selected_ready _ rtUnknown flag _ decoded decodedFeature (atPrefix decoded rfl).1 bti ?_
  dsimp only
  refine exclusiveCu_selected_ready _ rnUnknown flag _ afterRt (rtRegs ▸ decodedFeature) (atPrefix afterRt rtRegs).1
    (fun t same => bti t (same.trans rtRegs)) ?_
  dsimp only
  refine eodProgram_memoryOutcome flag _ cut (fun _ _ => bti cut (endRegs.trans rtRegs)) ((endRegs.trans rtRegs) ▸ decodedFeature) ?_
  intro ordinary
  have feature := (endRegs.trans rtRegs) ▸ decodedFeature
  obtain ⟨cutPhase, latch, profile⟩ := atPrefix cut (endRegs.trans rtRegs)
  exact .inl (exclusiveStore_ready cut rn rs rt release rnUnknown rtUnknown dsz width cutPhase latch profile
    (backing (ordinary.imp (fun no => feature.trans no) id)))

theorem gb10_ldxr_selected {real : Type} [SailReal real] {Extra : State → Prop} (x : LDXR.Fields) (s : State)
    (ready : UserReady LDXR.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState LDXR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveLoadRelease x.Rn (dbytes (LDXR.dsz x)) false cut)
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (LDXR.encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (LDXR.encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (LDXR.encode x) : SailM Unit) s) := by
  have width : dbytes (LDXR.dsz x) = 4 ∨ dbytes (LDXR.dsz x) = 8 := by unfold LDXR.dsz; split <;> decide
  exact exclusiveLoad_selected LDXR.decode_eq LDXR.exec_eq x s x.Rn x.Rt false (LDXR.dsz x) rfl
    width ready phase encoding matched backing extra

theorem gb10_ldaxr_selected {real : Type} [SailReal real] {Extra : State → Prop} (x : LDAXR.Fields) (s : State)
    (ready : UserReady LDAXR.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState LDAXR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveLoadRelease x.Rn (dbytes (LDAXR.dsz x)) true cut)
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (LDAXR.encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (LDAXR.encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (LDAXR.encode x) : SailM Unit) s) := by
  have width : dbytes (LDAXR.dsz x) = 4 ∨ dbytes (LDAXR.dsz x) = 8 := by unfold LDAXR.dsz; split <;> decide
  exact exclusiveLoad_selected LDAXR.decode_eq LDAXR.exec_eq x s x.Rn x.Rt true (LDAXR.dsz x) rfl
    width ready phase encoding matched backing extra

theorem gb10_stxr_selected {real : Type} [SailReal real] {Extra : State → Prop} (x : STXR.Fields) (s : State)
    (ready : UserReady STXR.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := exclusiveStoreEodState x.Rn x.Rs x.Rt (loadDecodeState STXR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveStoreRelease x.Rn (dbytes (STXR.dsz x)) false
        ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)) cut)
    (extra : ∀ t, let result := (__DecodeExecute (real := real) .__A64 (STXR.encode x) : SailM Unit) s
      result = .ok () t ∨ result = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (STXR.encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (STXR.encode x) : SailM Unit) s) := by
  have width : dbytes (STXR.dsz x) = 4 ∨ dbytes (STXR.dsz x) = 8 := by unfold STXR.dsz; split <;> decide
  exact exclusiveStore_selected STXR.decode_eq x s x.Rn x.Rs x.Rt false (STXR.dsz x) (fun _ => rfl)
    width ready phase encoding matched backing extra

theorem gb10_stlxr_selected {real : Type} [SailReal real] {Extra : State → Prop} (x : STLXR.Fields) (s : State)
    (ready : UserReady STLXR.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := exclusiveStoreEodState x.Rn x.Rs x.Rt (loadDecodeState STLXR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveStoreRelease x.Rn (dbytes (STLXR.dsz x)) true
        ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)) cut)
    (extra : ∀ t, let result := (__DecodeExecute (real := real) .__A64 (STLXR.encode x) : SailM Unit) s
      result = .ok () t ∨ result = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (STLXR.encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (STLXR.encode x) : SailM Unit) s) := by
  have width : dbytes (STLXR.dsz x) = 4 ∨ dbytes (STLXR.dsz x) = 8 := by unfold STLXR.dsz; split <;> decide
  exact exclusiveStore_selected STLXR.decode_eq x s x.Rn x.Rs x.Rt true (STLXR.dsz x) (fun _ => rfl)
    width ready phase encoding matched backing extra


end IsaWitness.Chip.GB10
end
