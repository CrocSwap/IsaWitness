/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprStoreLiveness
public import IsaWitness.Chip.GB10.GprPairLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTransferNoME
import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprStoreLiveness
import all IsaWitness.Chip.GB10.GprPairLiveness
import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTransferNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
public import IsaWitness.Std.Forms.LoadStore.Ordered.LDAR
public import IsaWitness.Std.Forms.LoadStore.Ordered.LDARB
public import IsaWitness.Std.Forms.LoadStore.Ordered.STLR
public import IsaWitness.Std.Forms.LoadStore.Ordered.STLRB
import all IsaWitness.Std.Forms.LoadStore.Ordered.LDAR
import all IsaWitness.Std.Forms.LoadStore.Ordered.LDARB
import all IsaWitness.Std.Forms.LoadStore.Ordered.STLR
import all IsaWitness.Std.Forms.LoadStore.Ordered.STLRB

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem IsaWitness.Std.LdstKit
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Exception
open IsaWitness.Std.Forms.LoadStore.Ordered

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private theorem orderedStackEntry {form : Form} (rn : BitVec 5) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    LoadStackEntry rn (orderedBaseState (loadDecodeState form [] s)) := by
  intro _ _
  let checked := spCheckState (orderedBaseState (loadDecodeState form [] s))
  have regs := (spChecked_regs _).trans (orderedBaseState_regs (loadDecodeState form [] s))
  obtain ⟨user, halted, quiet, _, profile⟩ := decodedLoadEntryInputs [] s checked regs ready off encoding matched
  exact spAlignmentFault_taken_of_matches checked user halted quiet profile

private theorem orderedReadPayload {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (backing : GprReadReleaseBacking s va n acc) (gpr : acc.acctype = .AccessType_GPR)
    (data : DataLoadAcc acc) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    (∃ v t, Mem_read va n acc s = .ok v t) ∨
      ∃ t, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨c, scope, lanes, memory, little, whole, bytes⟩ := backing
  have prepared := plainGprReadReady_of_releaseBacking (by omega) scope lanes memory little gpr
    user halted quiet encoding matched whole bytes
  rcases orderedMemRead_normal_or_fault prepared gpr data ordered width with ⟨v, t, completed, _⟩ | taken
  · exact .inl ⟨v, t, completed⟩
  · exact .inr taken

private theorem orderedStorePayload {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (backing : GprStoreReleaseScope s va n acc) (gpr : acc.acctype = .AccessType_GPR)
    (exclusive : acc.exclusive = false) (atomic : acc.atomicop = false) (noRcw : acc.rcw = false)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (value : BitVec (n * 8)) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    (∃ t, Mem_set va n acc value s = .ok () t) ∨
      ∃ t, Mem_set va n acc value s = .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨c, scope, lanes, memory, little, whole, bytes⟩ := backing
  have ram := fun qty alt member pa attrs ng gp outcome =>
    ordinaryRamSpan (by omega) (whole qty alt member pa attrs ng gp outcome)
  have entry := dataAbortEntry_at_matches gpr user halted quiet encoding matched
  have actual := orderedMemStore_normal_or_fault scope gpr exclusive atomic noRcw memory value width ordered
    little lanes ram ?_ entry
  case refine_1 =>
    intro crosses i hi flag t regs stable alt member pa attrs ng gp outcome
    obtain ⟨located, away⟩ := bytes crosses i hi flag t regs stable alt member pa attrs ng gp outcome
    obtain ⟨ordinary, bound⟩ := ordinaryRamSpan (pa := pa) (n := 1) (by decide) (fun k hk => by
      simpa only [show k = 0 by omega, Nat.add_zero] using located)
    exact ⟨by simpa only [Nat.add_zero] using ordinary 0 (by decide), bound, away⟩
  rcases actual with ⟨t, written, _⟩ | taken
  · exact .inl ⟨t, written⟩
  · exact .inr taken

private theorem orderedLoadDecode {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex [])
    (execute : MemStep.ExecEqM body spec) (x : F) (s : State)
    (rn rt : BitVec 5) (dsz regsize : Nat)
    (program : spec.prog x = orderedLoadProg dsz regsize false rn rt)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress rn (orderedBaseState cut) va before →
        GprReadReleaseBacking before va (dbytes dsz) (orderedAccess .MemOp_LOAD (rn.toNat != 31) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine noME_a64_bti_at_of_guard x s ready off
    (dispatch real x _ s (BtiStep.ready_see form s ready)) ?_
    ((takenBtiEdge_iff _).1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched))
  dsimp only
  intro ordinary
  let cut := loadDecodeState form [] s
  have result := execute x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))
  rw [program] at result
  refine outcomes_of_eq result (orderedLoadProg_noME dsz regsize rn rt cut
    (orderedStackEntry rn s ready off encoding matched) ?_)
  intro va before selected
  have regs := selected.regs.trans (orderedBaseState_regs cut)
  obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regs ready off encoding matched
  exact orderedReadPayload (backing ordinary va before selected) rfl
    ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl width user halted quiet enc profile

private theorem orderedStoreDecode {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex [])
    (execute : MemStep.ExecEqM body spec) (x : F) (s : State)
    (rn rt : BitVec 5) (dsz : Nat)
    (program : spec.prog x = orderedStoreProg dsz false rn rt 0)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress rn (orderedBaseState cut) va before →
        GprStoreReleaseScope before (BitVec.addInt va 0) (dbytes dsz)
          (orderedAccess .MemOp_STORE (rn.toNat != 31) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine noME_a64_bti_at_of_guard x s ready off
    (dispatch real x _ s (BtiStep.ready_see form s ready)) ?_
    ((takenBtiEdge_iff _).1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched))
  dsimp only
  intro ordinary
  let cut := loadDecodeState form [] s
  have result := execute x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))
  rw [program] at result
  refine outcomes_of_eq result (orderedStoreProg_noME dsz rn rt cut
    (orderedStackEntry rn s ready off encoding matched) ?_)
  intro va before selected
  have regs := selected.regs.trans (orderedBaseState_regs cut)
  obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regs ready off encoding matched
  exact orderedStorePayload (backing ordinary va before selected) rfl rfl rfl rfl rfl _
    width user halted quiet enc profile

theorem gb10_ldar_noME {real : Type} [SailReal real] (x : LDAR.Fields) (s : State)
    (ready : UserReady LDAR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState LDAR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprReadReleaseBacking before va (dbytes (LDAR.dsz x))
          (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDAR.encode x)) s := by
  have width : dbytes (LDAR.dsz x) = 1 ∨ dbytes (LDAR.dsz x) = 2 ∨ dbytes (LDAR.dsz x) = 4 ∨ dbytes (LDAR.dsz x) = 8 ∨ dbytes (LDAR.dsz x) = 16 := by
    unfold LDAR.dsz
    split <;> decide
  exact orderedLoadDecode LDAR.decode_eq LDAR.exec_eq x s x.Rn x.Rt (LDAR.dsz x) (LDAR.dsz x) rfl
    width ready off encoding matched backing

theorem gb10_ldarb_noME {real : Type} [SailReal real] (x : LDARB.Fields) (s : State)
    (ready : UserReady LDARB.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState LDARB.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprReadReleaseBacking before va (dbytes 8)
          (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDARB.encode x)) s := by
  have width : dbytes 8 = 1 ∨ dbytes 8 = 2 ∨ dbytes 8 = 4 ∨ dbytes 8 = 8 ∨ dbytes 8 = 16 := by
    decide
  exact orderedLoadDecode LDARB.decode_eq LDARB.exec_eq x s x.Rn x.Rt 8 32 rfl
    width ready off encoding matched backing

theorem gb10_stlr_noME {real : Type} [SailReal real] (x : STLR.Fields) (s : State)
    (ready : UserReady STLR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState STLR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprStoreReleaseScope before (BitVec.addInt va 0) (dbytes (STLR.dsz x))
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (STLR.encode x)) s := by
  have width : dbytes (STLR.dsz x) = 1 ∨ dbytes (STLR.dsz x) = 2 ∨ dbytes (STLR.dsz x) = 4 ∨ dbytes (STLR.dsz x) = 8 ∨ dbytes (STLR.dsz x) = 16 := by
    unfold STLR.dsz
    split <;> decide
  exact orderedStoreDecode STLR.decode_eq STLR.exec_eq x s x.Rn x.Rt (STLR.dsz x) rfl
    width ready off encoding matched backing

theorem gb10_stlrb_noME {real : Type} [SailReal real] (x : STLRB.Fields) (s : State)
    (ready : UserReady STLRB.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState STLRB.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprStoreReleaseScope before (BitVec.addInt va 0) (dbytes 8)
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (STLRB.encode x)) s := by
  have width : dbytes 8 = 1 ∨ dbytes 8 = 2 ∨ dbytes 8 = 4 ∨ dbytes 8 = 8 ∨ dbytes 8 = 16 := by
    decide
  exact orderedStoreDecode STLRB.decode_eq STLRB.exec_eq x s x.Rn x.Rt 8 rfl
    width ready off encoding matched backing


end IsaWitness.Chip.GB10

end
