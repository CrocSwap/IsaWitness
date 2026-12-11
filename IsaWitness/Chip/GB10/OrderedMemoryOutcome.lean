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

public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedBodyOutcome
public import IsaWitness.Chip.GB10.GprMemoryOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PlainMemoryOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTransferNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem IsaWitness.Std.LdstKit
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Exception
open IsaWitness.Std.Forms.LoadStore.Ordered

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private theorem orderedReadPayload_ready {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (backing : GprReadReleaseBacking s va n acc) (gpr : acc.acctype = .AccessType_GPR)
    (data : DataLoadAcc acc) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    MemoryTransferOutcome (Mem_read va n acc) s CycleEpilogueReady := by
  have entry (t : State) (regs : t.regs = s.regs) :=
    gb10_dataAbortEntry_ready (acc := acc) (by rw [gpr]; rfl) (Decode.cycleExecReady_sameRegs regs phase)
      (regs.symm ▸ encoding) (regs.symm ▸ matched)
  have step := ((cycleExecReady_iff _).1 phase).1
  obtain ⟨c, scope, lanes, memory, little, whole, bytes⟩ := backing
  have prepared := plainGprReadReady_of_releaseBacking (by omega) scope lanes memory little gpr
    step.user (haltedAt_of_off step.off) (catchQuiet_of_off s s step.off (same_refl' s)) encoding matched whole bytes
  exact orderedMemRead_normal_or_fault_with_terminal prepared gpr data ordered entry width

private theorem orderedStorePayload_ready {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (backing : GprStoreReleaseScope s va n acc) (gpr : acc.acctype = .AccessType_GPR)
    (exclusive : acc.exclusive = false) (atomic : acc.atomicop = false) (noRcw : acc.rcw = false)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (value : BitVec (n * 8)) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    MemoryTransferOutcome (Mem_set va n acc value) s CycleEpilogueReady := by
  obtain ⟨c, scope, lanes, memory, little, whole, bytes⟩ := backing
  have ram := fun qty alt member pa attrs ng gp outcome =>
    ordinaryRamSpan (by omega) (whole qty alt member pa attrs ng gp outcome)
  have entry (t : State) (regs : t.regs = s.regs) :=
    gb10_dataAbortEntry_ready (acc := acc) (by rw [gpr]; rfl) (Decode.cycleExecReady_sameRegs regs phase)
      (regs.symm ▸ encoding) (regs.symm ▸ matched)
  have actual := orderedMemStore_normal_or_fault_with_terminal scope gpr exclusive atomic noRcw memory value width ordered
    little lanes ram ?_ entry
  case refine_1 =>
    intro crosses i hi flag t regs stable alt member pa attrs ng gp outcome
    obtain ⟨located, away⟩ := bytes crosses i hi flag t regs stable alt member pa attrs ng gp outcome
    obtain ⟨ordinary, bound⟩ := ordinaryRamSpan (pa := pa) (n := 1) (by decide) (fun k hk => by
      simpa only [show k = 0 by omega, Nat.add_zero] using located)
    exact ⟨by simpa only [Nat.add_zero] using ordinary 0 (by decide), bound, away⟩
  rcases actual with ⟨t, written, regs⟩ | taken
  · exact .inl ⟨(), t, written, regs⟩
  · exact .inr taken

private theorem orderedLoadDecode_selected {F real : Type} [SailReal real] {form : Form} {Extra : State → Prop}
    {encode : F → BitVec 32} {body : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex [])
    (execute : MemStep.ExecEqM body spec) (x : F) (s : State)
    (rn rt : BitVec 5) (dsz regsize : Nat)
    (program : spec.prog x = orderedLoadProg dsz regsize false rn rt)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (ready : UserReady form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress rn (orderedBaseState cut) va before →
        GprReadReleaseBacking before va (dbytes dsz) (orderedAccess .MemOp_LOAD (rn.toNat != 31) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off _ extra
  refine gb10_memoryBti_outcome (body := body) (sites := []) x s ready phase encoding matched
    (dispatch real x _ s (BtiStep.ready_see form s ready)) ?_
  dsimp only
  intro ordinary
  let cut := loadDecodeState form [] s
  have result := execute x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))
  rw [program] at result
  have atCut : CycleExecReady cut := cycleExecReady_see s form.seeIndex phase
  have encCut : ThisInstrA64 cut.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have chipCut : MatchesChipFull gb10 cut.regs := matched
  have cutRegs := orderedBaseState_regs cut
  rw [result]
  apply orderedLoadProg_ready _ _ _ _ cut atCut
  · intro _ _
    exact gb10_stackFault_ready (Decode.cycleExecReady_sameRegs cutRegs atCut) (cutRegs.symm ▸ chipCut)
  · intro va before selected
    have regs := selected.regs.trans cutRegs
    exact orderedReadPayload_ready (backing ordinary va before selected) rfl
      ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl width
      (Decode.cycleExecReady_sameRegs regs atCut) (regs.symm ▸ encCut) (regs.symm ▸ chipCut)

private theorem orderedStoreDecode_selected {F real : Type} [SailReal real] {form : Form} {Extra : State → Prop}
    {encode : F → BitVec 32} {body : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex [])
    (execute : MemStep.ExecEqM body spec) (x : F) (s : State)
    (rn rt : BitVec 5) (dsz : Nat)
    (program : spec.prog x = orderedStoreProg dsz false rn rt 0)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (ready : UserReady form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress rn (orderedBaseState cut) va before →
        GprStoreReleaseScope before (BitVec.addInt va 0) (dbytes dsz)
          (orderedAccess .MemOp_STORE (rn.toNat != 31) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off _ extra
  refine gb10_memoryBti_outcome (body := body) (sites := []) x s ready phase encoding matched
    (dispatch real x _ s (BtiStep.ready_see form s ready)) ?_
  dsimp only
  intro ordinary
  let cut := loadDecodeState form [] s
  have result := execute x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))
  rw [program] at result
  have atCut : CycleExecReady cut := cycleExecReady_see s form.seeIndex phase
  have encCut : ThisInstrA64 cut.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have chipCut : MatchesChipFull gb10 cut.regs := matched
  have cutRegs := orderedBaseState_regs cut
  rw [result]
  apply orderedStoreProg_ready _ _ _ cut atCut
  · intro _ _
    exact gb10_stackFault_ready (Decode.cycleExecReady_sameRegs cutRegs atCut) (cutRegs.symm ▸ chipCut)
  · intro va before selected
    have regs := selected.regs.trans cutRegs
    exact orderedStorePayload_ready (backing ordinary va before selected) rfl rfl rfl rfl rfl _ width
      (Decode.cycleExecReady_sameRegs regs atCut) (regs.symm ▸ encCut) (regs.symm ▸ chipCut)

theorem gb10_ldar_selected {real : Type} [SailReal real] {Extra : State → Prop} (x : LDAR.Fields) (s : State)
    (ready : UserReady LDAR.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState LDAR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprReadReleaseBacking before va (dbytes (LDAR.dsz x))
          (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (LDAR.encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (LDAR.encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (LDAR.encode x) : SailM Unit) s) := by
  have width : dbytes (LDAR.dsz x) = 1 ∨ dbytes (LDAR.dsz x) = 2 ∨ dbytes (LDAR.dsz x) = 4 ∨ dbytes (LDAR.dsz x) = 8 ∨ dbytes (LDAR.dsz x) = 16 := by
    unfold LDAR.dsz
    split <;> decide
  exact orderedLoadDecode_selected LDAR.decode_eq LDAR.exec_eq x s x.Rn x.Rt (LDAR.dsz x) (LDAR.dsz x) rfl
    width ready phase encoding matched backing extra

theorem gb10_ldarb_selected {real : Type} [SailReal real] {Extra : State → Prop} (x : LDARB.Fields) (s : State)
    (ready : UserReady LDARB.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState LDARB.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprReadReleaseBacking before va (dbytes 8)
          (orderedAccess .MemOp_LOAD (x.Rn.toNat != 31) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (LDARB.encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (LDARB.encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (LDARB.encode x) : SailM Unit) s) := by
  have width : dbytes 8 = 1 ∨ dbytes 8 = 2 ∨ dbytes 8 = 4 ∨ dbytes 8 = 8 ∨ dbytes 8 = 16 := by
    decide
  exact orderedLoadDecode_selected LDARB.decode_eq LDARB.exec_eq x s x.Rn x.Rt 8 32 rfl
    width ready phase encoding matched backing extra

theorem gb10_stlr_selected {real : Type} [SailReal real] {Extra : State → Prop} (x : STLR.Fields) (s : State)
    (ready : UserReady STLR.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState STLR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprStoreReleaseScope before (BitVec.addInt va 0) (dbytes (STLR.dsz x))
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (STLR.encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (STLR.encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (STLR.encode x) : SailM Unit) s) := by
  have width : dbytes (STLR.dsz x) = 1 ∨ dbytes (STLR.dsz x) = 2 ∨ dbytes (STLR.dsz x) = 4 ∨ dbytes (STLR.dsz x) = 8 ∨ dbytes (STLR.dsz x) = 16 := by
    unfold STLR.dsz
    split <;> decide
  exact orderedStoreDecode_selected STLR.decode_eq STLR.exec_eq x s x.Rn x.Rt (STLR.dsz x) rfl
    width ready phase encoding matched backing extra

theorem gb10_stlrb_selected {real : Type} [SailReal real] {Extra : State → Prop} (x : STLRB.Fields) (s : State)
    (ready : UserReady STLRB.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState STLRB.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (orderedBaseState cut) va before →
        GprStoreReleaseScope before (BitVec.addInt va 0) (dbytes 8)
          (orderedAccess .MemOp_STORE (x.Rn.toNat != 31) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (STLRB.encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (STLRB.encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (STLRB.encode x) : SailM Unit) s) := by
  have width : dbytes 8 = 1 ∨ dbytes 8 = 2 ∨ dbytes 8 = 4 ∨ dbytes 8 = 8 ∨ dbytes 8 = 16 := by
    decide
  exact orderedStoreDecode_selected STLRB.decode_eq STLRB.exec_eq x s x.Rn x.Rt 8 rfl
    width ready phase encoding matched backing extra


end IsaWitness.Chip.GB10

end
