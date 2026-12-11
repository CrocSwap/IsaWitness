/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SimdSingleOutcome
import all IsaWitness.Chip.GB10.SimdSingleOutcome
public import IsaWitness.Chip.GB10.SimdFpPairLiveness
import all IsaWitness.Chip.GB10.SimdFpPairLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpPairNoME
import all IsaWitness.Std.Kit.LoadStore.SIMDFPPairLoad
import all IsaWitness.Std.Forms.SimdFpPair.Decode
import all IsaWitness.Std.UserView.Decode.Forms.Internal.Retry
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Kit.LoadStore.SIMDFPPair
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.SimdAccess
open IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000

open Forms.SimdFpPair Regime Exception IsaWitness.Std.Mem.Store

private theorem pairPrefix_outcome (mode : VectorPairAddressing) (op : MemOp) (rn : BitVec 5)
    (k : AccessDescriptor → BitVec 64 → Prog) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (payload : ∀ t addr before, AArch64_CheckFPEnabled () s = .ok () t →
      SimdMemoryAddress rn (vectorPairBaseState mode t) addr before →
      CycleExecReady before → ThisInstrA64 before.regs → MatchesChipFull gb10 before.regs →
      MemoryBodyOutcome CycleExecReady ((k (vectorPairAccess mode op rn t) addr).run before)) :
    DecoderOutcome (pairPrefix mode op rn k).run s := by
  unfold pairPrefix
  apply fpPrefix_outcome _ s cfg (gb10_fpAccessOutcome s cfg phase encoding matched)
  intro t enabled valid
  have regs := checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 enabled
  have base := vectorPairBaseState_regs mode t
  apply MemoryBodyOutcome.checked
  simp only [BtiStep.run_bumps, accASIMDProg_run]
  apply baseProg_memoryOutcome rn _ (vectorPairBaseState mode t)
  · intro _ _
    exact gb10_stackFault_ready (Decode.cycleExecReady_sameRegs base valid) ((base.trans regs).symm ▸ matched)
  · intro addr before selected
    have same := selected.regs.trans base
    exact payload t addr before enabled selected (Decode.cycleExecReady_sameRegs same valid)
      ((same.trans regs).symm ▸ encoding) ((same.trans regs).symm ▸ matched)

private theorem pairWriteNext_ready (rt rt2 : Fin 32) {bits : Nat} (v w : BitVec bits)
    (k : Prog) (s : State) (phase : CycleExecReady s)
    (finish : ∀ t, CycleExecReady t → MemoryBodyOutcome CycleExecReady (k.run t)) :
    MemoryBodyOutcome CycleExecReady ((writeVectorPair rt rt2 v w k).run s) := by
  obtain ⟨t, first, valid⟩ := cycleExecReady_writeV rt (fun _ => v) s phase
  obtain ⟨u, second, live⟩ := cycleExecReady_writeV rt2 (fun _ => w) t valid
  simp only [writeVectorPair, Prog.thenProg_run, bind, EStateM.bind, first, second]
  exact finish u live

private theorem pairUnknown_ready (size : VectorTransferSize) (unknown : Bool) (left right : BitVec size.bits)
    (k : BitVec size.bits → BitVec size.bits → Prog) (s : State) (phase : CycleExecReady s)
    (finish : ∀ v w t, CycleExecReady t → MemoryBodyOutcome CycleExecReady ((k v w).run t)) :
    MemoryBodyOutcome CycleExecReady ((pairUnknown size unknown left right k).run s) := by
  cases unknown
  · exact finish left right s phase
  · obtain ⟨v, first⟩ := undef_pure (.bits size.bits) trivial (nextLabel 6 s) (bumpState 6 s)
    obtain ⟨w, second⟩ := undef_pure (.bits size.bits) trivial (nextLabel 6 (bumpState 6 s)) (bumpState 6 (bumpState 6 s))
    simp only [pairUnknown, ite_true, Prog.run_choose, first, second]
    exact finish v w _ (Decode.cycleExecReady_sameRegs (by rfl) phase)

private theorem pairRead_ready {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (w : VectorTransferSize) (k : BitVec w.bits → BitVec w.bits → Prog)
    (backing : SimdPairReadReleaseBacking w va acc s)
    (simd : acc.acctype = .AccessType_ASIMD) (data : DataLoadAcc acc)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (valid : CycleExecReady s) (instr : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (finish : ∀ v r t, CycleExecReady t → MemoryBodyOutcome CycleExecReady ((k v r).run t)) :
    MemoryBodyOutcome CycleExecReady ((readVectorPair w va acc k).run s) := by
  have entry (u : State) (same : u.regs = s.regs) := gb10_dataAbortEntry_ready (acc := acc)
    (by rw [simd]; rfl) (Decode.cycleExecReady_sameRegs same valid) (same.symm ▸ instr) (same.symm ▸ chip)
  rcases simdRead_normal_or_fault_regs_with_terminal w backing.1 simd data unordered entry with
    ⟨v, t, first, regs⟩ | ⟨t, first, done⟩
  · simp only [readVectorPair, Prog.run_call, IsaWitness.Std.Call.run, Mem.Call.run, first]
    rcases simdRead_normal_or_fault_regs_with_terminal w (backing.2 v t first) simd data unordered
        (fun u same => entry u (same.trans regs)) with ⟨r, u, second, more⟩ | ⟨u, second, done⟩
    · simpa only [second] using finish v r u (Decode.cycleExecReady_sameRegs (more.trans regs) valid)
    · exact .inr ⟨u, by simp only [second], done⟩
  · exact .inr ⟨t, by simp only [readVectorPair, Prog.run_call, IsaWitness.Std.Call.run, Mem.Call.run, first], done⟩

private theorem pairStore_ready {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (w : VectorTransferSize) (rt rt2 : Fin 32) (k : Prog)
    (backing : SimdPairStoreReleaseScope w rt va acc s)
    (simd : acc.acctype = .AccessType_ASIMD) (store : StoreAcc acc)
    (valid : CycleExecReady s) (instr : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (finish : ∀ t, CycleExecReady t → MemoryBodyOutcome CycleExecReady (k.run t)) :
    MemoryBodyOutcome CycleExecReady ((storeVectorPair w rt rt2 va acc k).run s) := by
  have entry (u : State) (same : u.regs = s.regs) := gb10_dataAbortEntry_ready (acc := acc)
    (by rw [simd]; rfl) (Decode.cycleExecReady_sameRegs same valid) (same.symm ▸ instr) (same.symm ▸ chip)
  rcases simdStore_normal_or_fault_regs_with_terminal w (SimdReg.readV rt w.bits s.regs) backing.1 simd store entry with
    ⟨t, first, regs⟩ | ⟨t, first, done⟩
  · simp only [storeVectorPair, Prog.run_peek, Prog.run_call, IsaWitness.Std.Call.run, Mem.Call.run, first]
    rcases simdStore_normal_or_fault_regs_with_terminal w (SimdReg.readV rt2 w.bits s.regs)
        (backing.2 t first) simd store (fun u same => entry u (same.trans regs)) with
        ⟨u, second, more⟩ | ⟨u, second, done⟩
    · simpa only [second] using finish u (Decode.cycleExecReady_sameRegs (more.trans regs) valid)
    · exact .inr ⟨u, by simp only [second], done⟩
  · exact .inr ⟨t, by simp only [storeVectorPair, Prog.run_peek, Prog.run_call, IsaWitness.Std.Call.run, Mem.Call.run, first], done⟩

private theorem vectorEod_ready (flag : Bool) (body : Prog) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = flag) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) (ordinary : DecoderOutcome body.run s) :
    DecoderOutcome (EodCases.eodW flag body).run s := by
  have step := ((cycleExecReady_iff s).1 phase).1
  have eq := EodCases.eod_bind flag body.run body s feature step.user.aarch64 step.user.aa64el0 rfl
  rcases gb10_systemEndOfDecode_outcomes s step.user (haltedAt_of_off step.off)
      (catchQuiet_of_off s s step.off (same_refl' s)) enc matched with ok | ⟨t, taken⟩
  · exact decoderOutcome_of_eq (by rw [← eq]; simp only [EStateM.bind, ok]) ordinary
  · have ep := gb10_systemEndOfDecode_ready (Extra := fun _ => True) s phase True.intro enc matched
    rw [taken] at ep
    exact cycleDecodeOutcome_of_taken (by rw [← eq]; simp only [EStateM.bind, taken]) ep

private theorem gb10_pairVectorStore_selected {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit}
    (dispatch : BtiStep.DecodeEq encode model form.seeIndex []) (x : F) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (programRun : ∀ t, MemStep.MemReady t →
      model x t = (match pairSize opc with
        | none => .raise (fun _ => .Error_Undefined ())
        | some size => strVectorPairProg mode size rn (pairRegister rt) (pairRegister rt2)
            (pairOffset size imm) : Prog).run t)
    (backing : PairVectorStoreRelease form s mode rn rt imm opc) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  apply simdReleaseBti_outcome_at (body := model) (sites := []) x s ready phase encoding matched
    (dispatch real x _ s (BtiStep.ready_see form s ready))
  let decoded := loadDecodeState form [] s
  have live : CycleExecReady decoded := cycleExecReady_see s form.seeIndex phase
  have enc : ThisInstrA64 decoded.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  apply decoderOutcome_of_eq (programRun decoded (MemStep.memReady_decode _ _ (MemStep.memReady_of ready)))
  cases width : pairSize opc with
  | none => exact cycleDecodeOutcome_of_undefined rfl live
  | some size =>
    apply pairPrefix_outcome mode .MemOp_STORE rn _ decoded (ReadyBtiStep.preparedConfig ready _ _) live enc matched
    intro t addr before enabled base valid instr chip
    apply pairStore_ready _ _ _ _ (backing size t addr before width enabled base) rfl
      ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ valid instr chip
    exact vectorPairExit_ready _ _ _

private theorem gb10_pairVectorLoad_selected {real : Type} [SailReal real] {form : Form}
    (word : BitVec 32) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      (pairDecodeProg mode rn rt rt2 imm opc (featureAt s.regs .FEAT_BTI)).run (loadDecodeState form [] s))
    (backing : PairVectorLoadRelease form s mode rn rt rt2 imm opc) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 word) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 word : SailM Unit) s) := by
  let decoded := loadDecodeState form [] s
  let after := vectorPairDecodeState rt rt2 decoded
  have same : after.regs = decoded.regs := vectorPairDecodeState_regs rt rt2 decoded
  have live : CycleExecReady decoded := cycleExecReady_see s form.seeIndex phase
  have enc : ThisInstrA64 decoded.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have next := Decode.cycleExecReady_sameRegs same live
  have cfg : ReadyBtiStep.ExecutionConfig decoded.regs := ReadyBtiStep.preparedConfig ready _ _
  have raw : DecoderOutcome (__DecodeA64 (real := real) s.regs._PC.toNat word) s := by
    apply decoderOutcome_of_eq dispatch
    unfold pairDecodeProg
    cases width : pairSize opc with
    | none => exact vectorEod_ready _ _ decoded rfl live enc matched (cycleDecodeOutcome_of_undefined rfl live)
    | some size =>
      let flag := featureAt decoded.regs .FEAT_BTI
      have casesAt (action : PairAction) :
          let body := match action with
            | .transfer unknown => ldrVectorPairProg mode size rn (pairRegister rt) (pairRegister rt2) (pairOffset size imm) unknown
            | .undefined => .raise (fun _ => .Error_Undefined ())
            | .stop => .raise (fun _ => .Error_ExceptionTaken ())
          DecoderOutcome (EodCases.eodW flag body).run after := by
        apply vectorEod_ready flag _ after (by rw [same]) next (same.symm ▸ enc) (same.symm ▸ matched)
        cases action with
        | transfer unknown =>
          apply pairPrefix_outcome mode .MemOp_LOAD rn _ after (same.symm ▸ cfg) next (same.symm ▸ enc) (same.symm ▸ matched)
          intro t addr before enabled base valid instr chip
          apply pairRead_ready _ _ (backing size t addr before width enabled base) rfl
            ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl valid instr chip
          intro v w u state
          apply pairUnknown_ready _ _ _ _ _ u state
          intro v w a liveA
          exact pairWriteNext_ready _ _ v w _ a liveA (vectorPairExit_ready _ _ _)
        | undefined => exact cycleDecodeOutcome_of_undefined rfl next
        | stop => exact cycleDecodeOutcome_of_taken rfl (exec_to_end next)
      cases overlap : duplicates rt rt2
      · simp only [pairOverlap, Bool.false_eq_true, ite_false]
        exact decoderOutcome_of_eq (by simp only [after, vectorPairDecodeState, overlap, Bool.false_eq_true, ite_false, flag, decoded] <;> rfl) (casesAt (.transfer false))
      · obtain ⟨rank, draw⟩ := undef_pure (.range 0 2) (by change (0 : Int) ≤ 2; decide) (nextLabel 1197 decoded) (bumpState 1197 decoded)
        refine decoderOutcome_of_eq (s := decoded) (t := after) ?_ (casesAt (pairAction rank))
        simp only [pairOverlap, overlap, ite_true, Prog.run_choose, draw, after, vectorPairDecodeState]
        cases pairAction rank <;> rfl
  have ran := decodeExecute_eq_of_noSee word s ((cycleExecReady_iff s).1 phase).1.off raw.2.1
  have out := decoderOutcome_of_eq ran raw
  exact ⟨out.1, out.2.2⟩

open LdpPost in
theorem gb10_ldpPostVector_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : PairVectorLoadRelease form s .postIndexed x.rn x.rt x.rt2 x.imm x.opc) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) :=
  gb10_pairVectorLoad_selected (encode x) s ready phase encoding matched .postIndexed x.rn x.rt x.rt2 x.imm x.opc
    (decode_eq _ real x _ s ready rfl) backing


open LdpOffset in
theorem gb10_ldpOffsetVector_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : PairVectorLoadRelease form s .offset x.rn x.rt x.rt2 x.imm x.opc) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) :=
  gb10_pairVectorLoad_selected (encode x) s ready phase encoding matched .offset x.rn x.rt x.rt2 x.imm x.opc
    (decode_eq _ real x _ s ready rfl) backing


open StpPost in
theorem gb10_stpPostVector_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : PairVectorStoreRelease form s .postIndexed x.rn x.rt x.imm x.opc) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) :=
  gb10_pairVectorStore_selected decode_eq x s ready phase encoding matched .postIndexed x.rn x.rt x.rt2 x.imm x.opc
    (program_run x) backing


open StpPre in
theorem gb10_stpPreVector_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : PairVectorStoreRelease form s .preIndexed x.rn x.rt x.imm x.opc) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) :=
  gb10_pairVectorStore_selected decode_eq x s ready phase encoding matched .preIndexed x.rn x.rt x.rt2 x.imm x.opc
    (program_run x) backing


open StpOffset in
theorem gb10_stpOffsetVector_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : PairVectorStoreRelease form s .offset x.rn x.rt x.imm x.opc) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) :=
  gb10_pairVectorStore_selected decode_eq x s ready phase encoding matched .offset x.rn x.rt x.rt2 x.imm x.opc
    (program_run x) backing

end IsaWitness.Chip.GB10
end
