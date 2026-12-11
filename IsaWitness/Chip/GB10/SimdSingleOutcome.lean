/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseFpEntryOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.SimdTransferOutcome
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdMemoryBodyOutcome
public import IsaWitness.Chip.GB10.GprMemoryOutcome
public import IsaWitness.Chip.GB10.ReleaseDecodeOutcome
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoSError
import all IsaWitness.Chip.GB10.SimdFpMemoryLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleSError
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
import all IsaWitness.Std.Forms.SimdFpUnsigned.Decode

public import IsaWitness.Chip.GB10.SimdFpSignedLiveness
public import IsaWitness.Chip.GB10.SimdFpRegisterLiveness
import all IsaWitness.Chip.GB10.SimdFpSignedLiveness
import all IsaWitness.Chip.GB10.SimdFpRegisterLiveness
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdFpRegisterNoME
import all IsaWitness.Std.Forms.SimdFpImmediate.Decode
import all IsaWitness.Std.Forms.SimdFpRegister
import all IsaWitness.Std.Kit.LoadStore.SIMDFPPairStore

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.SimdAccess
open IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000

private theorem fpOutcome_atDecode {form : Form} (s : State) (sites : List Nat)
    (ready : UserReady form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs) : DecoderOutcome (AArch64_CheckFPEnabled ()) (loadDecodeState form sites s) := by
  let cut := loadDecodeState form sites s
  have regs : cut.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have valid := Decode.cycleExecReady_sameRegs regs (cycleExecReady_see s form.seeIndex phase)
  have enc : ThisInstrA64 cut.regs := by rw [regs]; exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  exact gb10_fpAccessOutcome cut (ReadyBtiStep.preparedConfig ready _ _) valid enc (by rw [regs]; exact chip)

private theorem fpPrefix_outcome (p : Prog) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (access : DecoderOutcome (AArch64_CheckFPEnabled ()) s)
    (ordinary : ∀ t, AArch64_CheckFPEnabled () s = .ok () t → CycleExecReady t → DecoderOutcome p.run t) :
    DecoderOutcome (checkFpen p).run s := by
  have eq := checkFpen_run p s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  cases check : AArch64_CheckFPEnabled () s with
  | error e t =>
    exact decoderOutcome_of_eq (by rw [← eq]; simp only [EStateM.bind, check]) access
  | ok v t =>
    cases v
    have phase := access.2.2
    rw [check] at phase
    exact decoderOutcome_of_eq (by rw [← eq]; simp only [EStateM.bind, check]) (ordinary t check (cycleOutcomeReady_ok_iff.mp phase))

theorem vectorImmediatePrefix_outcome (first second : Nat) (op : MemOp) (rn : BitVec 5) (tag : Bool)
    (k : AccessDescriptor → BitVec 64 → Prog) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (fp : DecoderOutcome (AArch64_CheckFPEnabled ()) s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs)
    (payload : ∀ t address before, AArch64_CheckFPEnabled () s = .ok () t →
      SimdMemoryAddress rn (simdMemoryBaseState first second t) address before →
      CycleExecReady before → ThisInstrA64 before.regs → MatchesChipFull gb10 before.regs →
      MemoryBodyOutcome CycleExecReady
        ((k (simdMemoryAccess first second op tag t) address).run before)) :
    DecoderOutcome (vectorImmediatePrefix first second op rn tag k).run s := by
  apply fpPrefix_outcome _ s cfg fp
  intro t enabled valid
  have regs := checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 enabled
  have base := simdMemoryBaseState_regs first second t
  apply MemoryBodyOutcome.checked
  apply simdMemoryBase_ready first second op rn tag id k t
  · intro _ _
    exact gb10_stackFault_ready (Decode.cycleExecReady_sameRegs base valid) ((base.trans regs).symm ▸ chip)
  · intro addr before selected
    have same := selected.regs.trans base
    exact payload t addr before enabled selected (Decode.cycleExecReady_sameRegs same valid)
      ((same.trans regs).symm ▸ latch) ((same.trans regs).symm ▸ chip)

theorem simdReleaseBti_outcome_at {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (x : F) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs)
    (dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x) (loadDecodeState form sites s))
    (ordinary : DecoderOutcome (body x) (loadDecodeState form sites s)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have step := ((cycleExecReady_iff _).1 phase).1
  exact ⟨noSError_a64_bti_at x s ready step.off step.btt dispatch
      (fun _ => ⟨ordinary.1, ordinary.2.1⟩),
    gb10_cycleOutcome_of_bti_at x s step.off dispatch latch chip (cycleExecReady_see s form.seeIndex phase) ordinary.2⟩

private theorem vectorPairExit_ready (mode : VectorPairAddressing) (rn : BitVec 5) (addr : BitVec 64)
    (s : State) (phase : CycleExecReady s) : MemoryBodyOutcome CycleExecReady ((vectorPairExit mode rn addr).run s) := by
  unfold vectorPairExit
  split
  · split
    · simp only [setSP, Prog.run_setRegs]
      have live := cycleExecReady_writeSP_EL0 s addr phase
      exact .inl ⟨(), _, simdSpeTail_ready _ live, live⟩
    · simp only [setX, Prog.run_setRegs]
      have live := cycleExecReady_writeX64 s phase rn addr
      exact .inl ⟨(), _, simdSpeTail_ready _ live, live⟩
  · exact .inl ⟨(), s, simdSpeTail_ready s phase, phase⟩

theorem simdTransferThen_ready (load : Bool) (first second : Nat) (tag : Bool) (t : State)
    (w : VectorTransferSize) (rt : Fin 32) (va : BitVec 64) (k : Prog) (before : State)
    (valid : CycleExecReady before) (instr : ThisInstrA64 before.regs) (matched : MatchesChipFull gb10 before.regs)
    (finish : ∀ u, CycleExecReady u → MemoryBodyOutcome CycleExecReady (k.run u))
    (scope : let acc := simdMemoryAccess first second (registerMemOp load) tag t
      if load then SimdReadReleaseBacking before va w.bytes acc else SimdStoreReleaseScope before va w.bytes acc) :
    let acc := simdMemoryAccess first second (registerMemOp load) tag t
    let p := if load then loadVectorThen w rt va acc k else storeVectorThen w rt va acc k
    MemoryBodyOutcome CycleExecReady (p.run before) := by
  cases load
  · let acc := simdMemoryAccess first second .MemOp_STORE tag t
    have simd : acc.acctype = .AccessType_ASIMD := rfl
    have store : IsaWitness.Std.Mem.Store.StoreAcc acc := ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    apply storeVectorThen_ready _ _ _ _ _ _ valid _ finish
    rcases simdStore_normal_or_fault_regs_with_terminal w _ scope simd store
        (fun u regs => gb10_dataAbortEntry_ready (by rfl) (Decode.cycleExecReady_sameRegs regs valid)
          (regs.symm ▸ instr) (regs.symm ▸ matched)) with ⟨u, wrote, regs⟩ | fault
    · exact .inl ⟨(), u, wrote, regs⟩
    · exact .inr fault
  · let acc := simdMemoryAccess first second .MemOp_LOAD tag t
    have simd : acc.acctype = .AccessType_ASIMD := rfl
    have data : IsaWitness.Std.Mem.Store.DataLoadAcc acc := ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl⟩
    apply loadVectorThen_ready _ _ _ _ _ _ valid _ finish
    exact simdRead_normal_or_fault_regs_with_terminal w scope simd data rfl
      (fun u regs => gb10_dataAbortEntry_ready (by rfl) (Decode.cycleExecReady_sameRegs regs valid)
        (regs.symm ▸ instr) (regs.symm ▸ matched))

section
open Forms.SimdFpUnsigned

open Ldr in
theorem gb10_ldrVectorU_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs)
    (backing : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      SimdReadReleaseBacking before (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_LOAD (x.rn.toNat != 31) t)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have fp := fpOutcome_atDecode s [] ready phase latch chip
  apply simdReleaseBti_outcome_at (body := model) (sites := []) x s ready phase latch chip (decode_eq real x _ s (BtiStep.ready_see form s ready))
  let cut := loadDecodeState form [] s
  have atCut : CycleExecReady cut := cycleExecReady_see s form.seeIndex phase
  have enc : ThisInstrA64 cut.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  apply decoderOutcome_of_eq (program_run x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready)))
  unfold program
  split
  · exact cycleDecodeOutcome_of_undefined rfl atCut
  · rename_i size hw
    apply vectorImmediatePrefix_outcome 4460 4461 _ x.rn _ _ cut (ReadyBtiStep.preparedConfig ready _ _) fp enc chip
    intro t addr before enabled base valid instr matched
    obtain ⟨simd, data, unordered⟩ := simdLoad_descriptor x.rn t
    apply loadVectorThen_ready _ _ _ _ _ _ valid
    · exact simdRead_normal_or_fault_regs_with_terminal size (backing size t addr before hw enabled base) simd data unordered
        (fun u regs => gb10_dataAbortEntry_ready (by rw [simd]; rfl) (Decode.cycleExecReady_sameRegs regs valid)
          (regs.symm ▸ instr) (regs.symm ▸ matched))
    · intro u live
      exact .inl ⟨(), u, simdSpeTail_ready u live, live⟩

open Str in
theorem gb10_strVectorU_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (chip : MatchesChipFull gb10 s.regs)
    (backing : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      SimdStoreReleaseScope before (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_STORE (x.rn.toNat != 31) t)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have fp := fpOutcome_atDecode s [] ready phase latch chip
  apply simdReleaseBti_outcome_at (body := model) (sites := []) x s ready phase latch chip (decode_eq real x _ s (BtiStep.ready_see form s ready))
  let cut := loadDecodeState form [] s
  have atCut : CycleExecReady cut := cycleExecReady_see s form.seeIndex phase
  have enc : ThisInstrA64 cut.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  apply decoderOutcome_of_eq (program_run x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready)))
  unfold program
  split
  · exact cycleDecodeOutcome_of_undefined rfl atCut
  · rename_i size hw
    apply vectorImmediatePrefix_outcome 4460 4461 _ x.rn _ _ cut (ReadyBtiStep.preparedConfig ready _ _) fp enc chip
    intro t addr before enabled base valid instr matched
    obtain ⟨simd, store⟩ := simdStore_descriptor x.rn t
    apply storeVectorThen_ready _ _ _ _ _ _ valid
    · rcases simdStore_normal_or_fault_regs_with_terminal size _ (backing size t addr before hw enabled base) simd store
        (fun u regs => gb10_dataAbortEntry_ready (by rw [simd]; rfl) (Decode.cycleExecReady_sameRegs regs valid)
          (regs.symm ▸ instr) (regs.symm ▸ matched)) with ⟨u, wrote, regs⟩ | fault
      · exact .inl ⟨(), u, wrote, regs⟩
      · exact .inr fault
    · intro u live
      exact .inl ⟨(), u, simdSpeTail_ready u live, live⟩

end

section
open Forms.SimdFpImmediate
private theorem gb10_signedVector_selected {F real : Type} [SailReal real] {form : Form} {encode : F → BitVec 32}
    (mode : VectorImmediateMode) (load : Bool) (rn rt : BitVec 5) (imm : BitVec 9)
    (size : Option VectorTransferSize) (x : F) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => immediateModel mode load rt rn imm size)
        (loadDecodeState form [] s))
    (backing : SignedSimdReleaseBacking form s mode load rn (sign_extend imm 64) size) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have fp := fpOutcome_atDecode s [] ready phase encoding matched
  apply simdReleaseBti_outcome_at (body := fun _ => immediateModel mode load rt rn imm size) (sites := []) x s ready phase encoding matched dispatch
  let decoded := loadDecodeState form [] s
  have atCut : CycleExecReady decoded := cycleExecReady_see s form.seeIndex phase
  have encCut : ThisInstrA64 decoded.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  apply decoderOutcome_of_eq (immediate_run mode load rt rn imm size decoded (MemStep.memReady_decode _ _ (MemStep.memReady_of ready)))
  cases hw : size with
  | none => exact cycleDecodeOutcome_of_undefined rfl atCut
  | some w =>
    simp only [immediateProg, signedVectorProg]
    apply vectorImmediatePrefix_outcome _ _ _ rn _ _ decoded (ReadyBtiStep.preparedConfig ready _ _) fp encCut matched
    intro t addr before enabled base valid instr chip
    exact simdTransferThen_ready load _ _ _ t w _ _ _ before valid instr chip (vectorPairExit_ready _ _ _)
      (backing w t addr before hw enabled base)

open LdrPost in
theorem gb10_ldrPostVector_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SignedSimdReleaseBacking form s .postIndexed true x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) :=
  gb10_signedVector_selected .postIndexed true x.rn x.rt x.imm _ x s ready phase encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing


open LdrPre in
theorem gb10_ldrPreVector_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SignedSimdReleaseBacking form s .preIndexed true x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) :=
  gb10_signedVector_selected .preIndexed true x.rn x.rt x.imm _ x s ready phase encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing


open StrPost in
theorem gb10_strPostVector_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SignedSimdReleaseBacking form s .postIndexed false x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) :=
  gb10_signedVector_selected .postIndexed false x.rn x.rt x.imm _ x s ready phase encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing


open StrPre in
theorem gb10_strPreVector_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SignedSimdReleaseBacking form s .preIndexed false x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) :=
  gb10_signedVector_selected .preIndexed false x.rn x.rt x.imm _ x s ready phase encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing


open Ldur in
theorem gb10_ldurVector_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SignedSimdReleaseBacking form s .unscaled true x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) :=
  gb10_signedVector_selected .unscaled true x.rn x.rt x.imm _ x s ready phase encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing


open Stur in
theorem gb10_sturVector_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SignedSimdReleaseBacking form s .unscaled false x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) :=
  gb10_signedVector_selected .unscaled false x.rn x.rt x.imm _ x s ready phase encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing


end

section
open Forms.SimdFpRegister
private theorem gb10_registerVector_selected {F real : Type} [SailReal real] {form : Form} {encode : F → BitVec 32}
    (load : Bool) (rn rm rt : BitVec 5) (options : BitVec 3) (scale : BitVec 1)
    (size : Option VectorTransferSize) (x : F) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => registerModel load rn rm rt options scale size)
        (loadDecodeState form [] s))
    (backing : RegisterSimdReleaseBacking form s load rn rm options scale size) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have fp := fpOutcome_atDecode s Forms.AddSubExtend.extendSites ready phase encoding matched
  apply simdReleaseBti_outcome_at (body := fun _ => registerModel load rn rm rt options scale size) (sites := []) x s ready phase encoding matched dispatch
  let decoded := loadDecodeState form [] s
  have atCut : CycleExecReady decoded := cycleExecReady_see s form.seeIndex phase
  have encCut : ThisInstrA64 decoded.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  apply decoderOutcome_of_eq (registerProg_run load rn rm rt options scale size decoded (MemStep.memReady_decode _ _ (MemStep.memReady_of ready)))
  cases width : size with
  | none => exact cycleDecodeOutcome_of_undefined rfl atCut
  | some w =>
    cases valid : optionInvalid options
    · simp only [registerProg, valid, Bool.false_eq_true, ite_false]
      let offset := simdRegisterOffset w rm options scale decoded
      let t := simdRegisterFpState decoded
      have cfg : ReadyBtiStep.ExecutionConfig t.regs := by
        rw [simdRegisterFpState_regs]
        exact ReadyBtiStep.preparedConfig ready _ _
      let tail (acc : AccessDescriptor) (base : BitVec 64) :=
        if load then loadVector w (target rt) (base + offset) acc else storeVector w (target rt) (base + offset) acc
      have runEq : (registerVectorProg w load rn rm (target rt) (Forms.AddSubExtend.kind options)
          (scale == 1#1)).run decoded = (vectorImmediatePrefix 4578 4579 (registerMemOp load) rn true tail).run t := by
        simp only [registerVectorProg, Prog.run_peek, BtiStep.run_bumps, tail, offset, simdRegisterOffset]
        rfl
      apply decoderOutcome_of_eq runEq
      have same := simdRegisterFpState_regs decoded
      apply vectorImmediatePrefix_outcome _ _ _ rn _ _ t cfg fp (same.symm ▸ encCut) (same.symm ▸ matched)
      intro enabled addr before on base live instr chip
      exact simdTransferThen_ready load _ _ _ enabled w _ _ _ before live instr chip
        (fun u valid => .inl ⟨(), u, simdSpeTail_ready u valid, valid⟩) (backing w enabled addr before width valid on base)
    · simp only [registerProg, valid, ite_true]
      exact cycleDecodeOutcome_of_undefined rfl atCut

open Ldr in
theorem gb10_ldrRegVector_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : RegisterSimdReleaseBacking form s true x.rn x.rm x.optionBits x.scaleBit
      (transferSize x.high x.size)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) :=
  gb10_registerVector_selected true x.rn x.rm x.rt x.optionBits x.scaleBit _ x s ready phase encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing


open Str in
theorem gb10_strRegVector_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : RegisterSimdReleaseBacking form s false x.rn x.rm x.optionBits x.scaleBit
      (transferSize x.high x.size)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) :=
  gb10_registerVector_selected false x.rn x.rm x.rt x.optionBits x.scaleBit _ x s ready phase encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing


end
end IsaWitness.Chip.GB10
end
