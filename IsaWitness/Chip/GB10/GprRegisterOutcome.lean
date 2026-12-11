/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprIndexOutcome
public import IsaWitness.Chip.GB10.RegisterOffsetLiveness
import all IsaWitness.Chip.GB10.GprMemoryOutcome
import all IsaWitness.Chip.GB10.GprIndexOutcome
import all IsaWitness.Chip.GB10.IndexedMemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.RegisterOffsetNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
import IsaWitness.Std.Kit.LoadStore.WbDecode
import IsaWitness.Std.Kit.LoadStore.Writeback

import all IsaWitness.Std.Forms.LoadStore.Reg.Ldr
import all IsaWitness.Std.Forms.LoadStore.Reg.Ldrb
import all IsaWitness.Std.Forms.LoadStore.Reg.Ldrh
import all IsaWitness.Std.Forms.LoadStore.Reg.Ldrsb
import all IsaWitness.Std.Forms.LoadStore.Reg.Ldrsh
import all IsaWitness.Std.Forms.LoadStore.Reg.Ldrsw
import all IsaWitness.Std.Forms.LoadStore.Reg.Str
import all IsaWitness.Std.Forms.LoadStore.Reg.Strb
import all IsaWitness.Std.Forms.LoadStore.Reg.Strh

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Exception
open IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubExtend (kind extendSites)

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private theorem gprRegister_selected {F real : Type} [SailReal real] {form : Form}
    {word : F → BitVec 32} {Extra : State → Prop}
    (x : F) (s : State) (valid : Bool) (sites : List Nat) (body : Prog) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (word x) : SailM Unit) s =
      (regDecode valid (featureAt s.regs .FEAT_BTI) sites body).run (loadDecodeState form [] s))
    (ordinary : let cut := regOffsetDecodeState form valid sites s
      valid = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      MemoryBodyOutcome CycleExecReady (body.run cut))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (word x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (word x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (word x) : SailM Unit) s) := by
  let cut := regOffsetDecodeState form valid sites s
  let selected := if valid then body else undefProg
  let actualSites := if valid then sites else []
  obtain ⟨cutPhase, cutLatch, cutChip⟩ := gprIndexedPrefix actualSites s cut rfl phase latch matched
  have regs : cut.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have feature : featureAt cut.regs .FEAT_BTI = featureAt s.regs .FEAT_BTI := by rw [regs]; rfl
  have exactRun : (__DecodeA64 (real := real) s.regs._PC.toNat (word x) : SailM Unit) s =
      (EodCases.eodW (featureAt s.regs .FEAT_BTI) selected).run cut := by
    rw [dispatch]
    cases valid <;>
      simp only [regDecode, selected, cut, regOffsetDecodeState, loadDecodeState, BtiStep.run_bumps,
        Bool.false_eq_true, ite_false, ite_true] <;> rfl
  apply gb10_memoryDecode_selected_with_undefined (word x) s ((cycleExecReady_iff s).1 phase).1.off ?_ extra
  rw [exactRun]
  refine eodProgram_memoryOutcome _ selected cut
    (fun _ _ => gb10_branchTargetException_outcome (pcBits cut) cut cutPhase cutLatch cutChip) feature ?_
  intro guard
  cases valid
  · exact .inr ⟨cut, rfl, cutPhase⟩
  · exact .inl (ordinary rfl (guard.imp (fun no => feature.trans no) id))

open Forms.LoadStore.LdrReg in
theorem gb10_ldrReg_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprReadReleaseBacking before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let body := regLoadProg (dsz x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s
  let execSites := (if x.opt.getLsbD 1 then [4548, 4549, 4550] else []) ++ extendSites
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  refine gprRegister_selected (form := form) (word := encode) x s (x.opt.getLsbD 1) [4548, 4549, 4550]
    body phase latch matched
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using
      decode_eq (featureAt s.regs .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) ?_ extra
  dsimp only
  intro legal guard
  have actual : regOffsetState cut = loadDecodeState form execSites s := regOffsetState_afterDecode _ _ _ _
  simp only [body, regLoadProg, Prog.run_peek, BtiStep.run_bumps]
  change MemoryBodyOutcome CycleExecReady
    ((loadProg 4546 4547 (dsz x) (regsz x) false x.Rn x.Rt (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      false false false true).run (regOffsetState cut))
  rw [actual]
  exact gprLoadBody_outcome execSites s 4546 4547 true (dsz x) (regsz x) false x.Rn x.Rt
    (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut) width phase latch matched
    (by rw [← actual]; exact backing legal guard)

open Forms.LoadStore.LdrbReg in
theorem gb10_ldrbReg_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprReadReleaseBacking before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let body := regLoadProg (dsz x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s
  let execSites := (if x.opt.getLsbD 1 then [4551, 4552, 4553] else []) ++ extendSites
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  refine gprRegister_selected (form := form) (word := encode) x s (x.opt.getLsbD 1) [4551, 4552, 4553]
    body phase latch matched
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using
      decode_eq (featureAt s.regs .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) ?_ extra
  dsimp only
  intro legal guard
  have actual : regOffsetState cut = loadDecodeState form execSites s := regOffsetState_afterDecode _ _ _ _
  simp only [body, regLoadProg, Prog.run_peek, BtiStep.run_bumps]
  change MemoryBodyOutcome CycleExecReady
    ((loadProg 4546 4547 (dsz x) (regsz x) false x.Rn x.Rt (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      false false false true).run (regOffsetState cut))
  rw [actual]
  exact gprLoadBody_outcome execSites s 4546 4547 true (dsz x) (regsz x) false x.Rn x.Rt
    (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut) width phase latch matched
    (by rw [← actual]; exact backing legal guard)

open Forms.LoadStore.LdrhReg in
theorem gb10_ldrhReg_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprReadReleaseBacking before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let body := regLoadProg (dsz x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s
  let execSites := (if x.opt.getLsbD 1 then [4554, 4555, 4556] else []) ++ extendSites
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  refine gprRegister_selected (form := form) (word := encode) x s (x.opt.getLsbD 1) [4554, 4555, 4556]
    body phase latch matched
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using
      decode_eq (featureAt s.regs .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) ?_ extra
  dsimp only
  intro legal guard
  have actual : regOffsetState cut = loadDecodeState form execSites s := regOffsetState_afterDecode _ _ _ _
  simp only [body, regLoadProg, Prog.run_peek, BtiStep.run_bumps]
  change MemoryBodyOutcome CycleExecReady
    ((loadProg 4546 4547 (dsz x) (regsz x) false x.Rn x.Rt (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      false false false true).run (regOffsetState cut))
  rw [actual]
  exact gprLoadBody_outcome execSites s 4546 4547 true (dsz x) (regsz x) false x.Rn x.Rt
    (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut) width phase latch matched
    (by rw [← actual]; exact backing legal guard)

open Forms.LoadStore.LdrsbReg in
theorem gb10_ldrsbReg_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprReadReleaseBacking before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let body := regLoadProg (dsz x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s
  let execSites := (if x.opt.getLsbD 1 then [4557, 4558, 4559] else []) ++ extendSites
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  refine gprRegister_selected (form := form) (word := encode) x s (x.opt.getLsbD 1) [4557, 4558, 4559]
    body phase latch matched
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using
      decode_eq (featureAt s.regs .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) ?_ extra
  dsimp only
  intro legal guard
  have actual : regOffsetState cut = loadDecodeState form execSites s := regOffsetState_afterDecode _ _ _ _
  simp only [body, regLoadProg, Prog.run_peek, BtiStep.run_bumps]
  change MemoryBodyOutcome CycleExecReady
    ((loadProg 4546 4547 (dsz x) (regsz x) true x.Rn x.Rt (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      false false false true).run (regOffsetState cut))
  rw [actual]
  exact gprLoadBody_outcome execSites s 4546 4547 true (dsz x) (regsz x) true x.Rn x.Rt
    (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut) width phase latch matched
    (by rw [← actual]; exact backing legal guard)

open Forms.LoadStore.LdrshReg in
theorem gb10_ldrshReg_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprReadReleaseBacking before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let body := regLoadProg (dsz x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s
  let execSites := (if x.opt.getLsbD 1 then [4560, 4561, 4562] else []) ++ extendSites
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  refine gprRegister_selected (form := form) (word := encode) x s (x.opt.getLsbD 1) [4560, 4561, 4562]
    body phase latch matched
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using
      decode_eq (featureAt s.regs .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) ?_ extra
  dsimp only
  intro legal guard
  have actual : regOffsetState cut = loadDecodeState form execSites s := regOffsetState_afterDecode _ _ _ _
  simp only [body, regLoadProg, Prog.run_peek, BtiStep.run_bumps]
  change MemoryBodyOutcome CycleExecReady
    ((loadProg 4546 4547 (dsz x) (regsz x) true x.Rn x.Rt (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      false false false true).run (regOffsetState cut))
  rw [actual]
  exact gprLoadBody_outcome execSites s 4546 4547 true (dsz x) (regsz x) true x.Rn x.Rt
    (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut) width phase latch matched
    (by rw [← actual]; exact backing legal guard)

open Forms.LoadStore.LdrswReg in
theorem gb10_ldrswReg_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprReadReleaseBacking before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let body := regLoadProg (dsz x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s
  let execSites := (if x.opt.getLsbD 1 then [4563, 4564, 4565] else []) ++ extendSites
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  refine gprRegister_selected (form := form) (word := encode) x s (x.opt.getLsbD 1) [4563, 4564, 4565]
    body phase latch matched
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using
      decode_eq (featureAt s.regs .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) ?_ extra
  dsimp only
  intro legal guard
  have actual : regOffsetState cut = loadDecodeState form execSites s := regOffsetState_afterDecode _ _ _ _
  simp only [body, regLoadProg, Prog.run_peek, BtiStep.run_bumps]
  change MemoryBodyOutcome CycleExecReady
    ((loadProg 4546 4547 (dsz x) (regsz x) true x.Rn x.Rt (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      false false false true).run (regOffsetState cut))
  rw [actual]
  exact gprLoadBody_outcome execSites s 4546 4547 true (dsz x) (regsz x) true x.Rn x.Rt
    (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut) width phase latch matched
    (by rw [← actual]; exact backing legal guard)

open Forms.LoadStore.StrReg in
theorem gb10_strReg_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprStoreReleaseScope before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (storeAccess 4546 4547 true decoded))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let body := regStoreProg (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s
  let execSites := (if x.opt.getLsbD 1 then [4569, 4570, 4571] else []) ++ extendSites
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  refine gprRegister_selected (form := form) (word := encode) x s (x.opt.getLsbD 1) [4569, 4570, 4571]
    body phase latch matched
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using
      decode_eq (featureAt s.regs .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) ?_ extra
  dsimp only
  intro legal guard
  have actual : regOffsetState cut = loadDecodeState form execSites s := regOffsetState_afterDecode _ _ _ _
  simp only [body, regStoreProg, Prog.run_peek, BtiStep.run_bumps]
  change MemoryBodyOutcome CycleExecReady
    ((storeProg 4546 4547 (dsz x) x.Rn x.Rt (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      false false false false true).run (regOffsetState cut))
  rw [actual]
  exact gprStoreBody_outcome execSites s 4546 4547 true (dsz x) x.Rn x.Rt
    (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut) width phase latch matched
    (by rw [← actual]; exact backing legal guard)

open Forms.LoadStore.StrbReg in
theorem gb10_strbReg_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprStoreReleaseScope before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (storeAccess 4546 4547 true decoded))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let body := regStoreProg (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s
  let execSites := (if x.opt.getLsbD 1 then [4572, 4573, 4574] else []) ++ extendSites
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  refine gprRegister_selected (form := form) (word := encode) x s (x.opt.getLsbD 1) [4572, 4573, 4574]
    body phase latch matched
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using
      decode_eq (featureAt s.regs .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) ?_ extra
  dsimp only
  intro legal guard
  have actual : regOffsetState cut = loadDecodeState form execSites s := regOffsetState_afterDecode _ _ _ _
  simp only [body, regStoreProg, Prog.run_peek, BtiStep.run_bumps]
  change MemoryBodyOutcome CycleExecReady
    ((storeProg 4546 4547 (dsz x) x.Rn x.Rt (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      false false false false true).run (regOffsetState cut))
  rw [actual]
  exact gprStoreBody_outcome execSites s 4546 4547 true (dsz x) x.Rn x.Rt
    (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut) width phase latch matched
    (by rw [← actual]; exact backing legal guard)

open Forms.LoadStore.StrhReg in
theorem gb10_strhReg_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true → (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4546 4547 decoded) va before →
        GprStoreReleaseScope before (va + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (storeAccess 4546 4547 true decoded))
    (extra : ∀ t, let outcome := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s
      outcome = .ok () t ∨ outcome = .error (.User (.Error_Undefined ())) t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let body := regStoreProg (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s
  let execSites := (if x.opt.getLsbD 1 then [4575, 4576, 4577] else []) ++ extendSites
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    first | decide | (split <;> decide)
  refine gprRegister_selected (form := form) (word := encode) x s (x.opt.getLsbD 1) [4575, 4576, 4577]
    body phase latch matched
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using
      decode_eq (featureAt s.regs .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) ?_ extra
  dsimp only
  intro legal guard
  have actual : regOffsetState cut = loadDecodeState form execSites s := regOffsetState_afterDecode _ _ _ _
  simp only [body, regStoreProg, Prog.run_peek, BtiStep.run_bumps]
  change MemoryBodyOutcome CycleExecReady
    ((storeProg 4546 4547 (dsz x) x.Rn x.Rt (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      false false false false true).run (regOffsetState cut))
  rw [actual]
  exact gprStoreBody_outcome execSites s 4546 4547 true (dsz x) x.Rn x.Rt
    (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut) width phase latch matched
    (by rw [← actual]; exact backing legal guard)


end IsaWitness.Chip.GB10
end
