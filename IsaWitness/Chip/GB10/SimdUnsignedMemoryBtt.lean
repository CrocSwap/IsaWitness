/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SimdFpMemoryLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import all IsaWitness.Chip.GB10.SimdFpMemoryLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import all IsaWitness.Std.Forms.SimdFpUnsigned.Decode
import all IsaWitness.Chip.GB10.SimdSignedMemoryBtt
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
public import IsaWitness.Chip.GB10.FpEntryLiveness
public import IsaWitness.Chip.GB10.ReleaseReadBacking

import IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import IsaWitness.Std.Model.Regime
import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdUnsignedMemoryBtt

public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdSingleMemoryBttCatalogue

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Kit.Closure.UserOnly
open IsaWitness.Std.Exception IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.SimdFpUnsigned

namespace IsaWitness.Chip.GB10
open IsaWitness.Std.UserView.Btt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem gb10SimdReadMemory (x : Ldr.Fields) (s : State)
    (ready : UserReady Ldr.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Ldr.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      SimdReadReleaseBacking before (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_LOAD (x.rn.toNat != 31) t)) :
    ∀ size t address before, Forms.SimdFpUnsigned.transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled ()
        (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.SimdFpUnsigned.Ldr.form.seeIndex s.regs}) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      let action := Mem_read (address + Forms.SimdFpUnsigned.offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_LOAD (x.rn.toNat != 31) t)
      (∃ v final, action before = .ok v final) ∨
        ∃ final, action before = .error (.User (.Error_ExceptionTaken ())) final := by
  intro size t address before selected enabled base
  obtain ⟨simd, data, unordered⟩ := simdLoad_descriptor x.rn t
  have regs := (base.regs.trans (simdMemoryBaseState_regs 4460 4461 t)).trans (simdFp_prefix_regs ready enabled)
  obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regs ready off encoding matched
  exact simdRead_normal_or_fault size (backing size t address before selected enabled base) simd data unordered
    (simdDataAbortEntry simd user halted quiet enc profile)

theorem gb10_ldrVectorU_btt {real : Type} [SailReal real] (x : Ldr.Fields) (s : State)
    (ready : UserReady Ldr.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Ldr.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      SimdReadReleaseBacking before (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_LOAD (x.rn.toNat != 31) t)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Ldr.encode x)) s :=
  ldrVectorU_btt x s ready step (gb10_fpAccessEdge_atPrefix [] s ready step.off encoding matched)
    (gb10_takenBtiEdge_of_matches [] s ready step.off encoding matched)
    (simdFp_stack_at s x.rn ready step.off encoding matched)
    (gb10SimdReadMemory x s ready step.off encoding matched backing)

/-- The GB10 unsigned-immediate SIMD/FP store uses its actual FP, SP, BTI and data-abort edges. -/
theorem gb10SimdStoreMemory (x : Str.Fields) (s : State)
    (ready : UserReady Str.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Str.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      SimdStoreReleaseScope before (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_STORE (x.rn.toNat != 31) t)) :
    ∀ size t address before, Forms.SimdFpUnsigned.transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled ()
        (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.SimdFpUnsigned.Str.form.seeIndex s.regs}) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      let action := Mem_set (address + Forms.SimdFpUnsigned.offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_STORE (x.rn.toNat != 31) t)
        (SimdReg.readV (Forms.SimdFpUnsigned.Str.target x.rt) size.bits before.regs)
      (∃ final, action before = .ok () final) ∨
        ∃ final, action before = .error (.User (.Error_ExceptionTaken ())) final := by
  intro size t address before selected enabled base
  obtain ⟨simd, store⟩ := simdStore_descriptor x.rn t
  have regs := (base.regs.trans (simdMemoryBaseState_regs 4460 4461 t)).trans (simdFp_prefix_regs ready enabled)
  obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regs ready off encoding matched
  exact simdStore_normal_or_fault size _ (backing size t address before selected enabled base) simd store
    (simdDataAbortEntry simd user halted quiet enc profile)

theorem gb10_strVectorU_btt {real : Type} [SailReal real] (x : Str.Fields) (s : State)
    (ready : UserReady Str.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Str.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      SimdStoreReleaseScope before (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_STORE (x.rn.toNat != 31) t)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Str.encode x)) s :=
  strVectorU_btt x s ready step (gb10_fpAccessEdge_atPrefix [] s ready step.off encoding matched)
    (gb10_takenBtiEdge_of_matches [] s ready step.off encoding matched)
    (simdFp_stack_at s x.rn ready step.off encoding matched)
    (gb10SimdStoreMemory x s ready step.off encoding matched backing)


end IsaWitness.Chip.GB10
end
