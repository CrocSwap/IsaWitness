/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SimdFpRegisterLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import all IsaWitness.Chip.GB10.SimdFpRegisterLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SimdFpRegisterNoME
public import IsaWitness.Chip.GB10.SimdFpMemoryLiveness

import IsaWitness.Std.Model.Regime
import all IsaWitness.Chip.GB10.SimdFpMemoryLiveness
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdFpRegisterNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdRegisterMemoryBtt

public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdSingleMemoryBttCatalogue

public section
open IsaWitness.Std.UserView.Btt
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Forms.SimdFpRegister
set_option autoImplicit false
namespace IsaWitness.Chip.GB10
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)

theorem gb10SimdRegisterStack {form : Form} (s : State) (rn : BitVec 5)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    ∀ t, AArch64_CheckFPEnabled () (simdRegisterFpState (loadDecodeState form [] s)) = .ok () t →
      LoadStackEntry rn (simdMemoryBaseState 4578 4579 t) := by
  intro t enabled _ _
  let checked := spCheckState (simdMemoryBaseState 4578 4579 t)
  have regs : checked.regs = (loadDecodeState form [] s).regs := by
    simp only [checked, spCheckState, skipState_regs, IsaWitness.Std.Regime.bump_regs, simdMemoryBaseState_regs]
    exact registerFp_regs ready enabled
  obtain ⟨user, halted, quiet, _, profile⟩ := decodedLoadEntryInputs [] s checked regs ready off encoding matched
  exact spAlignmentFault_taken_of_matches checked user halted quiet profile
theorem gb10SimdRegisterMemory {form : Form}
    (load : Bool) (rn rm rt : BitVec 5) (options : BitVec 3) (scale : BitVec 1)
    (size : Option VectorTransferSize) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : RegisterSimdReleaseBacking form s load rn rm options scale size) :
    ∀ w t address before, size = some w → optionInvalid options = false →
      AArch64_CheckFPEnabled () (simdRegisterFpState (loadDecodeState form [] s)) = .ok () t →
      SimdMemoryAddress rn (simdMemoryBaseState 4578 4579 t) address before →
      registerSimdMemory load w rt (address + simdRegisterOffset w rm options scale (loadDecodeState form [] s)) t before := by
  intro w t address before width valid enabled base
  have scope := backing w t address before width valid enabled base
  have regs := (base.regs.trans (simdMemoryBaseState_regs 4578 4579 t)).trans (registerFp_regs ready enabled)
  obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regs ready off encoding matched
  cases load
  · let acc := simdMemoryAccess 4578 4579 .MemOp_STORE true t
    have simd : acc.acctype = .AccessType_ASIMD := rfl
    have store : StoreAcc acc := ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact simdStore_normal_or_fault w _ scope simd store (simdDataAbortEntry simd user halted quiet enc profile)
  · let acc := simdMemoryAccess 4578 4579 .MemOp_LOAD true t
    have simd : acc.acctype = .AccessType_ASIMD := rfl
    have data : DataLoadAcc acc := ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact simdRead_normal_or_fault w scope simd data rfl (simdDataAbortEntry simd user halted quiet enc profile)

private theorem gb10_registerVector_btt {F real : Type} [SailReal real] {form : Form} {encode : F → BitVec 32}
    (load : Bool) (rn rm rt : BitVec 5) (options : BitVec 3) (scale : BitVec 1)
    (size : Option VectorTransferSize) (x : F) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => registerModel load rn rm rt options scale size)
        (loadDecodeState form [] s))
    (backing : RegisterSimdReleaseBacking form s load rn rm options scale size) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  registerVector_decode_btt load rn rm rt options scale size x s ready step dispatch
    (gb10_fpAccessEdge_atPrefix Forms.AddSubExtend.extendSites s ready step.off encoding matched)
    (gb10_takenBtiEdge_of_matches [] s ready step.off encoding matched)
    (gb10SimdRegisterStack s rn ready step.off encoding matched)
    (gb10SimdRegisterMemory load rn rm rt options scale size s ready step.off encoding matched backing)

open Ldr in
theorem gb10_ldrRegVector_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : RegisterSimdReleaseBacking form s true x.rn x.rm x.optionBits x.scaleBit
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_registerVector_btt true x.rn x.rm x.rt x.optionBits x.scaleBit _ x s ready step encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing


open Str in
theorem gb10_strRegVector_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : RegisterSimdReleaseBacking form s false x.rn x.rm x.optionBits x.scaleBit
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_registerVector_btt false x.rn x.rm x.rt x.optionBits x.scaleBit _ x s ready step encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

end IsaWitness.Chip.GB10
end
