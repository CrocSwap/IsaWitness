/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SimdFpSignedNoME
public import IsaWitness.Chip.GB10.SimdFpMemoryLiveness

import all IsaWitness.Chip.GB10.SimdFpMemoryLiveness
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdFpSignedNoME
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Forms.SimdFpImmediate
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)
set_option autoImplicit false
namespace IsaWitness.Chip.GB10

open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Exception IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView.Decode

/-- GB10 payload guarantees at the selected SIMD/FP address for signed-immediate transfers. -/
def SignedSimdReleaseBacking (form : Form) (s : State) (mode : VectorImmediateMode) (load : Bool)
    (rn : BitVec 5) (offset : BitVec 64) (size : Option VectorTransferSize) : Prop :=
  ∀ w t address before, size = some w →
    AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
    SimdMemoryAddress rn (simdMemoryBaseState mode.first mode.second t) address before →
    let va := mode.addressing.accessAddress address offset
    let acc := simdMemoryAccess mode.first mode.second
      (if load then .MemOp_LOAD else .MemOp_STORE) (mode.tag rn) t
    if load then SimdReadReleaseBacking before va w.bytes acc
    else SimdStoreReleaseScope before va w.bytes acc

private theorem signedStack_of_matches {form : Form} (s : State) (mode : VectorImmediateMode) (rn : BitVec 5)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    ∀ t, AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      LoadStackEntry rn (simdMemoryBaseState mode.first mode.second t) := by
  intro t enabled _ _
  let checked := spCheckState (simdMemoryBaseState mode.first mode.second t)
  have regs : checked.regs = (loadDecodeState form [] s).regs := by
    simp only [checked, spCheckState, skipState_regs, IsaWitness.Std.Regime.bump_regs, simdMemoryBaseState_regs]
    exact simdFp_prefix_regs ready enabled
  obtain ⟨user, halted, quiet, _, profile⟩ := decodedLoadEntryInputs [] s checked regs ready off encoding matched
  exact spAlignmentFault_taken_of_matches checked user halted quiet profile

private theorem gb10_signedVector_noME {F real : Type} [SailReal real] {form : Form} {encode : F → BitVec 32}
    (mode : VectorImmediateMode) (load : Bool) (rn rt : BitVec 5) (imm : BitVec 9)
    (size : Option VectorTransferSize) (x : F) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => immediateModel mode load rt rn imm size)
        (loadDecodeState form [] s))
    (backing : SignedSimdReleaseBacking form s mode load rn (sign_extend imm 64) size) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine signedVector_decode_noME mode load rn rt imm size x s ready off dispatch
    (gb10_fpAccessEdge_atPrefix [] s ready off encoding matched)
    (gb10_takenBtiEdge_of_matches [] s ready off encoding matched)
    (signedStack_of_matches s mode rn ready off encoding matched) ?_
  intro w t address before width enabled base
  have scope := backing w t address before width enabled base
  have regs := (base.regs.trans (simdMemoryBaseState_regs mode.first mode.second t)).trans
    (simdFp_prefix_regs ready enabled)
  obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regs ready off encoding matched
  cases load
  · let acc := simdMemoryAccess mode.first mode.second .MemOp_STORE (mode.tag rn) t
    have simd : acc.acctype = .AccessType_ASIMD := rfl
    have store : StoreAcc acc := ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact simdStore_normal_or_fault w _ scope simd store (simdDataAbortEntry simd user halted quiet enc profile)
  · let acc := simdMemoryAccess mode.first mode.second .MemOp_LOAD (mode.tag rn) t
    have simd : acc.acctype = .AccessType_ASIMD := rfl
    have data : DataLoadAcc acc := ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact simdRead_normal_or_fault w scope simd data rfl (simdDataAbortEntry simd user halted quiet enc profile)

open LdrPost in
theorem gb10_ldrPostVector_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SignedSimdReleaseBacking form s .postIndexed true x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_signedVector_noME .postIndexed true x.rn x.rt x.imm _ x s ready off encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing


open LdrPre in
theorem gb10_ldrPreVector_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SignedSimdReleaseBacking form s .preIndexed true x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_signedVector_noME .preIndexed true x.rn x.rt x.imm _ x s ready off encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing


open StrPost in
theorem gb10_strPostVector_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SignedSimdReleaseBacking form s .postIndexed false x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_signedVector_noME .postIndexed false x.rn x.rt x.imm _ x s ready off encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing


open StrPre in
theorem gb10_strPreVector_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SignedSimdReleaseBacking form s .preIndexed false x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_signedVector_noME .preIndexed false x.rn x.rt x.imm _ x s ready off encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing


open Ldur in
theorem gb10_ldurVector_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SignedSimdReleaseBacking form s .unscaled true x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_signedVector_noME .unscaled true x.rn x.rt x.imm _ x s ready off encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing


open Stur in
theorem gb10_sturVector_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SignedSimdReleaseBacking form s .unscaled false x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_signedVector_noME .unscaled false x.rn x.rt x.imm _ x s ready off encoding matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

end IsaWitness.Chip.GB10

end
