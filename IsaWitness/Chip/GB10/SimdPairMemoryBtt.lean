/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdPairExecuteBtt
public import IsaWitness.Chip.GB10.SimdFpPairLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import all IsaWitness.Chip.GB10.SimdFpPairLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarIndexedMemoryBtt
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpPairNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpPairNoME
public import IsaWitness.Chip.GB10.SimdFpMemoryLiveness

import IsaWitness.Std.Model.Regime
import all IsaWitness.Chip.GB10.SimdFpMemoryLiveness
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpPairNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdPairMemoryBtt

public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdPairBttCatalogue

public section
open IsaWitness.Std.UserView.Btt
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Mem IsaWitness.Std.Forms.SimdFpPair
set_option autoImplicit false


namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
open IsaWitness.Std.UserView.Btt IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Exception
open IsaWitness.Std.Translate.Proof

private theorem gb10SimdPairLoadMemory {form : Form} (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (backing : PairVectorLoadRelease form s mode rn rt rt2 imm opc) :
    ∀ size t address before, pairSize opc = some size →
      AArch64_CheckFPEnabled () (vectorPairDecodeState rt rt2 (loadDecodeState form [] s)) = .ok () t →
      SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
      SimdPairReadOutcomes size.transfer (mode.accessAddress address (pairOffset size imm))
        (vectorPairAccess mode .MemOp_LOAD rn t) before := by
  let decoded := loadDecodeState form [] s
  let after := vectorPairDecodeState rt rt2 decoded
  have same : after.regs = decoded.regs := vectorPairDecodeState_regs _ _ _
  have cfg : ReadyBtiStep.ExecutionConfig decoded.regs := ReadyBtiStep.preparedConfig ready _ _
  intro size t address before width enabled base
  have afterCfg : ReadyBtiStep.ExecutionConfig after.regs := same.symm ▸ cfg
  have fpRegs := checkFPEnabled_regs after t afterCfg.el0 afterCfg.noAArch32Above afterCfg.aa64el0 enabled
  have regs := (base.regs.trans (vectorPairBaseState_regs mode t)).trans (fpRegs.trans same)
  obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regs ready off encoding matched
  let acc := vectorPairAccess mode .MemOp_LOAD rn t
  have simd : acc.acctype = .AccessType_ASIMD := rfl
  have data : DataLoadAcc acc := ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact simdPairRead_outcomes size.transfer (backing size t address before width enabled base)
    simd data rfl (simdDataAbortEntry simd user halted quiet enc profile)

private theorem gb10_pairVectorLoad_btt {real : Type} [SailReal real] {form : Form}
    (word : BitVec 32) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      (pairDecodeProg mode rn rt rt2 imm opc (featureAt s.regs .FEAT_BTI)).run (loadDecodeState form [] s))
    (backing : PairVectorLoadRelease form s mode rn rt rt2 imm opc) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 word) s := by
  let decoded := loadDecodeState form [] s
  let after := vectorPairDecodeState rt rt2 decoded
  have same : after.regs = decoded.regs := vectorPairDecodeState_regs _ _ _
  have cfg : ReadyBtiStep.ExecutionConfig decoded.regs := ReadyBtiStep.preparedConfig ready _ _
  have sites : after = BtiStep.bumpsState (if duplicates rt rt2 then [1197] else [])
      {s with regs := Register.SEE.set form.seeIndex s.regs} := by
    unfold after vectorPairDecodeState decoded loadDecodeState
    split <;> rfl
  have fp : FpAccessEdge after := sites.symm ▸
    gb10_fpAccessEdge_atPrefix (if duplicates rt rt2 then [1197] else []) s ready step.off encoding matched
  have bti : TakenBtiEdge after := sites.symm ▸
    gb10_takenBtiEdge_of_matches (if duplicates rt rt2 then [1197] else []) s ready step.off encoding matched
  refine vectorPairLoadDecode_btt word s step decoded ⟨step.user.el0, step.btt⟩
    (memReady_decode form.seeIndex [] (memReady_of ready)) mode rn rt rt2 imm opc dispatch cfg
    (gb10_takenBtiEdge_of_matches [] s ready step.off encoding matched) bti fp
    (pairVectorStack_of_matches s after mode rn ready step.off encoding matched same)
    (gb10SimdPairLoadMemory s ready step.off encoding matched mode rn rt rt2 imm opc backing)

private theorem gb10SimdPairStoreMemory {form : Form} (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (backing : PairVectorStoreRelease form s mode rn rt imm opc) :
    ∀ size t address before, pairSize opc = some size →
      AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
      SimdPairStoreOutcomes size.transfer (pairRegister rt) (pairRegister rt2) (mode.accessAddress address (pairOffset size imm))
        (vectorPairAccess mode .MemOp_STORE rn t) before := by
  intro size t address before width enabled base
  have regs := (base.regs.trans (vectorPairBaseState_regs mode t)).trans (simdFp_prefix_regs ready enabled)
  obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regs ready off encoding matched
  let acc := vectorPairAccess mode .MemOp_STORE rn t
  have simd : acc.acctype = .AccessType_ASIMD := rfl
  have store : StoreAcc acc := ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact simdPairStore_outcomes size.transfer (pairRegister rt) (pairRegister rt2)
    (backing size t address before width enabled base) simd store (simdDataAbortEntry simd user halted quiet enc profile)

private theorem gb10_pairVectorStore_btt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit}
    (dispatch : BtiStep.DecodeEq encode model form.seeIndex []) (x : F) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) (source : BttKeep (model x))
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (programRun : ∀ t, MemStep.MemReady t →
      model x t = (match pairSize opc with
        | none => .raise (fun _ => .Error_Undefined ())
        | some size => strVectorPairProg mode size rn (pairRegister rt) (pairRegister rt2)
            (pairOffset size imm) : Prog).run t)
    (backing : PairVectorStoreRelease form s mode rn rt imm opc) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine vectorPairStoreDecode_btt dispatch x s ready step source mode rn rt rt2 imm opc programRun
    (gb10_takenBtiEdge_of_matches [] s ready step.off encoding matched)
    (gb10_fpAccessEdge_atPrefix [] s ready step.off encoding matched)
    (pairVectorStack_of_matches s _ mode rn ready step.off encoding matched rfl)
    (gb10SimdPairStoreMemory s ready step.off encoding matched mode rn rt rt2 imm opc backing)

open LdpPost in
theorem gb10_ldpPostVector_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : PairVectorLoadRelease form s .postIndexed x.rn x.rt x.rt2 x.imm x.opc) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_pairVectorLoad_btt (encode x) s ready step encoding matched .postIndexed x.rn x.rt x.rt2 x.imm x.opc
    (decode_eq _ real x _ s ready rfl) backing


open LdpOffset in
theorem gb10_ldpOffsetVector_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : PairVectorLoadRelease form s .offset x.rn x.rt x.rt2 x.imm x.opc) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_pairVectorLoad_btt (encode x) s ready step encoding matched .offset x.rn x.rt x.rt2 x.imm x.opc
    (decode_eq _ real x _ s ready rfl) backing


open StpPost in
theorem gb10_stpPostVector_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : PairVectorStoreRelease form s .postIndexed x.rn x.rt x.imm x.opc) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_pairVectorStore_btt decode_eq x s ready step encoding matched
    (by
      unfold model
      cases pairSize x.opc
      · exact of_frame _ (fun _ => rfl)
      · exact vectorPairSource _ _ .MemOp_STORE _ _ _ _ false)
    .postIndexed x.rn x.rt x.rt2 x.imm x.opc
    (program_run x) backing


open StpPre in
theorem gb10_stpPreVector_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : PairVectorStoreRelease form s .preIndexed x.rn x.rt x.imm x.opc) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_pairVectorStore_btt decode_eq x s ready step encoding matched
    (by
      unfold model
      cases pairSize x.opc
      · exact of_frame _ (fun _ => rfl)
      · exact vectorPairSource _ _ .MemOp_STORE _ _ _ _ false)
    .preIndexed x.rn x.rt x.rt2 x.imm x.opc
    (program_run x) backing


open StpOffset in
theorem gb10_stpOffsetVector_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : PairVectorStoreRelease form s .offset x.rn x.rt x.imm x.opc) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_pairVectorStore_btt decode_eq x s ready step encoding matched
    (by
      unfold model
      cases pairSize x.opc
      · exact of_frame _ (fun _ => rfl)
      · exact vectorPairSource _ _ .MemOp_STORE _ _ _ _ false)
    .offset x.rn x.rt x.rt2 x.imm x.opc
    (program_run x) backing

theorem gb10SimdPairBranchScope :
    SimdPairBranchScope (fun s => MatchesChipFull gb10 s.regs) PairVectorLoadRelease PairVectorStoreRelease where
  bti := fun sites s ready off latch matched => gb10_takenBtiEdge_of_matches sites s ready off latch matched
  fp := fun sites s ready off latch matched => gb10_fpAccessEdge_atPrefix sites s ready off latch matched
  stack := fun s decoded mode rn ready off latch matched same =>
    pairVectorStack_of_matches s decoded mode rn ready off latch matched same
  loadMemory := fun s ready off latch matched mode rn rt rt2 imm opc backing =>
    gb10SimdPairLoadMemory s ready off latch matched mode rn rt rt2 imm opc backing
  storeMemory := fun s ready off latch matched mode rn rt rt2 imm opc backing =>
    gb10SimdPairStoreMemory s ready off latch matched mode rn rt rt2 imm opc backing

end IsaWitness.Chip.GB10
end
