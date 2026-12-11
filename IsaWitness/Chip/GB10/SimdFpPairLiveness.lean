/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpPairNoME
public import IsaWitness.Chip.GB10.SimdFpMemoryLiveness

import IsaWitness.Std.Model.Regime
import all IsaWitness.Chip.GB10.SimdFpMemoryLiveness
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpPairNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Mem IsaWitness.Std.Forms.SimdFpPair
set_option autoImplicit false
namespace IsaWitness.Chip.GB10
open IsaWitness.Std.Mem.Store IsaWitness.Std.Exception IsaWitness.Std.Translate.Proof
open IsaWitness.Std.SimdAccess IsaWitness.Std.UserView.Decode

/-- Backing for both actual SIMD/FP loads in sequence, scoped at the intermediate state. -/
def SimdPairReadReleaseBacking (size : VectorTransferSize) (va : BitVec 64) (acc : AccessDescriptor) (s : State) : Prop :=
  SimdReadReleaseBacking s (BitVec.addInt va 0) size.bytes acc ∧
    ∀ v t, Mem_read (BitVec.addInt va 0) size.bytes acc s = .ok v t →
      SimdReadReleaseBacking t (BitVec.addInt va (size.bytes : Int)) size.bytes acc

/-- RAM scope for both stores, with the second walk evaluated after the first actual write. -/
def SimdPairStoreReleaseScope (size : VectorTransferSize) (rt : Fin 32) (va : BitVec 64)
    (acc : AccessDescriptor) (s : State) : Prop :=
  SimdStoreReleaseScope s (BitVec.addInt va 0) size.bytes acc ∧
    ∀ t, Mem_set (BitVec.addInt va 0) size.bytes acc (SimdReg.readV rt size.bits s.regs) s = .ok () t →
      SimdStoreReleaseScope t (BitVec.addInt va (size.bytes : Int)) size.bytes acc

private theorem simdPairRead_outcomes {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (size : VectorTransferSize) (backing : SimdPairReadReleaseBacking size va acc s)
    (simd : acc.acctype = .AccessType_ASIMD) (data : DataLoadAcc acc)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) : SimdPairReadOutcomes size va acc s := by
  obtain ⟨first, second⟩ := backing
  rcases simdRead_normal_or_fault_regs size first simd data unordered entry with ⟨v, t, loaded, regs⟩ | fault
  · refine ⟨.inl ⟨v, t, loaded⟩, ?_⟩
    intro v' t' reached
    rw [loaded] at reached
    cases reached
    exact simdRead_normal_or_fault size (second v t loaded) simd data unordered
      (fun u same => entry u (same.trans regs))
  · refine ⟨.inr fault, ?_⟩
    obtain ⟨u, failed⟩ := fault
    intro value t reached
    rw [failed] at reached
    cases reached

private theorem simdPairStore_outcomes {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (size : VectorTransferSize) (rt rt2 : Fin 32) (scope : SimdPairStoreReleaseScope size rt va acc s)
    (simd : acc.acctype = .AccessType_ASIMD) (store : StoreAcc acc)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) : SimdPairStoreOutcomes size rt rt2 va acc s := by
  obtain ⟨first, second⟩ := scope
  rcases simdStore_normal_or_fault_regs size (SimdReg.readV rt size.bits s.regs)
    first simd store entry with ⟨t, written, regs⟩ | fault
  · refine ⟨.inl ⟨t, written⟩, ?_⟩
    intro t' reached
    rw [written] at reached
    cases reached
    exact simdStore_normal_or_fault size (SimdReg.readV rt2 size.bits s.regs) (second t written) simd store
      (fun u same => entry u (same.trans regs))
  · refine ⟨.inr fault, ?_⟩
    obtain ⟨u, failed⟩ := fault
    intro t reached
    rw [failed] at reached
    cases reached

/-- GB10 paired vector read backing is only required after the actual FP and base checks. -/
def PairVectorLoadRelease (form : Form) (s : State) (mode : VectorPairAddressing)
    (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2) : Prop :=
  let decoded := vectorPairDecodeState rt rt2 (loadDecodeState form [] s)
  ∀ size t address before, pairSize opc = some size → AArch64_CheckFPEnabled () decoded = .ok () t →
    SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
    SimdPairReadReleaseBacking size.transfer (mode.accessAddress address (pairOffset size imm))
      (vectorPairAccess mode .MemOp_LOAD rn t) before

/-- GB10 paired vector store backing follows the actual FP check, base, and write order. -/
def PairVectorStoreRelease (form : Form) (s : State) (mode : VectorPairAddressing)
    (rn rt : BitVec 5) (imm : BitVec 7) (opc : BitVec 2) : Prop :=
  let decoded := loadDecodeState form [] s
  ∀ size t address before, pairSize opc = some size → AArch64_CheckFPEnabled () decoded = .ok () t →
    SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
    SimdPairStoreReleaseScope size.transfer (pairRegister rt) (mode.accessAddress address (pairOffset size imm))
      (vectorPairAccess mode .MemOp_STORE rn t) before

private theorem pairVectorStack_of_matches {form : Form} (s decoded : State)
    (mode : VectorPairAddressing) (rn : BitVec 5) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (same : decoded.regs = (loadDecodeState form [] s).regs) :
    ∀ t, AArch64_CheckFPEnabled () decoded = .ok () t → LoadStackEntry rn (vectorPairBaseState mode t) := by
  intro t enabled _ _
  have cfg : ReadyBtiStep.ExecutionConfig decoded.regs := by
    rw [same]
    exact ReadyBtiStep.preparedConfig ready _ _
  let checked := spCheckState (vectorPairBaseState mode t)
  have regs : checked.regs = (loadDecodeState form [] s).regs := by
    simp only [checked, spCheckState, skipState_regs, bump_regs, vectorPairBaseState_regs]
    exact (checkFPEnabled_regs decoded t cfg.el0 cfg.noAArch32Above cfg.aa64el0 enabled).trans same
  obtain ⟨user, halted, quiet, _, profile⟩ := decodedLoadEntryInputs [] s checked regs ready off encoding matched
  exact spAlignmentFault_taken_of_matches checked user halted quiet profile

private theorem gb10_pairVectorLoad_noME {real : Type} [SailReal real] {form : Form}
    (word : BitVec 32) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      (pairDecodeProg mode rn rt rt2 imm opc (featureAt s.regs .FEAT_BTI)).run (loadDecodeState form [] s))
    (backing : PairVectorLoadRelease form s mode rn rt rt2 imm opc) :
    NoME (__DecodeExecute (real := real) .__A64 word) s := by
  let decoded := loadDecodeState form [] s
  let after := vectorPairDecodeState rt rt2 decoded
  have same : after.regs = decoded.regs := vectorPairDecodeState_regs _ _ _
  have cfg : ReadyBtiStep.ExecutionConfig decoded.regs := ReadyBtiStep.preparedConfig ready _ _
  have sites : after = BtiStep.bumpsState (if duplicates rt rt2 then [1197] else [])
      {s with regs := Register.SEE.set form.seeIndex s.regs} := by
    unfold after vectorPairDecodeState decoded loadDecodeState
    split <;> rfl
  have fp : FpAccessEdge after := sites.symm ▸
    gb10_fpAccessEdge_atPrefix (if duplicates rt rt2 then [1197] else []) s ready off encoding matched
  have bti : TakenBtiEdge after := sites.symm ▸
    gb10_takenBtiEdge_of_matches (if duplicates rt rt2 then [1197] else []) s ready off encoding matched
  refine vectorPairLoadDecode_noME word s off decoded mode rn rt rt2 imm opc dispatch cfg
    (gb10_takenBtiEdge_of_matches [] s ready off encoding matched) bti fp
    (pairVectorStack_of_matches s after mode rn ready off encoding matched same) ?_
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

private theorem gb10_pairVectorStore_noME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit}
    (dispatch : BtiStep.DecodeEq encode model form.seeIndex []) (x : F) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (programRun : ∀ t, MemStep.MemReady t →
      model x t = (match pairSize opc with
        | none => .raise (fun _ => .Error_Undefined ())
        | some size => strVectorPairProg mode size rn (pairRegister rt) (pairRegister rt2)
            (pairOffset size imm) : Prog).run t)
    (backing : PairVectorStoreRelease form s mode rn rt imm opc) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine vectorPairStoreDecode_noME dispatch x s ready off mode rn rt rt2 imm opc programRun
    (gb10_takenBtiEdge_of_matches [] s ready off encoding matched)
    (gb10_fpAccessEdge_atPrefix [] s ready off encoding matched)
    (pairVectorStack_of_matches s _ mode rn ready off encoding matched rfl) ?_
  intro size t address before width enabled base
  have regs := (base.regs.trans (vectorPairBaseState_regs mode t)).trans (simdFp_prefix_regs ready enabled)
  obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regs ready off encoding matched
  let acc := vectorPairAccess mode .MemOp_STORE rn t
  have simd : acc.acctype = .AccessType_ASIMD := rfl
  have store : StoreAcc acc := ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact simdPairStore_outcomes size.transfer (pairRegister rt) (pairRegister rt2)
    (backing size t address before width enabled base) simd store (simdDataAbortEntry simd user halted quiet enc profile)

open LdpPost in
theorem gb10_ldpPostVector_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : PairVectorLoadRelease form s .postIndexed x.rn x.rt x.rt2 x.imm x.opc) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_pairVectorLoad_noME (encode x) s ready off encoding matched .postIndexed x.rn x.rt x.rt2 x.imm x.opc
    (decode_eq _ real x _ s ready rfl) backing


open LdpOffset in
theorem gb10_ldpOffsetVector_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : PairVectorLoadRelease form s .offset x.rn x.rt x.rt2 x.imm x.opc) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_pairVectorLoad_noME (encode x) s ready off encoding matched .offset x.rn x.rt x.rt2 x.imm x.opc
    (decode_eq _ real x _ s ready rfl) backing


open StpPost in
theorem gb10_stpPostVector_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : PairVectorStoreRelease form s .postIndexed x.rn x.rt x.imm x.opc) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_pairVectorStore_noME decode_eq x s ready off encoding matched .postIndexed x.rn x.rt x.rt2 x.imm x.opc
    (program_run x) backing


open StpPre in
theorem gb10_stpPreVector_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : PairVectorStoreRelease form s .preIndexed x.rn x.rt x.imm x.opc) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_pairVectorStore_noME decode_eq x s ready off encoding matched .preIndexed x.rn x.rt x.rt2 x.imm x.opc
    (program_run x) backing


open StpOffset in
theorem gb10_stpOffsetVector_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : PairVectorStoreRelease form s .offset x.rn x.rt x.imm x.opc) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_pairVectorStore_noME decode_eq x s ready off encoding matched .offset x.rn x.rt x.rt2 x.imm x.opc
    (program_run x) backing

end IsaWitness.Chip.GB10

end
