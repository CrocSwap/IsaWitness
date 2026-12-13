/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Defs.FpBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdPairMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpPairNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SimdAccess IsaWitness.Std.LdstKit
open IsaWitness.Std.UserView.Btt IsaWitness.Std.MemStep IsaWitness.Std.Mem
    IsaWitness.Std.Forms.SimdFpPair
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure SimdPairBranchScope (context : State → Prop)
    (loadBacking : Form → State → VectorPairAddressing → BitVec 5 → BitVec 5 → BitVec 5 → BitVec 7
     → BitVec 2 → Prop)
    (storeBacking : Form → State → VectorPairAddressing → BitVec 5 → BitVec 5 → BitVec 7 → BitVec 2
     → Prop) : Prop where
  bti : BranchBtiScope context
  fp : BranchFpAccessScope context
  stack : ∀ {form : Form} (s decoded : State) (mode : VectorPairAddressing) (rn : BitVec 5),
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s →
    decoded.regs = (loadDecodeState form [] s).regs →
    ∀ t, AArch64_CheckFPEnabled () decoded = .ok () t → LoadStackEntry rn
        (vectorPairBaseState mode t)
  loadMemory : ∀ {form : Form} (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (backing : loadBacking form s mode rn rt rt2 imm opc),
    ∀ size t address before, pairSize opc = some size →
      AArch64_CheckFPEnabled () (vectorPairDecodeState rt rt2 (loadDecodeState form [] s)) = .ok ()
          t →
      SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
      SimdPairReadOutcomes size.transfer (mode.accessAddress address (pairOffset size imm))
        (vectorPairAccess mode .MemOp_LOAD rn t) before
  storeMemory : ∀ {form : Form} (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (backing : storeBacking form s mode rn rt imm opc),
    ∀ size t address before, pairSize opc = some size →
      AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
      SimdPairStoreOutcomes size.transfer (pairRegister rt) (pairRegister rt2)
          (mode.accessAddress address (pairOffset size imm))
        (vectorPairAccess mode .MemOp_STORE rn t) before

variable {context : State → Prop}
    {loadBacking : Form → State → VectorPairAddressing → BitVec 5 → BitVec 5 → BitVec 5 → BitVec 7 → BitVec 2 → Prop}
    {storeBacking : Form → State → VectorPairAddressing → BitVec 5 → BitVec 5 → BitVec 7 → BitVec 2 → Prop}

private theorem pairVectorLoad_branch_btt {real : Type} [SailReal real] {form : Form}
    (execution : SimdPairBranchScope context loadBacking storeBacking)
    (word : BitVec 32) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (configured : context s)
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      (pairDecodeProg mode rn rt rt2 imm opc (featureAt s.regs .FEAT_BTI)).run
          (loadDecodeState form [] s))
    (backing : loadBacking form s mode rn rt rt2 imm opc) :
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
    execution.fp (if duplicates rt rt2 then [1197] else []) s ready step.off encoding configured
  have bti : TakenBtiEdge after := sites.symm ▸
    execution.bti (if duplicates rt rt2 then [1197] else []) s ready step.off encoding configured
  refine vectorPairLoadDecode_btt word s step decoded ⟨step.user.el0, step.btt⟩
    (memReady_decode form.seeIndex [] (memReady_of ready)) mode rn rt rt2 imm opc dispatch cfg
    (execution.bti [] s ready step.off encoding configured) bti fp
    (execution.stack s after mode rn ready step.off encoding configured same)
    (execution.loadMemory s ready step.off encoding configured mode rn rt rt2 imm opc backing)

private theorem pairVectorStore_branch_btt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit}
    (execution : SimdPairBranchScope context loadBacking storeBacking)
    (dispatch : BtiStep.DecodeEq encode model form.seeIndex []) (x : F) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s) (source : BttKeep (model x))
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (programRun : ∀ t, MemStep.MemReady t →
      model x t = (match pairSize opc with
        | none => .raise (fun _ => .Error_Undefined ())
        | some size => strVectorPairProg mode size rn (pairRegister rt) (pairRegister rt2)
            (pairOffset size imm) : Prog).run t)
    (backing : storeBacking form s mode rn rt imm opc) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine vectorPairStoreDecode_btt dispatch x s ready step source mode rn rt rt2 imm opc programRun
    (execution.bti [] s ready step.off encoding configured)
    (execution.fp [] s ready step.off encoding configured)
    (execution.stack s _ mode rn ready step.off encoding configured rfl)
    (execution.storeMemory s ready step.off encoding configured mode rn rt rt2 imm opc backing)

open LdpPost in
theorem ldpPostVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdPairBranchScope context loadBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : loadBacking form s .postIndexed x.rn x.rt x.rt2 x.imm x.opc) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  pairVectorLoad_branch_btt execution (encode x) s ready step encoding configured .postIndexed x.rn
      x.rt x.rt2 x.imm x.opc
    (decode_eq _ real x _ s ready rfl) backing

open LdpOffset in
theorem ldpOffsetVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdPairBranchScope context loadBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : loadBacking form s .offset x.rn x.rt x.rt2 x.imm x.opc) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  pairVectorLoad_branch_btt execution (encode x) s ready step encoding configured .offset x.rn x.rt
      x.rt2 x.imm x.opc
    (decode_eq _ real x _ s ready rfl) backing

open StpPost in
theorem stpPostVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdPairBranchScope context loadBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : storeBacking form s .postIndexed x.rn x.rt x.imm x.opc) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  pairVectorStore_branch_btt execution decode_eq x s ready step encoding configured
    (by
      unfold model
      cases pairSize x.opc
      · exact of_frame _ (fun _ => rfl)
      · exact vectorPairSource _ _ .MemOp_STORE _ _ _ _ false)
    .postIndexed x.rn x.rt x.rt2 x.imm x.opc
    (program_run x) backing

open StpPre in
theorem stpPreVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdPairBranchScope context loadBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : storeBacking form s .preIndexed x.rn x.rt x.imm x.opc) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  pairVectorStore_branch_btt execution decode_eq x s ready step encoding configured
    (by
      unfold model
      cases pairSize x.opc
      · exact of_frame _ (fun _ => rfl)
      · exact vectorPairSource _ _ .MemOp_STORE _ _ _ _ false)
    .preIndexed x.rn x.rt x.rt2 x.imm x.opc
    (program_run x) backing

open StpOffset in
theorem stpOffsetVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdPairBranchScope context loadBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : storeBacking form s .offset x.rn x.rt x.imm x.opc) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  pairVectorStore_branch_btt execution decode_eq x s ready step encoding configured
    (by
      unfold model
      cases pairSize x.opc
      · exact of_frame _ (fun _ => rfl)
      · exact vectorPairSource _ _ .MemOp_STORE _ _ _ _ false)
    .offset x.rn x.rt x.rt2 x.imm x.opc
    (program_run x) backing

/-- Selected SIMD/FP register pairs with typed SP, access and paired memory outcomes. -/
@[expose] def simdPairBranchForms (execution : SimdPairBranchScope context loadBacking storeBacking)
    :
    List (BranchDecodeForm context) := [
  scopedBranchForm Forms.SimdFpPair.LdpPost.form Forms.SimdFpPair.LdpPost.encode
    (fun x s => loadBacking Forms.SimdFpPair.LdpPost.form s .postIndexed x.rn x.rt x.rt2 x.imm
     x.opc)
    (fun real _ x s ready step latch cfg backing => ldpPostVector_branch_btt (real := real)
     execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpPair.LdpOffset.form Forms.SimdFpPair.LdpOffset.encode
    (fun x s => loadBacking Forms.SimdFpPair.LdpOffset.form s .offset x.rn x.rt x.rt2 x.imm x.opc)
    (fun real _ x s ready step latch cfg backing => ldpOffsetVector_branch_btt (real := real)
     execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpPair.StpPost.form Forms.SimdFpPair.StpPost.encode
    (fun x s => storeBacking Forms.SimdFpPair.StpPost.form s .postIndexed x.rn x.rt x.imm x.opc)
    (fun real _ x s ready step latch cfg backing => stpPostVector_branch_btt (real := real)
     execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpPair.StpPre.form Forms.SimdFpPair.StpPre.encode
    (fun x s => storeBacking Forms.SimdFpPair.StpPre.form s .preIndexed x.rn x.rt x.imm x.opc)
    (fun real _ x s ready step latch cfg backing => stpPreVector_branch_btt (real := real)
     execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpPair.StpOffset.form Forms.SimdFpPair.StpOffset.encode
    (fun x s => storeBacking Forms.SimdFpPair.StpOffset.form s .offset x.rn x.rt x.imm x.opc)
    (fun real _ x s ready step latch cfg backing => stpOffsetVector_branch_btt (real := real)
     execution x s ready step latch cfg backing)
]

end IsaWitness.Std.UserView.Decode
end
