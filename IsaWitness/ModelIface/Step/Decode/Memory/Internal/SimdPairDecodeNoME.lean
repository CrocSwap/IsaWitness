/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdPairBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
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

variable {context : State → Prop}
    {loadBacking : Form → State → VectorPairAddressing → BitVec 5 → BitVec 5 → BitVec 5 → BitVec 7 → BitVec 2 → Prop}
    {storeBacking : Form → State → VectorPairAddressing → BitVec 5 → BitVec 5 → BitVec 7 → BitVec 2 → Prop}

private theorem pairVectorLoad_branch_noME {real : Type} [SailReal real] {form : Form}
    (execution : SimdPairBranchScope context loadBacking storeBacking)
    (word : BitVec 32) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (configured : context s)
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      (pairDecodeProg mode rn rt rt2 imm opc (featureAt s.regs .FEAT_BTI)).run
          (loadDecodeState form [] s))
    (backing : loadBacking form s mode rn rt rt2 imm opc) :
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
    execution.fp (if duplicates rt rt2 then [1197] else []) s ready off encoding configured
  have bti : TakenBtiEdge after := sites.symm ▸
    execution.bti (if duplicates rt rt2 then [1197] else []) s ready off encoding configured
  refine vectorPairLoadDecode_noME word s off decoded mode rn rt rt2 imm opc dispatch cfg
    (execution.bti [] s ready off encoding configured) bti fp
    (execution.stack s after mode rn ready off encoding configured same)
    (execution.loadMemory s ready off encoding configured mode rn rt rt2 imm opc backing)

private theorem pairVectorStore_branch_noME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit}
    (execution : SimdPairBranchScope context loadBacking storeBacking)
    (dispatch : BtiStep.DecodeEq encode model form.seeIndex []) (x : F) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (programRun : ∀ t, MemStep.MemReady t →
      model x t = (match pairSize opc with
        | none => .raise (fun _ => .Error_Undefined ())
        | some size => strVectorPairProg mode size rn (pairRegister rt) (pairRegister rt2)
            (pairOffset size imm) : Prog).run t)
    (backing : storeBacking form s mode rn rt imm opc) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine vectorPairStoreDecode_noME dispatch x s ready off mode rn rt rt2 imm opc programRun
    (execution.bti [] s ready off encoding configured)
    (execution.fp [] s ready off encoding configured)
    (execution.stack s _ mode rn ready off encoding configured rfl)
    (execution.storeMemory s ready off encoding configured mode rn rt rt2 imm opc backing)

/-- The SIMD pair rows reuse the exact paired memory and exception outcomes. -/
theorem simdPairForms_noModelError
    (execution : SimdPairBranchScope context loadBacking storeBacking) :
    ∀ row ∈ simdPairBranchForms execution, row.NoModelError := by
  unfold simdPairBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact pairVectorLoad_branch_noME (real := real) execution (LdpPost.encode x) s ready off latch
        cfg
        .postIndexed x.rn x.rt x.rt2 x.imm x.opc (LdpPost.decode_eq _ real x _ s ready rfl)
            backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact pairVectorLoad_branch_noME (real := real) execution (LdpOffset.encode x) s ready off latch
        cfg
        .offset x.rn x.rt x.rt2 x.imm x.opc (LdpOffset.decode_eq _ real x _ s ready rfl) backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact pairVectorStore_branch_noME (real := real) execution StpPost.decode_eq x s ready off latch
        cfg
        .postIndexed x.rn x.rt x.rt2 x.imm x.opc (StpPost.program_run x) backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact pairVectorStore_branch_noME (real := real) execution StpPre.decode_eq x s ready off latch
        cfg
        .preIndexed x.rn x.rt x.rt2 x.imm x.opc (StpPre.program_run x) backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact pairVectorStore_branch_noME (real := real) execution StpOffset.decode_eq x s ready off
        latch cfg
        .offset x.rn x.rt x.rt2 x.imm x.opc (StpOffset.program_run x) backing) ?_
  intro row present
  exact (List.not_mem_nil present).elim

end IsaWitness.Std.UserView.Decode
end
