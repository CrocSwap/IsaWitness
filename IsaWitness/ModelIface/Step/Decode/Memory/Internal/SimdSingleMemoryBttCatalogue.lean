/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Defs.FpBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdSignedMemoryBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdRegisterMemoryBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdUnsignedMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdFpRegisterNoME
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SimdAccess IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)
open IsaWitness.Std.Forms.SimdFpRegister (optionInvalid)
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {context : State → Prop}
    {signedBacking : Form → State → VectorImmediateMode → Bool → BitVec 5 → BitVec 64 → Option VectorTransferSize → Prop}
    {registerBacking : Form → State → Bool → BitVec 5 → BitVec 5 → BitVec 3 → BitVec 1 → Option VectorTransferSize → Prop}
    {readBacking storeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}

open Forms.SimdFpImmediate in
private theorem signedVector_branch_btt {F real : Type} [SailReal real] {form : Form} {encode : F → BitVec 32}
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (mode : VectorImmediateMode) (load : Bool) (rn rt : BitVec 5) (imm : BitVec 9)
    (size : Option VectorTransferSize) (x : F) (s : State) (ready : UserReady form s)
        (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (configured : context s)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => immediateModel mode load rt rn imm size)
        (loadDecodeState form [] s))
    (backing : signedBacking form s mode load rn (sign_extend imm 64) size) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  signedVector_decode_btt mode load rn rt imm size x s ready step dispatch
    (execution.fp [] s ready step.off encoding configured)
    (execution.bti [] s ready step.off encoding configured)
    (execution.signedStack s mode rn ready step.off encoding configured)
    (execution.signedMemory mode load rn rt (sign_extend imm 64) size s ready step.off encoding configured backing)

open Forms.SimdFpImmediate Forms.SimdFpImmediate.LdrPost in
theorem ldrPostVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : signedBacking form s .postIndexed true x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  signedVector_branch_btt execution .postIndexed true x.rn x.rt x.imm _ x s ready step encoding configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpImmediate Forms.SimdFpImmediate.LdrPre in
theorem ldrPreVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : signedBacking form s .preIndexed true x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  signedVector_branch_btt execution .preIndexed true x.rn x.rt x.imm _ x s ready step encoding configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpImmediate Forms.SimdFpImmediate.StrPost in
theorem strPostVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : signedBacking form s .postIndexed false x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  signedVector_branch_btt execution .postIndexed false x.rn x.rt x.imm _ x s ready step encoding configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpImmediate Forms.SimdFpImmediate.StrPre in
theorem strPreVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : signedBacking form s .preIndexed false x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  signedVector_branch_btt execution .preIndexed false x.rn x.rt x.imm _ x s ready step encoding configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpImmediate Forms.SimdFpImmediate.Ldur in
theorem ldurVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : signedBacking form s .unscaled true x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  signedVector_branch_btt execution .unscaled true x.rn x.rt x.imm _ x s ready step encoding configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpImmediate Forms.SimdFpImmediate.Stur in
theorem sturVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : signedBacking form s .unscaled false x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  signedVector_branch_btt execution .unscaled false x.rn x.rt x.imm _ x s ready step encoding configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpRegister in
private theorem registerVector_branch_btt {F real : Type} [SailReal real] {form : Form} {encode : F → BitVec 32}
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (load : Bool) (rn rm rt : BitVec 5) (options : BitVec 3) (scale : BitVec 1)
    (size : Option VectorTransferSize) (x : F) (s : State) (ready : UserReady form s)
        (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (configured : context s)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => registerModel load rn rm rt options scale size)
        (loadDecodeState form [] s))
    (backing : registerBacking form s load rn rm options scale size) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  registerVector_decode_btt load rn rm rt options scale size x s ready step dispatch
    (execution.fp Forms.AddSubExtend.extendSites s ready step.off encoding configured)
    (execution.bti [] s ready step.off encoding configured)
    (execution.registerStack s rn ready step.off encoding configured)
    (execution.registerMemory load rn rm rt options scale size s ready step.off encoding configured backing)

open Forms.SimdFpRegister Forms.SimdFpRegister.Ldr in
theorem ldrRegVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : registerBacking form s true x.rn x.rm x.optionBits x.scaleBit
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  registerVector_branch_btt execution true x.rn x.rm x.rt x.optionBits x.scaleBit _ x s ready step encoding configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpRegister Forms.SimdFpRegister.Str in
theorem strRegVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : registerBacking form s false x.rn x.rm x.optionBits x.scaleBit
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  registerVector_branch_btt execution false x.rn x.rm x.rt x.optionBits x.scaleBit _ x s ready step encoding configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpUnsigned in
theorem ldrVectorU_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking) (x : Ldr.Fields) (s : State)
    (ready : UserReady Ldr.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Ldr.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      readBacking before (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_LOAD (x.rn.toNat != 31) t)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Ldr.encode x)) s :=
  ldrVectorU_btt x s ready step (execution.fp [] s ready step.off encoding configured)
    (execution.bti [] s ready step.off encoding configured)
    (execution.unsignedStack s x.rn ready step.off encoding configured)
    (execution.readMemory x s ready step.off encoding configured backing)

open Forms.SimdFpUnsigned in
theorem strVectorU_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking) (x : Str.Fields) (s : State)
    (ready : UserReady Str.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Str.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      storeBacking before (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_STORE (x.rn.toNat != 31) t)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Str.encode x)) s :=
  strVectorU_btt x s ready step (execution.fp [] s ready step.off encoding configured)
    (execution.bti [] s ready step.off encoding configured)
    (execution.unsignedStack s x.rn ready step.off encoding configured)
    (execution.storeMemory x s ready step.off encoding configured backing)

/-- Selected SIMD/FP single-register memory forms with exact access and memory outcomes. -/
@[expose] def simdSingleMemoryBranchForms
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking) :
    List (BranchDecodeForm context) := [
  scopedBranchForm Forms.SimdFpRegister.Ldr.form Forms.SimdFpRegister.Ldr.encode
    (fun x s => registerBacking Forms.SimdFpRegister.Ldr.form s true x.rn x.rm x.optionBits x.scaleBit
      (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => ldrRegVector_branch_btt (real := real) execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpRegister.Str.form Forms.SimdFpRegister.Str.encode
    (fun x s => registerBacking Forms.SimdFpRegister.Str.form s false x.rn x.rm x.optionBits x.scaleBit
      (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => strRegVector_branch_btt (real := real) execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpUnsigned.Ldr.form Forms.SimdFpUnsigned.Ldr.encode
    (fun x s => ∀ size t address before, Forms.SimdFpUnsigned.transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Forms.SimdFpUnsigned.Ldr.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      readBacking before (address + Forms.SimdFpUnsigned.offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_LOAD (x.rn.toNat != 31) t))
    (fun real _ x s ready step latch cfg backing => ldrVectorU_branch_btt (real := real) execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpUnsigned.Str.form Forms.SimdFpUnsigned.Str.encode
    (fun x s => ∀ size t address before, Forms.SimdFpUnsigned.transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Forms.SimdFpUnsigned.Str.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      storeBacking before (address + Forms.SimdFpUnsigned.offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_STORE (x.rn.toNat != 31) t))
    (fun real _ x s ready step latch cfg backing => strVectorU_branch_btt (real := real) execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpImmediate.LdrPost.form Forms.SimdFpImmediate.LdrPost.encode
    (fun x s => signedBacking Forms.SimdFpImmediate.LdrPost.form s .postIndexed true x.rn
      (sign_extend x.imm 64) (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => ldrPostVector_branch_btt (real := real) execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpImmediate.LdrPre.form Forms.SimdFpImmediate.LdrPre.encode
    (fun x s => signedBacking Forms.SimdFpImmediate.LdrPre.form s .preIndexed true x.rn
      (sign_extend x.imm 64) (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => ldrPreVector_branch_btt (real := real) execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpImmediate.StrPost.form Forms.SimdFpImmediate.StrPost.encode
    (fun x s => signedBacking Forms.SimdFpImmediate.StrPost.form s .postIndexed false x.rn
      (sign_extend x.imm 64) (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => strPostVector_branch_btt (real := real) execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpImmediate.StrPre.form Forms.SimdFpImmediate.StrPre.encode
    (fun x s => signedBacking Forms.SimdFpImmediate.StrPre.form s .preIndexed false x.rn
      (sign_extend x.imm 64) (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => strPreVector_branch_btt (real := real) execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpImmediate.Ldur.form Forms.SimdFpImmediate.Ldur.encode
    (fun x s => signedBacking Forms.SimdFpImmediate.Ldur.form s .unscaled true x.rn
      (sign_extend x.imm 64) (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => ldurVector_branch_btt (real := real) execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpImmediate.Stur.form Forms.SimdFpImmediate.Stur.encode
    (fun x s => signedBacking Forms.SimdFpImmediate.Stur.form s .unscaled false x.rn
      (sign_extend x.imm 64) (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => sturVector_branch_btt (real := real) execution x s ready step latch cfg backing)
]

end IsaWitness.Std.UserView.Decode
end
