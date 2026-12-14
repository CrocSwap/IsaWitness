/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.Model.Add2
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.RangeTransfer
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreRegKit
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpBaseKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel
public import IsaWitness.Forms.SimdFpImmediate.Data
public import IsaWitness.Forms.SimdFpRegister.Data

/-!
# `IsaWitness.ModelIface.Decode.FormsStep.SimdFpImmRegKernel` (D934 / D969)

Mechanically ported from v10 `IsaWitness/Std/Kit/LoadStore/SIMDFPRegister.lean` &
`SIMDFPImmediate.lean`: shared execution lowering lemmas for `SimdFpRegister` and
`SimdFpImmediate`.
-/

@[expose] public noncomputable section
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.MemStep
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit (readV_run)
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreRegKit (extendReg_run)
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpBaseKernel
  (VTS VPA vts_width sameMemReady execCfg_of_memReady read_ok_execConfig
   vectorSet_ok_execConfig speSIMDFPTail_run_impl vectorBaseModel vectorMemoryBaseModel
   vectorImmediatePrefixModel vectorImmediatePrefix_run storeVector_run loadVectorModel
   loadVector_runWith)
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel
  (bumpsState_regs run_bumps)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdFpImmRegKernel

variable
  [hGPR : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [hSP0 : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [hSP1 : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]
  [hEC : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [hAl : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [hBE : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [hSg : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [hWbD : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [hWb : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [hAEL0 : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [hMS : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [hSF1 : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Add1.Facts]
  [hSeq : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts]
  [hSPF : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts]
  [hAD0 : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]
  [hAD1 : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Add1.Facts]
  [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
  [hSVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
  [hRO0 : IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0]
  [hRO1 : IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1]
  [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [hBTI : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [hRun0 : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [hRun1 : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]
  [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
  [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
  [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]

abbrev VIM := IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode

private theorem bind_okS {α β : Type} {m : ArmFull.SailM α} {f : α → ArmFull.SailM β}
    {s s' : State} {a : α} (h : m s = .ok a s') : (m >>= f) s = f a s' := by
  simp only [Bind.bind, EStateM.bind, h]

/-! ### 1. Register offset (`SimdFpRegister`) -/

theorem registerShift_bound (size : VTS) (scaled : Bool) :
    IsaWitness.Forms.Impl.LdstKit.registerShift size scaled ≤ 4 := by
  cases scaled <;> cases size <;> decide

def registerVectorModel (size : VTS) (load : Bool) (rn rm : BitVec 5) (rt : Fin 32)
    (ext : Model.ExtendType) (scaled : Bool) : ArmFull.SailM Unit := do
  let offset ← ArmFull.Functions.ExtendReg rm.toNat ext
    (IsaWitness.Forms.Impl.LdstKit.registerShift size scaled) 64
  vectorImmediatePrefixModel size 4578 4579 (IsaWitness.Forms.Impl.LdstKit.registerMemOp load)
    rn true (fun acc base =>
      if load then loadVectorModel size rt (base + offset) acc
      else do
        let value ← ArmFull.Functions.V_read rt.val size.bits
        ArmFull.Functions.Mem_set (base + offset) size.bytes acc value
        let active ← Sail.ConcurrencyInterfaceV1.PreSail.readReg Model.Register.SPESampleInFlight
        if active then ArmFull.Functions.SPESampleSIMDFPLoadStore () else pure ())

private theorem registerVector_exact (size : VTS) (load : Bool) (rn rm : BitVec 5) (rt : Fin 32)
    (ext : Model.ExtendType) (scaled : Bool) :
    ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_register size.bits ext rm.toNat
      (IsaWitness.Forms.Impl.LdstKit.registerMemOp load) rn.toNat false false
      (IsaWitness.Forms.Impl.LdstKit.registerShift size scaled) rt.val true false =
      registerVectorModel size load rn rm rt ext scaled := by
  cases load <;> cases size <;>
    simp (config := {decide := true}) only [
      ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_register,
      IsaWitness.Forms.Impl.LdstKit.registerMemOp, registerVectorModel,
      vectorImmediatePrefixModel, vectorMemoryBaseModel, id, vectorBaseModel, loadVectorModel,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale, Nat.reducePow, Nat.reduceMul,
      map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq, beq_iff_eq,
      ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert, Bool.true_eq, Bool.false_eq_true,
      Bool.not_false, ↓reduceIte] <;> rfl

theorem registerVector_run (size : VTS) (load : Bool) (rn rm : BitVec 5) (rt : Fin 32)
    (ext : Model.ExtendType) (scaled : Bool) (s : State) (ready : MemReady s) :
    ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_register size.bits ext rm.toNat
      (IsaWitness.Forms.Impl.LdstKit.registerMemOp load) rn.toNat false false
      (IsaWitness.Forms.Impl.LdstKit.registerShift size scaled) rt.val true false s =
      (IsaWitness.Forms.Impl.LdstKit.registerVectorProg size load rn rm rt ext scaled).run s := by
  rw [registerVector_exact, IsaWitness.Forms.Impl.LdstKit.registerVectorProg, hRun1.run_peek]
  have hbp : ∀ k, (IsaWitness.Forms.Impl.BtiStep.bumps
      IsaWitness.Forms.Impl.Forms.AddSubExtend.extendSites k).run s =
      k.run (BtiStep.bumpsState IsaWitness.Forms.Impl.Forms.AddSubExtend.extendSites s) :=
    fun k => run_bumps _ k s
  rw [hbp]
  unfold registerVectorModel
  have read : ArmFull.Functions.X_read rm.toNat 64 s =
      .ok (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rm s.regs) s :=
    hGPR.x_read64_total_spec _ s rm.isLt
  have extend := extendReg_run 64 ext
    (IsaWitness.Forms.Impl.LdstKit.registerShift size scaled) rm _ s (by decide)
    (registerShift_bound size scaled) read
  rw [bind_okS extend]
  let t := BtiStep.bumpsState IsaWitness.Forms.Impl.Forms.AddSubExtend.extendSites s
  have same : t.regs = s.regs := bumpsState_regs _ _
  apply vectorImmediatePrefix_run size _ _ _ _ _ _ _ t (sameMemReady ready same)
  intro acc base u agree
  cases load with
  | false => exact storeVector_run size rt _ acc u
  | true =>
    apply loadVector_runWith
    intro v out h
    have cfg : ReadyBtiStep.ExecutionConfig u.regs := by
      rw [agree, same]
      exact execCfg_of_memReady ready
    exact read_ok_execConfig _ _ _ u v out h cfg

/-! ### 2. Signed immediate + writeback (`SimdFpImmediate`) -/

def vectorPairExitModel (mode : VPA) (rn : BitVec 5) (address : BitVec 64) :
    ArmFull.SailM Unit :=
  (if mode.writeback then
    if rn.toNat = 31 then ArmFull.Functions.SP_set address
    else ArmFull.Functions.X_set rn.toNat 64 address
  else pure ()) >>= fun _ => do
    let active ← Sail.ConcurrencyInterfaceV1.PreSail.readReg Model.Register.SPESampleInFlight
    if active then ArmFull.Functions.SPESampleSIMDFPLoadStore () else pure ()

theorem vectorPairExit_run (mode : VPA) (rn : BitVec 5) (address : BitVec 64)
    (s : State) (ready : mode.writeback = true → s.regs.PSTATE.EL = 0#2) :
    vectorPairExitModel mode rn address s =
      (IsaWitness.Forms.Impl.LdstKit.vectorPairExit mode rn address).run s := by
  unfold vectorPairExitModel IsaWitness.Forms.Impl.LdstKit.vectorPairExit
  cases wb : mode.writeback
  · simp only [wb, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact speSIMDFPTail_run_impl s
  · by_cases sp : rn.toNat = 31
    · simp only [wb, Bool.true_eq, sp, ↓reduceIte, IsaWitness.Forms.Impl.LdstKit.setSP,
        hRun1.run_setRegs]
      refine (bind_okS (hSP1.sp_set_el0 address s (ready wb))).trans ?_
      exact speSIMDFPTail_run_impl _
    · simp only [wb, Bool.true_eq, sp, ↓reduceIte, IsaWitness.Forms.Impl.LdstKit.setX,
        hRun1.run_setRegs]
      refine (bind_okS (hGPR.x_write64_total_spec rn.toNat address s rn.isLt)).trans ?_
      rw [speSIMDFPTail_run_impl]
      congr 1
      simp [IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64, sp]

def storeVectorThenModel (size : VTS) (rt : Fin 32) (address : BitVec 64)
    (acc : Model.AccessDescriptor) (m : ArmFull.SailM Unit) : ArmFull.SailM Unit := do
  let value ← ArmFull.Functions.V_read rt.val size.bits
  ArmFull.Functions.Mem_set address size.bytes acc value
  m

theorem storeVectorThen_run (size : VTS) (rt : Fin 32) (address : BitVec 64)
    (acc : Model.AccessDescriptor) (s : State) (m : ArmFull.SailM Unit) (k : Prog)
    (tail : ∀ t, ArmFull.Functions.Mem_set address size.bytes acc
      (SimdReg.readV rt size.bits s.regs) s = .ok () t → m t = k.run t) :
    storeVectorThenModel size rt address acc m s =
      (IsaWitness.Forms.Impl.LdstKit.storeVectorThen size rt address acc k).run s := by
  simp only [storeVectorThenModel, IsaWitness.Forms.Impl.LdstKit.storeVectorThen,
    hRun1.run_peek, hRun1.run_call, Call.run, Mem.Call.run, Bind.bind, EStateM.bind,
    readV_run rt size.bits (vts_width size) s]
  have hrv : IsaWitness.Forms.Impl.SimdReg.readV rt size.bits s.regs =
      SimdReg.readV rt size.bits s.regs := rfl
  rw [hrv]
  cases written : ArmFull.Functions.Mem_set address size.bytes acc
      (SimdReg.readV rt size.bits s.regs) s with
  | error e t => simp only [written]
  | ok v t =>
    cases v
    simpa only [written] using tail t written

def loadVectorThenModel (size : VTS) (rt : Fin 32) (address : BitVec 64)
    (acc : Model.AccessDescriptor) (m : ArmFull.SailM Unit) : ArmFull.SailM Unit := do
  let value ← ArmFull.Functions.Mem_read address size.bytes acc
  ArmFull.Functions.V_set rt.val size.bits value
  m

theorem loadVectorThen_run (size : VTS) (rt : Fin 32) (address : BitVec 64)
    (acc : Model.AccessDescriptor) (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs)
    (m : ArmFull.SailM Unit) (k : Prog)
    (tail : ∀ t, ReadyBtiStep.ExecutionConfig t.regs → m t = k.run t) :
    loadVectorThenModel size rt address acc m s =
      (IsaWitness.Forms.Impl.LdstKit.loadVectorThen size rt address acc k).run s := by
  rw [IsaWitness.Forms.Impl.LdstKit.loadVectorThen, hRun1.run_call]
  unfold loadVectorThenModel
  cases read : ArmFull.Functions.Mem_read address size.bytes acc s with
  | error err t => simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, read]
  | ok v t =>
    have kept := read_ok_execConfig address size.bytes acc s v t read ready
    simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, read]
    have htp : (IsaWitness.Forms.Impl.Prog.thenProg
        (IsaWitness.Forms.Impl.SimdReg.writeV rt fun _ => v) k).run t =
        (Prog.thenProg (SimdReg.writeV rt fun _ => v) k).run t := rfl
    rw [htp, hSeq.thenProg_run]
    simp only [Bind.bind, EStateM.bind]
    rw [← hSVS.writeV_run (n := size.bytes * 8) rt (vts_width size) (fun _ => v) t kept]
    cases write : ArmFull.Functions.V_set rt.val size.bits v t with
    | error err out => simp only [write]
    | ok done out =>
      cases done
      simpa only [write] using tail out (vectorSet_ok_execConfig rt (vts_width size) v t out
        write kept)

def frozenSignedVector (mode : VIM) (size : VTS) (load : Bool) (rn : BitVec 5) (rt : Fin 32)
    (offset : BitVec 64) : ArmFull.SailM Unit :=
  match mode with
  | .unscaled =>
      ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal
        size.bits (if load then .MemOp_LOAD else .MemOp_STORE) rn.toNat false offset false rt.val
        (mode.tag rn) false
  | .postIndexed =>
      ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx
        size.bits (if load then .MemOp_LOAD else .MemOp_STORE) rn.toNat false offset true rt.val
        (mode.tag rn) true
  | .preIndexed =>
      ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx
        size.bits (if load then .MemOp_LOAD else .MemOp_STORE) rn.toNat false offset false rt.val
        (mode.tag rn) true

def signedVectorModel (mode : VIM) (size : VTS) (load : Bool) (rn : BitVec 5) (rt : Fin 32)
    (offset : BitVec 64) : ArmFull.SailM Unit :=
  vectorImmediatePrefixModel size mode.first mode.second
    (if load then .MemOp_LOAD else .MemOp_STORE) rn (mode.tag rn) (fun acc base =>
      if load then
        loadVectorThenModel size rt (mode.addressing.accessAddress base offset) acc
          (vectorPairExitModel mode.addressing rn (base + offset))
      else
        storeVectorThenModel size rt (mode.addressing.accessAddress base offset) acc
          (vectorPairExitModel mode.addressing rn (base + offset)))

private theorem frozenSignedVector_unscaled_eq (size : VTS) (load : Bool) (rn : BitVec 5)
    (rt : Fin 32) (offset : BitVec 64) :
    frozenSignedVector .unscaled size load rn rt offset =
      signedVectorModel .unscaled size load rn rt offset := by
  cases load <;> cases size <;>
    simp (config := {decide := true}) only [frozenSignedVector, signedVectorModel,
      vectorImmediatePrefixModel, vectorMemoryBaseModel, id, vectorBaseModel,
      vectorPairExitModel, loadVectorThenModel, storeVectorThenModel,
      IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.addressing,
      IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.first,
      IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.second,
      IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.tag,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.postIndex,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.writeback,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.accessAddress,
      ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale,
      ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert, map_eq_pure_bind, bind_assoc,
      pure_bind, bind_pure, Sail.BitVec.castWidth_eq, Nat.reducePow, Nat.reduceMul, beq_iff_eq,
      Bool.true_eq, Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.true_or,
      Bool.false_or, ↓reduceIte] <;> rfl

private theorem frozenSignedVector_pre_eq (size : VTS) (load : Bool) (rn : BitVec 5)
    (rt : Fin 32) (offset : BitVec 64) :
    frozenSignedVector .preIndexed size load rn rt offset =
      signedVectorModel .preIndexed size load rn rt offset := by
  cases load <;> cases size <;>
    simp (config := {decide := true}) only [frozenSignedVector, signedVectorModel,
      vectorImmediatePrefixModel, vectorMemoryBaseModel, id, vectorBaseModel,
      vectorPairExitModel, loadVectorThenModel, storeVectorThenModel,
      IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.addressing,
      IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.first,
      IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.second,
      IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.tag,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.postIndex,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.writeback,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.accessAddress,
      ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale,
      ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert, map_eq_pure_bind, bind_assoc,
      pure_bind, bind_pure, Sail.BitVec.castWidth_eq, Nat.reducePow, Nat.reduceMul, beq_iff_eq,
      Bool.true_eq, Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.true_or,
      Bool.false_or, ↓reduceIte] <;> rfl

private theorem frozenSignedVector_post_eq (size : VTS) (load : Bool) (rn : BitVec 5)
    (rt : Fin 32) (offset : BitVec 64) :
    frozenSignedVector .postIndexed size load rn rt offset =
      signedVectorModel .postIndexed size load rn rt offset := by
  cases load <;> cases size <;>
    simp (config := {decide := true}) only [frozenSignedVector, signedVectorModel,
      vectorImmediatePrefixModel, vectorMemoryBaseModel, id, vectorBaseModel,
      vectorPairExitModel, loadVectorThenModel, storeVectorThenModel,
      IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.addressing,
      IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.first,
      IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.second,
      IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.tag,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.postIndex,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.writeback,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.accessAddress,
      ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale,
      ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert, map_eq_pure_bind, bind_assoc,
      pure_bind, bind_pure, Sail.BitVec.castWidth_eq, Nat.reducePow, Nat.reduceMul, beq_iff_eq,
      Bool.true_eq, Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.true_or,
      Bool.false_or, ↓reduceIte] <;> rfl

theorem signedVector_run (mode : VIM) (size : VTS) (load : Bool) (rn : BitVec 5) (rt : Fin 32)
    (offset : BitVec 64) (s : State) (ready : MemReady s) :
    frozenSignedVector mode size load rn rt offset s =
      (IsaWitness.Forms.Impl.LdstKit.signedVectorProg mode size load rn rt offset).run s := by
  have heq : frozenSignedVector mode size load rn rt offset =
      signedVectorModel mode size load rn rt offset := by
    cases mode
    · exact frozenSignedVector_unscaled_eq size load rn rt offset
    · exact frozenSignedVector_pre_eq size load rn rt offset
    · exact frozenSignedVector_post_eq size load rn rt offset
  rw [heq]
  apply vectorImmediatePrefix_run size _ _ _ _ _ _ _ s ready
  intro acc base t same
  cases load with
  | false =>
    apply storeVectorThen_run
    intro out h
    exact vectorPairExit_run mode.addressing rn (base + offset) out (fun _ =>
      hSPF.store_ok_el0 _ _ _ _ t out h (same ▸ ready.el0))
  | true =>
    apply loadVectorThen_run
    · rw [same]
      exact execCfg_of_memReady ready
    · exact fun u r => vectorPairExit_run mode.addressing rn (base + offset) u (fun _ => r.el0)

end IsaWitness.ModelIface.Decode.FormsStep.SimdFpImmRegKernel
