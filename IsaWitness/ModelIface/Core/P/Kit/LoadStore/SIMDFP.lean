/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFP.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFP.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.P.Kit.SimdVectorStore

@[expose] public noncomputable section

/-! Shared SIMD/FP transfer register effects and the statistical profiling tail. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

theorem speSIMDFP_frames : speFp.Frames speSIMDFP := by
  intro r
  simp [speFp, Footprint.restore, Loc.copy, speSIMDFP, speGPR, Register.SPESampleClass,
    Register.SPESampleSubclass, Register.SPESampleSubclassValid, Regs.ref_BitVec_2,
    Regs.ref_BitVec_8, Regs.ref_Bool, regmap_set_self]


theorem speSIMDFPTail_run (s : State) :
    (do
      let active ← readReg Register.SPESampleInFlight
      if active then SPESampleSIMDFPLoadStore () else
          pure () : SailM Unit) s = speSIMDFPTail.run s := by
  simp only [speSIMDFPTail, Prog.run_test]
  cases h : Register.SPESampleInFlight.get s.regs <;>
    change s.regs.bank_Bool Bank_Bool.SPESampleInFlight = _ at h
  · simp [bind, EStateM.bind, PreSail.readReg_apply, h, pure, EStateM.pure, Prog.run_done]
  · simp [bind, EStateM.bind, PreSail.readReg_apply, h, Prog.run_setRegs, Prog.run_done,
      SPESampleSIMDFPLoadStore, PreSail.writeReg_apply, speSIMDFP, speGPR,
          Register.SPESampleSubclass,
      Regs.ref_BitVec_8, regmap_set_self]

namespace VectorTransferSize

theorem width (size : VectorTransferSize) : SimdReg.Width size.bits := by
  unfold SimdReg.Width
  cases size <;> decide

theorem bytes_model (size : VectorTransferSize) : dbytes size.bits = size.bytes := by
  cases size <;> decide

end VectorTransferSize

theorem vectorBase_runWith (rn : BitVec 5) (m : BitVec 64 → SailM Unit) (k : BitVec 64 → Prog)
    (s : State) (ready : MemReady s)
    (tail : ∀ (a : BitVec 64) (t : State), t.regs = s.regs → m a t = (k a).run t) :
    (vectorBaseModel rn >>= m) s = (baseProg rn k).run s := by
  by_cases sp : rn.toNat = 31
  · simp only [vectorBaseModel, baseProg, sp, ↓reduceIte, bind_assoc]
    refine spCheckProg_run _ _ s ready.el0 ready.noAArch32Above ready.aa64el0 ?_
    rw [Prog.run_peek]
    have same : (spCheckState s).regs = s.regs := by simp [spCheckState, skipState_regs, bump_regs]
    refine (bind_okS (IsaWitness.Std.Regs.sp_read_el0 _ (by rw [same]; exact ready.el0))).trans ?_
    exact tail _ _ same
  · simp only [vectorBaseModel, baseProg, sp, ↓reduceIte, Prog.run_peek]
    refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec rn.toNat s rn.isLt)).trans ?_
    simpa only [rd64, sp, ↓reduceIte] using tail (s.regs.gpr[rn.toNat]?.getD 0) s rfl

theorem vectorBase_run (rn : BitVec 5) (m : BitVec 64 → SailM Unit) (k : BitVec 64 → Prog)
    (s : State) (ready : MemReady s)
    (tail : ∀ (a : BitVec 64) (t : State), m a t = (k a).run t) :
    (vectorBaseModel rn >>= m) s = (baseProg rn k).run s :=
  vectorBase_runWith rn m k s ready (fun a t _ => tail a t)

def storeVector (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) : Prog :=
  storeVectorThen size rt address acc speSIMDFPTail

theorem storeVector_run (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) (s : State) :
    (do
      let value ← V_read rt.val size.bits
      Mem_set address size.bytes acc value
      let active ← readReg Register.SPESampleInFlight
      if active then SPESampleSIMDFPLoadStore () else pure () : SailM Unit) s =
      (storeVector size rt address acc).run s := by
  unfold storeVector storeVectorThen
  rw [Prog.run_peek]
  refine (bind_okS (SimdReg.readV_run rt size.bits size.width s)).trans ?_
  rw [Prog.run_call]
  cases output : Mem_set address size.bytes acc (SimdReg.readV rt size.bits s.regs) s with
  | error e t => simp only [Bind.bind, EStateM.bind, Call.run, Mem.Call.run, output]
  | ok a t =>
    cases a
    simp only [Bind.bind, EStateM.bind, Call.run, Mem.Call.run, output]
    exact speSIMDFPTail_run t

theorem vectorMemoryBase_run (size : VectorTransferSize) (first second : Nat) (load : MemOp)
    (rn : BitVec 5) (tagchecked : Bool) (adjust : AccessDescriptor → AccessDescriptor)
    (m : AccessDescriptor → BitVec 64 → SailM Unit) (k : AccessDescriptor → BitVec 64 → Prog)
    (s : State) (ready : MemReady s)
    (tail : ∀ acc addr t, t.regs = s.regs → m acc addr t = (k acc addr).run t) :
    vectorMemoryBaseModel size first second load rn tagchecked adjust m s =
      (vectorMemoryBaseProg first second load rn tagchecked adjust k).run s := by
  generalize h1 : bumpState first s = t1
  generalize h2 : bumpState second t1 = t2
  have reg1 : t1.regs = s.regs := by rw [← h1, bump_regs]
  have reg2 : t2.regs = s.regs := by rw [← h2, bump_regs, reg1]
  have r2 : MemReady t2 := by
    constructor <;> rw [reg2]
    · exact ready.el0
    · exact ready.nRW
    · exact ready.noAArch32Above
    · exact ready.aa64el0
    · exact ready.securityEncoding
    · exact ready.implementationParameters
  have dr1 : undefined_bitvector_at (nextLabel first s) 64 t1 = .ok
      (oracleChoiceSource.chooseAt (.bitvector 64) (nextLabel first s) t1.choiceState) t1 := rfl
  have dr2 : undefined_bitvector_at (nextLabel second t1) (Sail.Int.toNatChecked (size.bits : Int))
      t2 = .ok
      (oracleChoiceSource.chooseAt (.bitvector (Sail.Int.toNatChecked (size.bits : Int)))
        (nextLabel second t1) t2.choiceState) t2 := rfl
  have descriptor := asimdDescriptorModel_run load false tagchecked adjust t2 r2
  simp only [vectorMemoryBaseModel, vectorMemoryBaseProg, Prog.run_bump, accASIMDProg_run,
    Bind.bind, EStateM.bind, occLabel_run, h1, h2, dr1, dr2, descriptor]
  let out := skipState (accVectorSites t2.regs) (bumpState 769 t2)
  have regsOut : out.regs = s.regs := by simp [out, skipState_regs, bump_regs, reg2]
  have outReady : MemReady out := by
    constructor <;> rw [regsOut]
    · exact ready.el0
    · exact ready.nRW
    · exact ready.noAArch32Above
    · exact ready.aa64el0
    · exact ready.securityEncoding
    · exact ready.implementationParameters
  exact vectorBase_runWith rn _ _ out outReady (fun addr t agree =>
      tail _ addr t (agree.trans regsOut))

theorem vectorImmediatePrefix_run (size : VectorTransferSize) (first second : Nat) (load : MemOp)
    (rn : BitVec 5) (tagchecked : Bool)
    (m : AccessDescriptor → BitVec 64 → SailM Unit) (k : AccessDescriptor → BitVec 64 → Prog)
    (s : State) (ready : MemReady s)
    (tail : ∀ acc addr t, t.regs = s.regs → m acc addr t = (k acc addr).run t) :
    vectorImmediatePrefixModel size first second load rn tagchecked m s =
      (vectorImmediatePrefix first second load rn tagchecked k).run s := by
  rw [vectorImmediatePrefix, ← checkFpen_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold vectorImmediatePrefixModel CheckFPEnabled64
  cases h : AArch64_CheckFPEnabled () s with
  | error err t => simp only [Bind.bind, EStateM.bind, h]
  | ok value t =>
    cases value
    have same := checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 h
    have ht : MemReady t := by
      constructor <;> rw [same]
      · exact ready.el0
      · exact ready.nRW
      · exact ready.noAArch32Above
      · exact ready.aa64el0
      · exact ready.securityEncoding
      · exact ready.implementationParameters
    simp only [Bind.bind, EStateM.bind, h]
    exact vectorMemoryBase_run size first second load rn tagchecked id m k t ht
      (fun acc addr u agree => tail acc addr u (agree.trans same))

theorem vectorUnsignedPrefix_runWith (size : VectorTransferSize) (load : MemOp) (rn : BitVec 5)
    (m : AccessDescriptor → BitVec 64 → SailM Unit) (k : AccessDescriptor → BitVec 64 → Prog)
    (s : State) (ready : MemReady s)
    (tail : ∀ acc addr t, t.regs = s.regs → m acc addr t = (k acc addr).run t) :
    vectorUnsignedPrefixModel size load rn m s = (vectorUnsignedPrefix load rn k).run s :=
  vectorImmediatePrefix_run size 4460 4461 load rn (rn.toNat != 31) m k s ready tail

theorem vectorUnsignedPrefix_run (size : VectorTransferSize) (load : MemOp) (rn : BitVec 5)
    (m : AccessDescriptor → BitVec 64 → SailM Unit) (k : AccessDescriptor → BitVec 64 → Prog)
    (s : State) (ready : MemReady s)
    (tail : ∀ acc addr t, m acc addr t = (k acc addr).run t) :
    (vectorUnsignedPrefixModel size load rn m) s = (vectorUnsignedPrefix load rn k).run s :=
  vectorUnsignedPrefix_runWith size load rn m k s ready (fun acc addr t _ => tail acc addr t)

def strVectorUProg (size : VectorTransferSize) (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64) :
    Prog :=
  vectorUnsignedPrefix .MemOp_STORE rn (fun acc base => storeVector size rt (base + offset) acc)

theorem strVectorU_run (size : VectorTransferSize) (rn : BitVec 5) (rt : Fin 32) (offset : BitVec
    64)
    (s : State) (ready : MemReady s) :
    execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx size.bits .MemOp_STORE
      rn.toNat false offset false rt.val (rn.toNat != 31) false s =
      (strVectorUProg size rn rt offset).run s := by
  rw [strVectorUProg, ← vectorUnsignedPrefix_run size .MemOp_STORE rn
    (fun acc base => do
      let value ← V_read rt.val size.bits
      Mem_set (base + offset) size.bytes acc value
      let active ← readReg Register.SPESampleInFlight
      if active then SPESampleSIMDFPLoadStore () else pure ()) _
    s ready (fun acc base t => storeVector_run size rt (base + offset) acc t)]
  cases size <;>
    simp (config := {decide := true}) only [vectorUnsignedPrefixModel, vectorImmediatePrefixModel,
        vectorMemoryBaseModel, createAccDescASIMD_eq, id,
      execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx,
      VectorTransferSize.bits, VectorTransferSize.bytes, VectorTransferSize.scale, Nat.reducePow,
      Nat.reduceMul, vectorBaseModel, beq_iff_eq, bind_assoc, pure_bind, map_eq_pure_bind,
      ArmFull.assert, PreSail.assert, Sail.BitVec.castWidth_eq, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] <;> rfl



end IsaWitness.Std.LdstKit
