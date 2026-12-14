/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructure.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDStructureAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLoop.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructurePost.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.RangeTransfer
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDStructure
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr

/-! # `FormsStep` SIMD multiple-structure kit (D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess
open IsaWitness.Std.Regime IsaWitness.Std.LdstKit IsaWitness.Std.Forms.AddSubShift
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructure.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts
open IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultKit

variable
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructure.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

private theorem bind_okS {α β : Type} {m : SailM α} {f : α → SailM β} {s t : State} {a : α}
    (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp [bind, EStateM.bind, h]

theorem structureMemReady_restate {s t : State} (ready : MemReady s) (same : t.regs = s.regs) :
    MemReady t := by
  constructor <;> rw [same]
  · exact ready.el0
  · exact ready.nRW
  · exact ready.noAArch32Above
  · exact ready.aa64el0
  · exact ready.securityEncoding
  · exact ready.implementationParameters

theorem structureConfig (s : State) (ready : MemReady s) : ReadyBtiStep.ExecutionConfig s.regs :=
  ⟨ready.el0, ready.nRW, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩

theorem vectorBase_runWith (rn : BitVec 5) (m : BitVec 64 → SailM Unit) (k : BitVec 64 → Prog)
    (s : State) (ready : MemReady s)
    (tail : ∀ (a : BitVec 64) (t : State), t.regs = s.regs → m a t = (k a).run t) :
    (vectorBaseModel rn >>= m) s = (baseProg rn k).run s := by
  by_cases sp : rn.toNat = 31
  · simp only [vectorBaseModel, baseProg, sp, ↓reduceIte, bind_assoc]
    refine spCheckProg_run _ _ s ready.el0 ready.noAArch32Above ready.aa64el0 ?_
    rw [run_peek]
    have same : (spCheckState s).regs = s.regs := by simp [spCheckState, skipState_regs, bump_regs]
    refine (bind_okS (sp_read_el0 _ (by rw [same]; exact ready.el0))).trans ?_
    exact tail _ _ same
  · simp only [vectorBaseModel, baseProg, sp, ↓reduceIte, run_peek]
    refine (bind_okS (x_read64_total_spec rn.toNat s rn.isLt)).trans ?_
    simpa only [rd64, sp, ↓reduceIte] using tail (s.regs.gpr[rn.toNat]?.getD 0) s rfl

theorem structureAccess_run (load : Bool) (rn : BitVec 5) (tag : Bool)
    (m : AccessDescriptor → BitVec 64 → SailM Unit) (k : AccessDescriptor → BitVec 64 → Prog)
    (s : State) (ready : MemReady s)
    (next : ∀ acc base t, t.regs = s.regs → m acc base t = (k acc base).run t) :
    (do let acc ← CreateAccDescASIMD (structureOp load) false tag
        let base ← vectorBaseModel rn
        m acc base : SailM Unit) s =
      (accASIMDProg (structureOp load) false tag (fun acc => baseProg rn (k acc))).run s := by
  let out := skipState (accVectorSites s.regs) (bumpState 769 s)
  have same : out.regs = s.regs := by simp only [out, skipState_regs, bump_regs]
  simp only [bind, EStateM.bind, createAccDescASIMD_run _ _ _ s ready, accASIMDProg_run]
  change (vectorBaseModel rn >>= m _) out = (baseProg rn (k _)).run out
  exact vectorBase_runWith rn _ _ out (structureMemReady_restate ready same)
    (fun acc t ht => next _ acc t (ht.trans same))

private theorem writeBase_run (rn : BitVec 5) (address : BitVec 64)
    (s : State) (el0 : s.regs.PSTATE.EL = 0#2) :
    structureWriteBaseModel rn address s = (writeBaseProg rn address).run s := by
  by_cases sp : rn.toNat = 31
  · simp only [structureWriteBaseModel, writeBaseProg, sp, ↓reduceIte, setSP, run_setRegs,
      run_done]
    exact sp_set_el0 address s el0
  · simp only [structureWriteBaseModel, writeBaseProg, sp, ↓reduceIte, setX, run_setRegs,
      run_done]
    rw [x_write64_total_spec _ _ _ rn.isLt]
    simp only [writeX64, sp, ↓reduceIte]

private theorem post_run (rn rm : BitVec 5) (base stride : BitVec 64)
    (s : State) (el0 : s.regs.PSTATE.EL = 0#2) :
    structurePostUpdateModel rn rm base stride s = (postProg rn rm base stride).run s := by
  by_cases fixed : rm.toNat = 31
  · simp only [structurePostUpdateModel, postProg, fixed, ↓reduceIte, pure_bind]
    exact writeBase_run rn (base + stride) s el0
  · simp only [structurePostUpdateModel, postProg, fixed, ↓reduceIte, run_peek, rd64]
    refine (bind_okS (x_read64_total_spec _ s rm.isLt)).trans ?_
    simpa only [fixed, ↓reduceIte] using
      writeBase_run rn (base + s.regs.gpr[rm.toNat]?.getD 0) s el0

theorem structureExit_run (rn : BitVec 5) (writeback : Option (BitVec 5))
    (base stride : BitVec 64) (s : State)
    (el0 : writeback.isSome = true → s.regs.PSTATE.EL = 0#2) :
    structureExitModel rn writeback base stride s =
      (structureExitProg rn writeback base stride).run s := by
  have spe : structureSPEModel s = speSIMDFPTail.run s := speSIMDFPTail_run s
  cases writeback with
  | none =>
    rw [structureExitProg, ← spe]
    unfold structureExitModel
    cases h : structureSPEModel s <;> simp only [bind, EStateM.bind, h, pure, EStateM.pure]
  | some rm =>
    have hel := el0 rfl
    rw [structureExitProg, thenProg_run]
    change EStateM.bind structureSPEModel (fun _ => structurePostUpdateModel rn rm base stride) s =
      EStateM.bind speSIMDFPTail.run (fun _ => (postProg rn rm base stride).run) s
    simp only [EStateM.bind, spe]
    cases active : Register.SPESampleInFlight.get s.regs
    · simp only [speSIMDFPTail, run_test, active, Bool.false_eq_true, ↓reduceIte, run_done]
      exact post_run rn rm base stride s hel
    · simp only [speSIMDFPTail, run_test, active, ↓reduceIte, run_setRegs, run_done]
      have kept : ({s with regs := speSIMDFP s.regs} : State).regs.PSTATE.EL = 0#2 := hel
      exact post_run rn rm base stride _ kept

theorem structurePostExit_syntax (rn rm : BitVec 5) (base stride : BitVec 64) :
    (let update : SailM Unit := do
       let offset ← (if ((rm.toNat : Int) != 31) then X_read rm.toNat 64
         else pure stride : SailM (BitVec 64))
       if rn.toNat == 31 then SP_set (base + offset) else X_set rn.toNat 64 (base + offset)
     do
       let active ← readReg Register.SPESampleInFlight
       if active then do SPESampleSIMDFPLoadStore (); update else update) =
      structureExitModel rn (some rm) base stride := by
  have same : ((rm.toNat : Int) != 31) = decide (rm.toNat ≠ 31) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq]
    omega
  simp only [structureExitModel, structureSPEModel, structurePostUpdateModel,
    structureWriteBaseModel, same, beq_iff_eq, bind_assoc]
  congr 1
  funext active
  cases active <;> by_cases fixed : rm.toNat = 31 <;> simp [fixed]

private theorem storeStructureLane_run (sz : StructureSize) (e : Nat) (he : e < sz.elements)
    (rt : Fin 32) (addr : BitVec 64) (acc : AccessDescriptor) (m : BitVec sz.bits → SailM Unit)
    (k : Prog) (s : State) (next : ∀ v t, m v t = k.run t) :
    EStateM.bind (storeStructureLaneModel sz e rt.val addr acc) m s =
      (storeStructureLane sz e rt addr acc k).run s := by
  simp only [storeStructureLaneModel, storeStructureLane, run_peek, run_call,
    IsaWitness.Std.Call.run,
    Mem.Call.run, Bind.bind, EStateM.bind,
    SimdKit.readV_run rt sz.bits (StructureSize_valid sz),
    structureElemRead_model sz e he, Pure.pure, EStateM.pure]
  cases saved : Mem_set addr sz.lane.bytes acc
      (structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)) s with
  | error err t => simp only [saved]
  | ok _ t => simpa only [saved] using next (SimdReg.readV rt sz.bits s.regs) t

theorem storeStructureLane_run_el0 (sz : StructureSize) (e : Nat) (he : e < sz.elements)
    (rt : Fin 32) (addr : BitVec 64) (acc : AccessDescriptor) (m : BitVec sz.bits → SailM Unit)
    (k : Prog) (s : State) (el0 : s.regs.PSTATE.EL = 0#2)
    (next : ∀ v t, t.regs.PSTATE.EL = 0#2 → m v t = k.run t) :
    EStateM.bind (storeStructureLaneModel sz e rt.val addr acc) m s =
      (storeStructureLane sz e rt addr acc k).run s := by
  simp only [storeStructureLaneModel, storeStructureLane, run_peek, run_call,
    IsaWitness.Std.Call.run,
    Mem.Call.run, Bind.bind, EStateM.bind,
    SimdKit.readV_run rt sz.bits (StructureSize_valid sz),
    structureElemRead_model sz e he, Pure.pure, EStateM.pure]
  cases saved : Mem_set addr sz.lane.bytes acc
      (structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)) s with
  | error err t => simp only [saved]
  | ok _ t =>
    have ht := store_ok_el0 _ _ _ _ s t saved el0
    simpa only [saved] using next (SimdReg.readV rt sz.bits s.regs) t ht


def rotateRegister (r : Fin 32) (step : Nat) : Fin 32 :=
  ⟨(r.val + step) % 32, Nat.mod_lt _ (by decide)⟩

def cursorReg (rt : Int) : Fin 32 :=
  ⟨rt.toNat % 32, Nat.mod_lt _ (by decide)⟩

abbrev StructureCursor := BitVec 64 × Fin 32

def structureCursor {sz : StructureSize} (a : StructureCarry sz) : StructureCursor :=
  (a.1, cursorReg a.2.2)

def registerInRange (rt : Int) : Prop := 0 ≤ rt ∧ rt < 32

def elementProg (sz : StructureSize) (load : Bool) (base : BitVec 64) (acc : AccessDescriptor)
    (e : Nat) (a : StructureCursor) (k : StructureCursor → Prog) : Prog :=
  let next := k (BitVec.addInt a.1 sz.lane.bytes, rotateRegister a.2 1)
  if load then loadStructureLane sz e a.2 (base + a.1) acc next
  else storeStructureLane sz e a.2 (base + a.1) acc next

noncomputable def elementModel (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (e : Int) (a : StructureCarry sz) : SailM (StructureCarry sz) := do
  let new ← (if load then loadStructureLaneModel sz e a.2.2 (base + a.1) acc
    else storeStructureLaneModel sz e a.2.2 (base + a.1) acc : SailM (BitVec sz.bits))
  pure (BitVec.addInt a.1 sz.lane.bytes, new, fmod_int (a.2.2 + 1) 32)

abbrev TransferReady (load : Bool) (s : State) : Prop :=
  load = true → ReadyBtiStep.ExecutionConfig s.regs

abbrev CursorReady {sz : StructureSize} (load : Bool) (a : StructureCarry sz) (s : State) :=
  registerInRange a.2.2 ∧ TransferReady load s

def structureRegisters (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (count : Nat) (e : Nat) (a : StructureCursor)
    (k : StructureCursor → Prog) : Prog :=
  RangeTransfer.program count (fun _ => elementProg sz load base acc e) a k

noncomputable def structureRegistersModel (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (count : Nat) (e : Int) (a : StructureCarry sz) :
    SailM (StructureCarry sz) :=
  RangeTransfer.model count (fun _ => elementModel sz load base acc e) a

def resetStructureRegister {sz : StructureSize} (a : StructureCarry sz) (rt : Fin 32) :
    StructureCarry sz :=
  (a.1, a.2.1, rt.val)

def structureElements (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (registers : Nat) (rt : Fin 32) (offset : BitVec 64)
    (k : BitVec 64 → Prog) : Prog :=
  RangeTransfer.program sz.elements
    (fun e a rest =>
      structureRegisters sz load base acc registers e (a, rt) (fun cursor => rest cursor.1))
    offset k

noncomputable def structureElementsModel (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (registers : Nat) (rt : Fin 32) (a : StructureCarry sz) :
    SailM (StructureCarry sz) :=
  RangeTransfer.model sz.elements
    (fun e a =>
      structureRegistersModel sz load base acc registers e (resetStructureRegister a rt)) a

def structureTransfers (sz : StructureSize) (shape : StructureShape) (load : Bool)
    (base : BitVec 64) (acc : AccessDescriptor) (rt : Fin 32) (offset : BitVec 64)
    (k : BitVec 64 → Prog) : Prog :=
  RangeTransfer.program shape.repeats
    (fun r a rest =>
      structureElements sz load base acc shape.registers (rotateRegister rt r) a rest)
    offset k

def sourceIterationRegister (rt : Fin 32) (r : Int) : Fin 32 :=
  ⟨Sail.Int.toNatChecked ((rt.val : Int) + r) % 32, Nat.mod_lt _ (by decide)⟩

noncomputable def structureTransfersModel (sz : StructureSize) (shape : StructureShape)
    (load : Bool) (base : BitVec 64) (acc : AccessDescriptor) (rt : Fin 32)
    (a : StructureCarry sz) : SailM (StructureCarry sz) :=
  RangeTransfer.model shape.repeats
    (fun r a =>
      structureElementsModel sz load base acc shape.registers (sourceIterationRegister rt r) a) a

def structureProg (sz : StructureSize) (shape : StructureShape) (load : Bool)
    (rn : BitVec 5) (rt : Fin 32) : Prog :=
  checkAdvSimd <| BtiStep.bumps [4362, 4363, 4364] <|
    accASIMDProg (structureOp load) false (rn.toNat != 31) fun acc =>
      baseProg rn fun base =>
        structureTransfers sz shape load base acc rt 0#64 (fun _ => speSIMDFPTail)

def structurePostProg (sz : StructureSize) (shape : StructureShape)
    (rn rm : BitVec 5) (rt : Fin 32) : Prog :=
  structureBaseProg [4362, 4363, 4364] true rn true (fun acc base =>
    structureTransfers sz shape true base acc rt 0#64 (structureExitProg rn (some rm) base))

theorem cursorReg_value (rt : Int) (ok : registerInRange rt) :
    ((cursorReg rt).val : Int) = rt := by
  obtain ⟨lo, hi⟩ := ok
  change ((rt.toNat % 32 : Nat) : Int) = rt
  omega

private theorem advanceReg (rt : Int) (ok : registerInRange rt) :
    fmod_int (rt + 1) 32 = (rotateRegister (cursorReg rt) 1).val := by
  have nonneg : 0 ≤ rt + 1 := by have := ok.1; omega
  have index := cursorReg_value rt ok
  unfold fmod_int fdiv_int rotateRegister
  split
  · rename_i negative; simp at negative; omega
  · split
    · rename_i negative; simp at negative
    · rw [Int.tdiv_eq_ediv_of_nonneg nonneg]
      change rt + 1 - 32 * ((rt + 1) / 32) = ((((cursorReg rt).val + 1) % 32 : Nat) : Int)
      omega

theorem registerAdvance (rt : Int) (ok : registerInRange rt) :
    registerInRange (fmod_int (rt + 1) 32) := by
  rw [advanceReg rt ok]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast (rotateRegister (cursorReg rt) 1).isLt⟩

theorem cursorAdvance (rt : Int) (ok : registerInRange rt) :
    cursorReg (fmod_int (rt + 1) 32) = rotateRegister (cursorReg rt) 1 := by
  apply Fin.ext
  exact Int.ofNat_inj.mp ((cursorReg_value _ (registerAdvance rt ok)).trans (advanceReg rt ok))

private theorem element_run (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (e : Nat) (he : e < sz.elements) (a : StructureCarry sz)
    (m : StructureCarry sz → SailM Unit) (k : StructureCursor → Prog) (s : State)
    (ready : CursorReady load a s)
    (next : ∀ a t, CursorReady load a t → m a t = (k (structureCursor a)).run t) :
    EStateM.bind (elementModel sz load base acc e a) m s =
      (elementProg sz load base acc e (structureCursor a) k).run s := by
  have hreg := cursorReg_value a.2.2 ready.1
  let after (v : BitVec sz.bits) : StructureCarry sz :=
    (BitVec.addInt a.1 sz.lane.bytes, v, fmod_int (a.2.2 + 1) 32)
  let dest := k (BitVec.addInt a.1 sz.lane.bytes, rotateRegister (cursorReg a.2.2) 1)
  have works (v : BitVec sz.bits) (t : State) (ht : TransferReady load t) :
      m (after v) t = dest.run t := by
    have agree : structureCursor (after v) =
        (BitVec.addInt a.1 sz.lane.bytes, rotateRegister (cursorReg a.2.2) 1) :=
      congrArg (Prod.mk _) (cursorAdvance a.2.2 ready.1)
    rw [next _ t ⟨registerAdvance _ ready.1, ht⟩, agree]
  unfold elementModel elementProg
  change (((if load then loadStructureLaneModel sz e a.2.2 (base + a.1) acc
    else storeStructureLaneModel sz e a.2.2 (base + a.1) acc) >>=
      (fun v => pure (after v))) >>= m) s = _
  simp only [bind_assoc, pure_bind]
  cases load with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (show EStateM.bind (storeStructureLaneModel sz e a.2.2 (base + a.1) acc)
        (fun v => m (after v)) s =
        (storeStructureLane sz e (cursorReg a.2.2) (base + a.1) acc dest).run s from by
      conv => lhs; rw [← hreg]
      exact storeStructureLane_run sz e he _ _ acc _ _ s
        (fun v t => works v t (fun h => Bool.noConfusion h)))
  | true =>
    simp only [↓reduceIte]
    exact (show EStateM.bind (loadStructureLaneModel sz e a.2.2 (base + a.1) acc)
        (fun v => m (after v)) s =
        (loadStructureLane sz e (cursorReg a.2.2) (base + a.1) acc dest).run s from by
      conv => lhs; rw [← hreg]
      exact loadStructureLane_run sz e he _ _ acc _ _ s (ready.2 rfl)
        (fun v t ht => works v t (fun _ => ht)))

private theorem structureRegisters_run (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (count : Nat) (e : Nat) (he : e < sz.elements)
    (a : StructureCarry sz) (m : StructureCarry sz → SailM Unit) (k : StructureCursor → Prog)
    (s : State) (ready : CursorReady load a s)
    (ends : ∀ a t, CursorReady load a t → m a t = (k (structureCursor a)).run t) :
    EStateM.bind (structureRegistersModel sz load base acc count e a) m s =
      (structureRegisters sz load base acc count e (structureCursor a) k).run s :=
  model_run count _ structureCursor _ (CursorReady load)
    (fun _ _ => element_run sz load base acc e he) a m k s ready ends

theorem resetCursor {sz : StructureSize} (a : StructureCarry sz) (rt : Fin 32) :
    structureCursor (resetStructureRegister a rt) = (a.1, rt) := by
  change (a.1, cursorReg rt.val) = (a.1, rt)
  apply congrArg (fun x : Fin 32 => (a.1, x))
  apply Fin.ext
  simp [cursorReg, Nat.mod_eq_of_lt rt.isLt]

private theorem structureElements_run (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (registers : Nat) (rt : Fin 32) (a : StructureCarry sz)
    (m : StructureCarry sz → SailM Unit) (k : BitVec 64 → Prog) (s : State)
    (ready : TransferReady load s)
    (ends : ∀ a t, TransferReady load t → m a t = (k a.1).run t) :
    EStateM.bind (structureElementsModel sz load base acc registers rt a) m s =
      (structureElements sz load base acc registers rt a.1 k).run s := by
  apply model_run sz.elements _ Prod.fst _ (fun _ => TransferReady load)
    (accum := a) (ends := ends) (hs := ready)
  intro e he v after rest t ht step
  have resetReady : CursorReady load (resetStructureRegister v rt) t := by
    change registerInRange rt.val ∧ _
    exact ⟨⟨Int.natCast_nonneg _, by exact_mod_cast rt.isLt⟩, ht⟩
  have run := structureRegisters_run sz load base acc registers e he (resetStructureRegister v rt)
    after (fun cursor => rest cursor.1) t resetReady (fun b u h => step b u h.2)
  rwa [resetCursor] at run

theorem sourceIterationRegister_nat (rt : Fin 32) (r : Nat) :
    sourceIterationRegister rt r = rotateRegister rt r := by
  apply Fin.ext
  unfold sourceIterationRegister rotateRegister
  change Sail.Int.toNatChecked ((rt.val : Int) + r) % 32 = _
  rw [← Int.natCast_add]
  simp only [Int.toNatChecked, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]

theorem structureTransfers_run (sz : StructureSize) (shape : StructureShape) (load : Bool)
    (base : BitVec 64) (acc : AccessDescriptor) (rt : Fin 32) (a : StructureCarry sz)
    (m : StructureCarry sz → SailM Unit) (k : BitVec 64 → Prog) (s : State)
    (ready : TransferReady load s)
    (ends : ∀ a t, TransferReady load t → m a t = (k a.1).run t) :
    EStateM.bind (structureTransfersModel sz shape load base acc rt a) m s =
      (structureTransfers sz shape load base acc rt a.1 k).run s := by
  apply model_run shape.repeats _ Prod.fst _ (fun _ => TransferReady load)
    (accum := a) (ends := ends) (hs := ready)
  intro r _ v after rest t ht step
  simp only [sourceIterationRegister_nat]
  exact structureElements_run sz load base acc shape.registers (rotateRegister rt r) v after
    rest t ht step

private theorem predCount (n : Nat) (hn : 0 < n) :
    (Sail.Int.toNatChecked ((n : Int) - 1) : Int) = (n : Int) - 1 := by
  have h : 0 ≤ (n : Int) - 1 := by omega
  simp only [Int.toNatChecked, h, ↓reduceIte, Int.toNat_of_nonneg]

private theorem sourceLoadTest (load : Bool) :
    ((if load then MemOp.MemOp_LOAD else .MemOp_STORE) == .MemOp_LOAD) = load := by
  cases load <;> rfl

theorem sourceStructureTransfers_eq (sz : StructureSize) (shape : StructureShape) (load : Bool)
    (address : BitVec 64) (acc : AccessDescriptor) (rt : Fin 32) (a : StructureCarry sz) :
    sourceStructureTransfers sz shape (if load then .MemOp_LOAD else .MemOp_STORE) address acc
        rt a =
      structureTransfersModel sz shape load address acc rt a := by
  obtain ⟨off, seed, cursor⟩ := a
  obtain ⟨q, lane⟩ := sz
  cases lane <;> cases load <;>
    simp only [sourceStructureTransfers, structureTransfersModel, structureElementsModel,
      structureRegistersModel, elementModel, loadStructureLaneModel, storeStructureLaneModel,
      resetStructureRegister, sourceIterationRegister, RangeTransfer.model, RangeFold.bounds,
      predCount _ shape.repeatsPositive, predCount _ shape.registersPositive, sourceLoadTest,
      show (MemOp.MemOp_STORE == .MemOp_LOAD) = false by decide,
      show (MemOp.MemOp_LOAD == .MemOp_LOAD) = true by decide,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, bind_assoc, map_eq_pure_bind, pure_bind,
      bind_pure, Sail.BitVec.castWidth_eq] <;> rfl

private def Preserves (p : Prog) : Prop :=
  ∀ s t, p.run s = .ok () t → t.regs = s.regs

private theorem testRegs_preserves (c : Regs → Bool) {y n : Prog}
    (hy : Preserves y) (hn : Preserves n) : Preserves (testRegs c y n) := by
  intro s t h
  simp only [testRegs, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get] at h
  split at h
  · exact hy s t h
  · exact hn s t h

private theorem askEL2_preserves [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    {k : Bool → Prog} (hk : ∀ b, Preserves (k b)) : Preserves (askEL2 k) := by
  intro s t h
  rw [hSA.askEL2_run] at h
  exact (hk _ _ _ h).trans (bumpsState_regs _ _)

private theorem askHost_preserves [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    {k : Bool → Prog} (hk : ∀ b, Preserves (k b)) : Preserves (askHost k) := by
  intro s t h
  rw [hSA.askHost_run] at h
  exact (hk _ _ _ h).trans (bumpsState_regs _ _)

private theorem enterStreamingTrap_preserves
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    (el : BitVec 2) : Preserves (enterStreamingTrap el) := by
  intro s t h
  simp only [enterStreamingTrap, Prog.run, bind, EStateM.bind, PreSail.occLabel,
    modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, get, getThe, MonadStateOf.get,
        EStateM.get, IsaWitness.Std.Call.run, Exc.run] at h
  split at h
  · split at h
    · split at h
      · obtain ⟨e, u, he⟩ := (hAE.ae_take el _ _ _).err _
        rw [he] at h; cases h
      · cases h
    · cases h
  · cases h

theorem checkAdvSimd_regs
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    (s t : State) (h0 : s.regs.PSTATE.EL = EL0) (h32 : IsaWitness.Std.Regime.noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (h : AArch64_CheckFPAdvSIMDEnabled () s = .ok () t) : t.regs = s.regs := by
  have h1 := hSA.checkAdvSimd_run .done s h0 h32 h64
  have hrun : (checkAdvSimd .done).run s = .ok () t := by
    rw [← h1]; simp [EStateM.bind, h, Prog.run, pure, EStateM.pure]
  unfold checkAdvSimd at hrun
  rw [← hSA.checkFpen_run _ s h0 h32 h64] at hrun
  cases hf : AArch64_CheckFPEnabled () s with
  | error e u => simp [EStateM.bind, hf] at hrun
  | ok v u =>
    cases v
    simp only [EStateM.bind, hf] at hrun
    have hu := hSA.checkFPEnabled_regs s u h0 h32 h64 hf
    have hdone : Preserves .done := fun _ _ h => by cases h; rfl
    have htrap : Preserves streamingTrap :=
      askEL2_preserves fun b => by
        cases b
        · exact enterStreamingTrap_preserves EL1
        · exact testRegs_preserves _
            (enterStreamingTrap_preserves EL2) (enterStreamingTrap_preserves EL1)
    have hfull : Preserves (askFullA64 fun full => if full then .done else streamingTrap) := by
      unfold askFullA64
      have hc3 : Preserves (testRegs (fun r => !hasEL3 r || fullA64El3 r) .done streamingTrap) :=
        testRegs_preserves _ hdone htrap
      have hc2 : Preserves (askEL2 fun en =>
          if en then testRegs fullA64El2
            (testRegs (fun r => !hasEL3 r || fullA64El3 r) .done streamingTrap) streamingTrap
          else testRegs (fun r => !hasEL3 r || fullA64El3 r) .done streamingTrap) :=
        askEL2_preserves fun b => by
          cases b
          · exact hc3
          · exact testRegs_preserves _ hc3 htrap
      exact testRegs_preserves _
        (askHost_preserves fun b => by
          cases b
          · exact testRegs_preserves _ hc2 htrap
          · exact hc2)
        htrap
    have hcs : Preserves (checkStreaming .done) := testRegs_preserves _ hfull hdone
    exact (hcs u t hrun).trans hu


theorem structure_run (sz : StructureSize) (shape : StructureShape) (load : Bool)
    (rn : BitVec 5) (rt : Fin 32) (s : State) (ready : MemReady s) :
    structureModel sz shape load rn rt s = (structureProg sz shape load rn rt).run s := by
  rw [structureProg, ← checkAdvSimd_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold structureModel CheckFPAdvSIMDEnabled64
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err out => simp only [Bind.bind, EStateM.bind, h]
  | ok value out =>
    cases value
    have kept := checkAdvSimd_regs s out ready.el0 ready.noAArch32Above ready.aa64el0 h
    simp only [Bind.bind, EStateM.bind, h]
    let drawn := bumpState 4364 (bumpState 4363 (bumpState 4362 out))
    have same : drawn.regs = out.regs := by simp only [drawn, bump_regs]
    simp only [structureBodyModel, Bind.bind, EStateM.bind, occLabel_run, BtiStep.bumps,
      List.foldr, run_bump, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure]
    apply structureAccess_run load rn (rn.toNat != 31) _ _ drawn
      (structureMemReady_restate ready (same.trans kept))
    intro acc base t kept2
    rw [show sourceStructureTransfers sz shape (structureOp load) base acc rt _ = _ from
      sourceStructureTransfers_eq sz shape load base acc rt _]
    exact structureTransfers_run sz shape load base acc rt _ _ _ t
      (fun _ => structureConfig t
        (structureMemReady_restate ready (kept2.trans (same.trans kept))))
      (fun _ u _ => speSIMDFPTail_run u)


def memoryLane (size : BitVec 2) : StructureLaneSize :=
  if size == 0#2 then .byte
  else if size == 1#2 then .half
  else if size == 2#2 then .word
  else .double

def memorySize (q : BitVec 1) (size : BitVec 2) : StructureSize :=
  ⟨q == 1#1, memoryLane size⟩

def target (rt : BitVec 5) : Fin 32 := ⟨rt.toNat, rt.isLt⟩

def multipleShape (opc : BitVec 4) : Option StructureShape :=
  if opc == 0#4 then some ⟨1, 4, by decide, by decide⟩
  else if opc == 2#4 then some ⟨4, 1, by decide, by decide⟩
  else if opc == 4#4 then some ⟨1, 3, by decide, by decide⟩
  else if opc == 6#4 then some ⟨3, 1, by decide, by decide⟩
  else if opc == 7#4 then some ⟨1, 1, by decide, by decide⟩
  else if opc == 8#4 then some ⟨1, 2, by decide, by decide⟩
  else if opc == 10#4 then some ⟨2, 1, by decide, by decide⟩
  else none

def multipleFormat (opc : BitVec 4) (size : BitVec 2) (q : BitVec 1) : Option StructureShape :=
  (multipleShape opc).bind fun shape =>
    if (size +++ q == 6#3) && shape.registers != 1 then none else some shape

def multipleModel (load : Bool) (rt rn : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (shape : Option StructureShape) : SailM Unit :=
  match shape with
  | none => sailThrow (.Error_Undefined ())
  | some shp => structureModel (memorySize q size) shp load rn (target rt)

def multipleProg (load : Bool) (rt rn : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (shape : Option StructureShape) : Prog :=
  match shape with
  | none => .raise (fun _ => .Error_Undefined ())
  | some shp => structureProg (memorySize q size) shp load rn (target rt)

theorem multiple_run (load : Bool) (rt rn : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (shape : Option StructureShape) (s : State) (ready : MemReady s) :
    multipleModel load rt rn size q shape s = (multipleProg load rt rn size q shape).run s := by
  cases shape with
  | none => rfl
  | some shp => exact structure_run (memorySize q size) shp load rn (target rt) s ready

end IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultKit
