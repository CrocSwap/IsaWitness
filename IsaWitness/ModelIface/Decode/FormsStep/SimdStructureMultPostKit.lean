/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultKit

/-! # `FormsStep` SIMD multiple-structure post-index kit (D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess
open IsaWitness.Std.Regime IsaWitness.Std.LdstKit IsaWitness.Std.Forms.AddSubShift
open IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultKit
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

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultPostKit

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

private theorem seedWidth (width : Nat) (label : ChoiceLabel) :
    ((Sail.BitVec.castWidth (m := width)) <$>
      undefined_bitvector_at label (Sail.Int.toNatChecked (width : Int))) =
      undefined_bitvector_at label width := by
  rw [map_eq_pure_bind]
  change (undefined_bitvector_at label width >>= fun v => pure (Sail.BitVec.castWidth v)) = _
  simp only [Sail.BitVec.castWidth_eq, bind_pure]

theorem structurePost_run (sz : StructureSize) (shape : StructureShape) (rn rm : BitVec 5)
    (rt : Fin 32) (s : State) (ready : MemReady s) :
    structurePostModel sz shape rn rm rt s = (structurePostProg sz shape rn rm rt).run s := by
  rw [structurePostProg, structureBaseProg,
    ← checkAdvSimd_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold structurePostModel CheckFPAdvSIMDEnabled64
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err out => simp only [Bind.bind, EStateM.bind, h]
  | ok value out =>
    cases value
    have kept := checkAdvSimd_regs s out ready.el0 ready.noAArch32Above ready.aa64el0 h
    simp only [Bind.bind, EStateM.bind, h]
    let drawn := bumpState 4364 (bumpState 4363 (bumpState 4362 out))
    have same : drawn.regs = out.regs := by simp only [drawn, bump_regs]
    simp only [structurePostBody, structurePostBodyWith, Bind.bind, EStateM.bind, occLabel_run,
      BtiStep.bumps, List.foldr, run_bump, PreSail.undefined_bitvector_at,
      PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      Pure.pure, EStateM.pure]
    apply structureAccess_run true rn true _ _ drawn
      (structureMemReady_restate ready (same.trans kept))
    intro acc base t kept2
    rw [show sourceStructureTransfers sz shape .MemOp_LOAD base acc rt _ = _ from
      sourceStructureTransfers_eq sz shape true base acc rt _]
    apply structureTransfers_run sz shape true base acc rt _ _ _ t
    · exact fun _ => structureConfig t
        (structureMemReady_restate ready (kept2.trans (same.trans kept)))
    · intro result u supported
      exact structureExit_run rn (some rm) base result.1 u (fun _ => (supported rfl).el0)

private theorem frozenStructurePostAny_eq (sz : StructureSize) (shape : StructureShape)
    (load : Bool) (rn rm : BitVec 5) (rt : Fin 32) :
    execute_aarch64_instrs_memory_vector_multiple_no_wb sz.bits sz.elements sz.lane.bits rm.toNat
      (structureOp load) rn.toNat false shape.repeats shape.registers rt.val true true =
      (do
        CheckFPAdvSIMDEnabled64 ()
        let _ ← undefined_bitvector_at (← occLabel 4362) 64
        let seed ← undefined_bitvector_at (← occLabel 4363) sz.bits
        let cursor ← undefined_int_at (← occLabel 4364) ()
        let acc ← CreateAccDescASIMD (structureOp load) false true
        let base ← vectorBaseModel rn
        let carried ← sourceStructureTransfers sz shape (structureOp load) base acc rt
          (0#64, seed, cursor)
        structureExitModel rn (some rm) base carried.1) := by
  obtain ⟨q, lane⟩ := sz
  cases lane <;>
    simp only [execute_aarch64_instrs_memory_vector_multiple_no_wb,
      sourceStructureTransfers, vectorBaseModel, seedWidth, bind_assoc, pure_bind, bind_pure,
      bind_pure_unit, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] <;>
    (repeat (apply congrArg; funext _)) <;>
    simpa only [beq_iff_eq] using structurePostExit_syntax rn rm _ _

theorem frozenStructurePost_eq (sz : StructureSize) (shape : StructureShape) (rn rm : BitVec 5)
    (rt : Fin 32) :
    execute_aarch64_instrs_memory_vector_multiple_no_wb sz.bits sz.elements sz.lane.bits rm.toNat
      .MemOp_LOAD rn.toNat false shape.repeats shape.registers rt.val true true =
      structurePostModel sz shape rn rm rt :=
  frozenStructurePostAny_eq sz shape true rn rm rt

def structurePostStoreProg (sz : StructureSize) (shape : StructureShape)
    (rn rm : BitVec 5) (rt : Fin 32) : Prog :=
  structureBaseProg [4362, 4363, 4364] false rn true (fun acc base =>
    structureTransfers sz shape false base acc rt 0#64 (structureExitProg rn (some rm) base))

noncomputable def structurePostStoreBodyWith (sz : StructureSize) (shape : StructureShape)
    (rn : BitVec 5) (rt : Fin 32) (finish : BitVec 64 → BitVec 64 → SailM Unit) : SailM Unit := do
  let _ ← undefined_bitvector_at (← occLabel 4362) 64
  let seed ← undefined_bitvector_at (← occLabel 4363) sz.bits
  let cursor ← undefined_int_at (← occLabel 4364) ()
  let acc ← CreateAccDescASIMD .MemOp_STORE false true
  let base ← vectorBaseModel rn
  let carried ← sourceStructureTransfers sz shape .MemOp_STORE base acc rt (0#64, seed, cursor)
  finish base carried.1

noncomputable def structurePostStoreModel (sz : StructureSize) (shape : StructureShape)
    (rn rm : BitVec 5) (rt : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  structurePostStoreBodyWith sz shape rn rt (structureExitModel rn (some rm))

private theorem storeElement_run_el0 (sz : StructureSize) (base : BitVec 64)
    (acc : AccessDescriptor) (e : Nat) (he : e < sz.elements) (a : StructureCarry sz)
    (m : StructureCarry sz → SailM Unit) (k : StructureCursor → Prog) (s : State)
    (ready : registerInRange a.2.2 ∧ s.regs.PSTATE.EL = 0#2)
    (next : ∀ a t, registerInRange a.2.2 ∧ t.regs.PSTATE.EL = 0#2 →
      m a t = (k (structureCursor a)).run t) :
    EStateM.bind (elementModel sz false base acc e a) m s =
      (elementProg sz false base acc e (structureCursor a) k).run s := by
  have hreg := cursorReg_value a.2.2 ready.1
  let after (v : BitVec sz.bits) : StructureCarry sz :=
    (BitVec.addInt a.1 sz.lane.bytes, v, fmod_int (a.2.2 + 1) 32)
  let dest := k (BitVec.addInt a.1 sz.lane.bytes, rotateRegister (cursorReg a.2.2) 1)
  have works (v : BitVec sz.bits) (t : State) (ht : t.regs.PSTATE.EL = 0#2) :
      m (after v) t = dest.run t := by
    have agree : structureCursor (after v) =
        (BitVec.addInt a.1 sz.lane.bytes, rotateRegister (cursorReg a.2.2) 1) :=
      congrArg (Prod.mk _) (cursorAdvance a.2.2 ready.1)
    rw [next _ t ⟨registerAdvance _ ready.1, ht⟩, agree]
  unfold elementModel elementProg
  change (((if false then loadStructureLaneModel sz e a.2.2 (base + a.1) acc
    else storeStructureLaneModel sz e a.2.2 (base + a.1) acc) >>=
      (fun v => pure (after v))) >>= m) s = _
  simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  exact (show EStateM.bind (storeStructureLaneModel sz e a.2.2 (base + a.1) acc)
      (fun v => m (after v)) s =
      (storeStructureLane sz e (cursorReg a.2.2) (base + a.1) acc dest).run s from by
    conv => lhs; rw [← hreg]
    exact storeStructureLane_run_el0 sz e he (cursorReg a.2.2) (base + a.1) acc _ _ s ready.2 works)

private theorem storeTransfers_run_el0 (sz : StructureSize) (shape : StructureShape)
    (base : BitVec 64) (acc : AccessDescriptor) (rt : Fin 32) (a : StructureCarry sz)
    (m : StructureCarry sz → SailM Unit) (k : BitVec 64 → Prog) (s : State)
    (el0 : s.regs.PSTATE.EL = 0#2)
    (ends : ∀ a t, t.regs.PSTATE.EL = 0#2 → m a t = (k a.1).run t) :
    EStateM.bind (structureTransfersModel sz shape false base acc rt a) m s =
      (structureTransfers sz shape false base acc rt a.1 k).run s := by
  apply model_run shape.repeats _ Prod.fst _ (fun _ st => st.regs.PSTATE.EL = 0#2)
    (accum := a) (ends := ends) (hs := el0)
  intro r _ v after rest t ht step
  simp only [sourceIterationRegister_nat]
  apply model_run sz.elements _ Prod.fst _ (fun _ st => st.regs.PSTATE.EL = 0#2)
    (accum := v) (ends := step) (hs := ht)
  intro e he v2 after2 rest2 t2 ht2 step2
  have resetReady :
      registerInRange (resetStructureRegister v2 (rotateRegister rt r)).2.2 ∧
        t2.regs.PSTATE.EL = 0#2 :=
    ⟨⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (rotateRegister rt r).isLt⟩, ht2⟩
  have run := model_run shape.registers (fun _ => elementModel sz false base acc e)
    structureCursor (fun _ => elementProg sz false base acc e)
    (fun cur st => registerInRange cur.2.2 ∧ st.regs.PSTATE.EL = 0#2)
    (fun _ _ => storeElement_run_el0 sz base acc e he)
    (resetStructureRegister v2 (rotateRegister rt r)) after2 (fun cur => rest2 cur.1) t2
    resetReady (fun b u h => step2 b u h.2)
  rwa [resetCursor] at run

theorem structurePostStore_run (sz : StructureSize) (shape : StructureShape) (rn rm : BitVec 5)
    (rt : Fin 32) (s : State) (ready : MemReady s) :
    structurePostStoreModel sz shape rn rm rt s =
      (structurePostStoreProg sz shape rn rm rt).run s := by
  rw [structurePostStoreProg, structureBaseProg,
    ← checkAdvSimd_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold structurePostStoreModel CheckFPAdvSIMDEnabled64
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err out => simp only [Bind.bind, EStateM.bind, h]
  | ok value out =>
    cases value
    have kept := checkAdvSimd_regs s out ready.el0 ready.noAArch32Above ready.aa64el0 h
    simp only [Bind.bind, EStateM.bind, h]
    let drawn := bumpState 4364 (bumpState 4363 (bumpState 4362 out))
    have same : drawn.regs = out.regs := by simp only [drawn, bump_regs]
    simp only [structurePostStoreBodyWith, Bind.bind, EStateM.bind, occLabel_run, BtiStep.bumps,
      List.foldr, run_bump, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure]
    apply structureAccess_run false rn true _ _ drawn
      (structureMemReady_restate ready (same.trans kept))
    intro acc base t kept2
    rw [show sourceStructureTransfers sz shape .MemOp_STORE base acc rt _ = _ from
      sourceStructureTransfers_eq sz shape false base acc rt _]
    apply storeTransfers_run_el0 sz shape base acc rt _ _ _ t
      (structureMemReady_restate ready (kept2.trans (same.trans kept))).el0
    intro result u hel0
    exact structureExit_run rn (some rm) base result.1 u (fun _ => hel0)

theorem frozenStructurePostStore_eq (sz : StructureSize) (shape : StructureShape)
    (rn rm : BitVec 5) (rt : Fin 32) :
    execute_aarch64_instrs_memory_vector_multiple_no_wb sz.bits sz.elements sz.lane.bits rm.toNat
      .MemOp_STORE rn.toNat false shape.repeats shape.registers rt.val true true =
      structurePostStoreModel sz shape rn rm rt :=
  frozenStructurePostAny_eq sz shape false rn rm rt

def multiplePostModel (rt rn rm : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (shape : Option StructureShape) : SailM Unit :=
  match shape with
  | none => sailThrow (.Error_Undefined ())
  | some shp => structurePostModel (memorySize q size) shp rn rm (target rt)

def multiplePostProg (rt rn rm : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (shape : Option StructureShape) : Prog :=
  match shape with
  | none => .raise (fun _ => .Error_Undefined ())
  | some shp => structurePostProg (memorySize q size) shp rn rm (target rt)

theorem multiplePost_run (rt rn rm : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (shape : Option StructureShape) (s : State) (ready : MemReady s) :
    multiplePostModel rt rn rm size q shape s =
      (multiplePostProg rt rn rm size q shape).run s := by
  cases shape with
  | none => rfl
  | some shp => exact structurePost_run (memorySize q size) shp rn rm (target rt) s ready

def multiplePostStoreModel (rt rn rm : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (shape : Option StructureShape) : SailM Unit :=
  match shape with
  | none => sailThrow (.Error_Undefined ())
  | some shp => structurePostStoreModel (memorySize q size) shp rn rm (target rt)

def multiplePostStoreProg (rt rn rm : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (shape : Option StructureShape) : Prog :=
  match shape with
  | none => .raise (fun _ => .Error_Undefined ())
  | some shp => structurePostStoreProg (memorySize q size) shp rn rm (target rt)

theorem multiplePostStore_run (rt rn rm : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (shape : Option StructureShape) (s : State) (ready : MemReady s) :
    multiplePostStoreModel rt rn rm size q shape s =
      (multiplePostStoreProg rt rn rm size q shape).run s := by
  cases shape with
  | none => rfl
  | some shp => exact structurePostStore_run (memorySize q size) shp rn rm (target rt) s ready

private theorem toIndex (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by
  simp

private theorem tagRN (r : BitVec 5) : ((r.toNat : Int) != 31) = (r.toNat != 31) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  omega

abbrev RawStructureExec :=
  Nat → Int → Nat → Int → MemOp → Nat → Bool → Nat → Nat → Nat → Bool → Bool → SailM Unit

private noncomputable def rawPostModel (exec : RawStructureExec) (load : Bool)
    (rt rn rm : BitVec 5) (size : BitVec 2) (q : BitVec 1) (shape : Option StructureShape) :
    SailM Unit :=
  match shape with
  | none => sailThrow (.Error_Undefined ())
  | some shp =>
    let sz := memorySize q size
    exec sz.bits sz.elements sz.lane.bits rm.toNat (structureOp load) rn.toNat false
      shp.repeats shp.registers rt.toNat true true

noncomputable def sourceDecodePost (exec : RawStructureExec) (Rt Rn : BitVec 5)
    (size : BitVec 2) (opcode : BitVec 4) (Rm : BitVec 5) (L Q : BitVec 1) : SailM Unit := do
  let t : Int := (BitVec.toNat Rt)
  let n : Int := (BitVec.toNat Rn)
  let m : Int := (BitVec.toNat Rm)
  let wback : Bool := true
  let nontemporal : Bool := false
  let tagchecked : Bool := (wback || (n != 31))
  let memop : MemOp :=
    if ((L == 1#1) : Bool) then MemOp.MemOp_LOAD else MemOp.MemOp_STORE
  let datasize : Int := if ((Q == 1#1) : Bool) then 128 else 64
  let esize : Int := (Int.shiftl 8 (BitVec.toNat size))
  let elements : Int :=
    (Int.ediv (Sail.Int.toNatChecked (datasize)) (Sail.Int.toNatChecked (esize)))
  let rpt : Int := 1
  let selem : Int := 1
  let (rpt, selem) ← (( do
    match opcode with
    | 0b0000 => (let rpt : Int := 1; let selem : Int := 4; (pure ((rpt, selem))))
    | 0b0010 => (let rpt : Int := 4; let selem : Int := 1; (pure ((rpt, selem))))
    | 0b0100 => (let rpt : Int := 1; let selem : Int := 3; (pure ((rpt, selem))))
    | 0b0110 => (let rpt : Int := 3; let selem : Int := 1; (pure ((rpt, selem))))
    | 0b0111 => (let rpt : Int := 1; let selem : Int := 1; (pure ((rpt, selem))))
    | 0b1000 => (let rpt : Int := 1; let selem : Int := 2; (pure ((rpt, selem))))
    | 0b1010 => (let rpt : Int := 2; let selem : Int := 1; (pure ((rpt, selem))))
    | _ => (do (__ArmCertEndOfDecode ()); sailThrow (.Error_Undefined ())) ) :
      SailM (Int × Int) )
  let selem : Int := selem
  let rpt : Int := rpt
  if ((((size +++ Q) == 0b110#3) && (selem != 1)) : Bool) then
    (do (__ArmCertEndOfDecode ()); sailThrow (.Error_Undefined ()))
  else
    (do
      (__ArmCertEndOfDecode ())
      (exec (Sail.Int.toNatChecked (datasize))
        elements (Sail.Int.toNatChecked (esize)) m memop (Sail.Int.toNatChecked (n)) nontemporal
        (Sail.Int.toNatChecked (rpt)) (Sail.Int.toNatChecked (selem)) (Sail.Int.toNatChecked (t))
        tagchecked wback))

private theorem rawPostLoad_eq (rt rn rm : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (shape : Option StructureShape) :
    rawPostModel execute_aarch64_instrs_memory_vector_multiple_no_wb true rt rn rm size q shape =
      multiplePostModel rt rn rm size q shape := by
  cases shape with
  | none => rfl
  | some shp => exact frozenStructurePost_eq (memorySize q size) shp rn rm (target rt)

private theorem rawPostStore_eq (rt rn rm : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (shape : Option StructureShape) :
    rawPostModel execute_aarch64_instrs_memory_vector_multiple_no_wb false rt rn rm size q shape =
      multiplePostStoreModel rt rn rm size q shape := by
  cases shape with
  | none => rfl
  | some shp => exact frozenStructurePostStore_eq (memorySize q size) shp rn rm (target rt)

private theorem bit4_cases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  have h := x.isLt
  match hx : x.toNat, h with
  | 0, _ => left; exact BitVec.eq_of_toNat_eq hx
  | 1, _ => right; left; exact BitVec.eq_of_toNat_eq hx
  | 2, _ => right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 3, _ => right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 4, _ => right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 5, _ => right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 6, _ => right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 7, _ => right; right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 8, _ =>
    right; right; right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 9, _ =>
    right; right; right; right; right; right; right; right; right; left
    exact BitVec.eq_of_toNat_eq hx
  | 10, _ =>
    right; right; right; right; right; right; right; right; right; right; left
    exact BitVec.eq_of_toNat_eq hx
  | 11, _ =>
    right; right; right; right; right; right; right; right; right; right; right; left
    exact BitVec.eq_of_toNat_eq hx
  | 12, _ =>
    right; right; right; right; right; right; right; right; right; right; right; right; left
    exact BitVec.eq_of_toNat_eq hx
  | 13, _ =>
    right; right; right; right; right; right; right; right; right; right; right; right; right
    left; exact BitVec.eq_of_toNat_eq hx
  | 14, _ =>
    right; right; right; right; right; right; right; right; right; right; right; right; right
    right; left; exact BitVec.eq_of_toNat_eq hx
  | 15, _ =>
    right; right; right; right; right; right; right; right; right; right; right; right; right
    right; right; exact BitVec.eq_of_toNat_eq hx
  | _ + 16, h => omega

set_option maxHeartbeats 800000 in
private theorem sourceDecodePost_eq (exec : RawStructureExec) (rt rn : BitVec 5)
    (size : BitVec 2) (opcode : BitVec 4) (rm : BitVec 5) (l q : BitVec 1) :
    sourceDecodePost exec rt rn size opcode rm l q =
      (do __ArmCertEndOfDecode ();
          rawPostModel exec (l == 1#1) rt rn rm size q (multipleFormat opcode size q) :
        SailM Unit) := by
  rcases bit4_cases opcode with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit1_cases q with rfl | rfl <;>
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [sourceDecodePost, rawPostModel, multipleFormat,
      multipleShape, structureOp, memorySize, memoryLane, StructureSize.bits,
      StructureSize.elements, StructureLaneSize.bits, StructureLaneSize.bytes, Option.bind,
      ArmFull.assert, PreSail.assert, bind_assoc, pure_bind, Bool.true_eq, Bool.false_eq_true,
      Bool.false_or, Bool.true_or, ↓reduceIte, toIndex, tagRN] <;> rfl

theorem decodePostLoad_eq (rt rn : BitVec 5) (size : BitVec 2) (opcode : BitVec 4)
    (rm : BitVec 5) (q : BitVec 1) (s : State) :
    sourceDecodePost execute_aarch64_instrs_memory_vector_multiple_no_wb rt rn size opcode rm
        1#1 q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => multiplePostModel rt rn rm size q (multipleFormat opcode size q)) s := by
  rw [sourceDecodePost_eq]; simp only [BitVec.reduceBEq, rawPostLoad_eq]; rfl

theorem decodePostStore_eq (rt rn : BitVec 5) (size : BitVec 2) (opcode : BitVec 4)
    (rm : BitVec 5) (q : BitVec 1) (s : State) :
    sourceDecodePost execute_aarch64_instrs_memory_vector_multiple_no_wb rt rn size opcode rm
        0#1 q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => multiplePostStoreModel rt rn rm size q (multipleFormat opcode size q)) s := by
  rw [sourceDecodePost_eq]; simp only [BitVec.reduceBEq, rawPostStore_eq]; rfl


end IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultPostKit
