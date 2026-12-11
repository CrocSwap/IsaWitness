/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDStructurePostStore.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructurePostStore.Defs
public import IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairFrames

@[expose] public section

/-! Exact multiple-structure store with post-index writeback. Derived from SIMDStructurePost.lean. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

private theorem storeStructureLane_run_el0 (sz : StructureSize) (e : Nat) (he : e < sz.elements) (rt : Fin 32)
    (addr : BitVec 64) (acc : AccessDescriptor) (m : BitVec sz.bits → SailM Unit) (k : Prog)
    (s : State) (el0 : s.regs.PSTATE.EL = 0#2) (next : ∀ v t, t.regs.PSTATE.EL = 0#2 → m v t = k.run t) :
    EStateM.bind (storeStructureLaneModel sz e rt.val addr acc) m s = (storeStructureLane sz e rt addr acc k).run s := by
  simp only [storeStructureLaneModel, storeStructureLane, Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run,
    Bind.bind, EStateM.bind, SimdReg.readV_run rt sz.bits sz.valid, structureElemRead_model sz e he,
    Pure.pure, EStateM.pure]
  cases saved : Mem_set addr sz.lane.bytes acc (structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)) s with
  | error err t => simp only [saved]
  | ok _ t =>
    have ht := store_ok_el0 _ _ _ _ s t saved el0
    simpa only [saved] using next (SimdReg.readV rt sz.bits s.regs) t ht

private theorem cursorReg_eq (rt : Int) (ok : registerInRange rt) : ((cursorReg rt).val : Int) = rt := by
  obtain ⟨lo, hi⟩ := ok
  change ((rt.toNat % 32 : Nat) : Int) = rt
  omega

private theorem fmod_32_eq (rt : Int) (ok : registerInRange rt) :
    fmod_int (rt + 1) 32 = ((rt.toNat + 1) % 32 : Nat) := by
  obtain ⟨lo, hi⟩ := ok
  have hrt : rt = (rt.toNat : Int) := by omega
  rw [hrt]
  have hlt : rt.toNat < 32 := by omega
  match h : rt.toNat, hlt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => decide
  | _ + 32, h => omega

private theorem registerAdvance_ok (rt : Int) (ok : registerInRange rt) : registerInRange (fmod_int (rt + 1) 32) := by
  rw [fmod_32_eq rt ok]
  exact ⟨by omega, by have := Nat.mod_lt (rt.toNat + 1) (by decide : 0 < 32); omega⟩

private theorem cursorAdvance_eq (rt : Int) (ok : registerInRange rt) :
    cursorReg (fmod_int (rt + 1) 32) = rotateRegister (cursorReg rt) 1 := by
  rw [fmod_32_eq rt ok]
  obtain ⟨lo, hi⟩ := ok
  apply Fin.ext
  unfold cursorReg rotateRegister
  dsimp only
  have hlt : rt.toNat < 32 := by omega
  omega

private theorem storeElement_run_el0 (sz : StructureSize) (base : BitVec 64) (acc : AccessDescriptor)
    (e : Nat) (he : e < sz.elements) (a : StructureCarry sz)
    (m : StructureCarry sz → SailM Unit) (k : StructureCursor → Prog) (s : State)
    (ready : registerInRange a.2.2 ∧ s.regs.PSTATE.EL = 0#2)
    (next : ∀ a t, registerInRange a.2.2 ∧ t.regs.PSTATE.EL = 0#2 → m a t = (k (structureCursor a)).run t) :
    EStateM.bind (elementModel sz false base acc e a) m s =
      (elementProg sz false base acc e (structureCursor a) k).run s := by
  have hreg := cursorReg_eq a.2.2 ready.1
  let after (v : BitVec sz.bits) : StructureCarry sz := (BitVec.addInt a.1 sz.lane.bytes, v, fmod_int (a.2.2 + 1) 32)
  let dest := k (BitVec.addInt a.1 sz.lane.bytes, rotateRegister (cursorReg a.2.2) 1)
  have works (v : BitVec sz.bits) (t : State) (ht : t.regs.PSTATE.EL = 0#2) : m (after v) t = dest.run t := by
    have agree : structureCursor (after v) =
        (BitVec.addInt a.1 sz.lane.bytes, rotateRegister (cursorReg a.2.2) 1) :=
      congrArg (Prod.mk _) (cursorAdvance_eq a.2.2 ready.1)
    rw [next _ t ⟨registerAdvance_ok _ ready.1, ht⟩, agree]
  unfold elementModel elementProg
  change (((if false then loadStructureLaneModel sz e a.2.2 (base + a.1) acc
    else storeStructureLaneModel sz e a.2.2 (base + a.1) acc) >>= (fun v => pure (after v))) >>= m) s = _
  simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  exact (show EStateM.bind (storeStructureLaneModel sz e a.2.2 (base + a.1) acc) (fun v => m (after v)) s =
      (storeStructureLane sz e (cursorReg a.2.2) (base + a.1) acc dest).run s from by
    conv => lhs; rw [← hreg]
    exact storeStructureLane_run_el0 sz e he (cursorReg a.2.2) (base + a.1) acc _ _ s ready.2 works)

private theorem storeTransfers_run_el0 (sz : StructureSize) (shape : StructureShape) (base : BitVec 64)
    (acc : AccessDescriptor) (rt : Fin 32) (a : StructureCarry sz) (m : StructureCarry sz → SailM Unit)
    (k : BitVec 64 → Prog) (s : State) (el0 : s.regs.PSTATE.EL = 0#2)
    (ends : ∀ a t, t.regs.PSTATE.EL = 0#2 → m a t = (k a.1).run t) :
    EStateM.bind (structureTransfersModel sz shape false base acc rt a) m s =
      (structureTransfers sz shape false base acc rt a.1 k).run s := by
  apply RangeTransfer.model_run shape.repeats _ Prod.fst _ (fun _ s => s.regs.PSTATE.EL = 0#2)
    (accum := a) (ends := ends) (hs := el0)
  intro r _ v after rest t ht step
  have hreg0 : sourceIterationRegister rt (r : Int) = rotateRegister rt r := by
    apply Fin.ext
    unfold sourceIterationRegister rotateRegister
    dsimp only
    rw [show (rt.val : Int) + (r : Int) = ((rt.val + r : Nat) : Int) by omega]
    rfl
  rw [hreg0]
  unfold structureElementsModel structureElements
  apply RangeTransfer.model_run sz.elements _ Prod.fst _ (fun _ s => s.regs.PSTATE.EL = 0#2)
    (accum := v) (ends := step) (hs := ht)
  intro e he w m' k' u hu next'
  have hreg : registerInRange (rotateRegister rt r).val := ⟨by omega, by have := (rotateRegister rt r).isLt; omega⟩
  have hcur : structureCursor (resetStructureRegister w (rotateRegister rt r)) = (w.1, rotateRegister rt r) := by
    unfold structureCursor resetStructureRegister cursorReg
    apply congrArg (Prod.mk w.1)
    apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt (rotateRegister rt r).isLt
  rw [← hcur]
  exact RangeTransfer.model_run shape.registers _ structureCursor _
    (fun a s => registerInRange a.2.2 ∧ s.regs.PSTATE.EL = 0#2)
    (fun _ _ => storeElement_run_el0 sz base acc e he)
    (resetStructureRegister w (rotateRegister rt r)) m' (fun c => k' c.1) u ⟨hreg, hu⟩
    (fun a' t' ht' => next' a' t' ht'.2)

private theorem structurePostStoreBody_run (sz : StructureSize) (shape : StructureShape)
    (rn rm : BitVec 5) (rt : Fin 32) (s : State) (ready : MemReady s) :
    structurePostStoreBody sz shape rn rm rt s =
      (BtiStep.bumps [4362, 4363, 4364] <| accASIMDProg .MemOp_STORE false true (fun acc =>
        baseProg rn fun base => structureTransfers sz shape false base acc rt 0#64
          (structureExitProg rn (some rm) base))).run s := by
  let drawn := bumpState 4364 (bumpState 4363 (bumpState 4362 s))
  have same : drawn.regs = s.regs := by simp only [drawn, bump_regs]
  simp only [structurePostStoreBody, structurePostStoreBodyWith, Bind.bind, EStateM.bind, occLabel_run, BtiStep.bumps, List.foldr,
    Prog.run_bump, PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure]
  apply structureAccess_run false rn true _ _ drawn (structureMemReady_restate ready same)
  intro acc base t kept
  rw [show sourceStructureTransfers sz shape .MemOp_STORE base acc rt _ = _ from
    sourceStructureTransfers_eq sz shape false base acc rt _]
  apply storeTransfers_run_el0 sz shape base acc rt _ _ _ t
    (structureMemReady_restate ready (kept.trans same)).el0
  intro result out hel0
  exact structureExit_run rn (some rm) base result.1 out (fun _ => hel0)

theorem structurePostStore_run (sz : StructureSize) (shape : StructureShape) (rn rm : BitVec 5)
    (rt : Fin 32) (s : State) (ready : MemReady s) :
    structurePostStoreModel sz shape rn rm rt s = (structurePostStoreProg sz shape rn rm rt).run s := by
  rw [structurePostStoreProg, structureBaseProg, ← checkAdvSimd_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold structurePostStoreModel CheckFPAdvSIMDEnabled64
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err out => simp only [Bind.bind, EStateM.bind, h]
  | ok value out =>
    cases value
    have kept := checkAdvSimd_regs s out ready.el0 ready.noAArch32Above ready.aa64el0 h
    simp only [Bind.bind, EStateM.bind, h]
    exact structurePostStoreBody_run sz shape rn rm rt out (structureMemReady_restate ready kept)

private theorem seedWidth (width : Nat) (label : ChoiceLabel) :
    ((Sail.BitVec.castWidth (m := width)) <$> undefined_bitvector_at label (Sail.Int.toNatChecked (width : Int))) =
      undefined_bitvector_at label width := by
  rw [map_eq_pure_bind]
  change (undefined_bitvector_at label width >>= fun v => pure (Sail.BitVec.castWidth v)) = _
  simp only [Sail.BitVec.castWidth_eq, bind_pure]


private theorem rawStorePrefix_eq (sz : StructureSize) (shape : StructureShape) (rn : BitVec 5)
    (rt : Fin 32) (k : BitVec 64 → BitVec 64 → SailM Unit) :
    rawStorePrefix sz.bits sz.elements sz.lane.bits rn.toNat shape.repeats shape.registers rt.val k =
      (do CheckFPAdvSIMDEnabled64 (); structurePostStoreBodyWith sz shape rn rt k : SailM Unit) := by
  obtain ⟨q, lane⟩ := sz
  cases lane <;>
    simp only [rawStorePrefix, structurePostStoreBodyWith, sourceStructureTransfers, vectorBaseModel, seedWidth,
      bind_assoc, pure_bind, bind_pure, bind_pure_unit, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem frozenStructurePostStore_eq (sz : StructureSize) (shape : StructureShape) (rn rm : BitVec 5)
    (rt : Fin 32) :
    execute_aarch64_instrs_memory_vector_multiple_no_wb sz.bits sz.elements sz.lane.bits rm.toNat
      .MemOp_STORE rn.toNat false shape.repeats shape.registers rt.val true true =
      structurePostStoreModel sz shape rn rm rt := by
  let finish (base stride : BitVec 64) : SailM Unit :=
    let update : SailM Unit := do
      let offset ← (if ((rm.toNat : Int) != 31) then X_read rm.toNat 64 else pure stride : SailM (BitVec 64))
      if rn.toNat == 31 then SP_set (base + offset) else X_set rn.toNat 64 (base + offset)
    do
      let active ← readReg Register.SPESampleInFlight
      if active then do SPESampleSIMDFPLoadStore (); update else update
  have normalized : finish = structureExitModel rn (some rm) := by
    funext base stride
    exact structurePostExit_syntax rn rm base stride
  have prefix_eq :
      execute_aarch64_instrs_memory_vector_multiple_no_wb sz.bits sz.elements sz.lane.bits rm.toNat
        .MemOp_STORE rn.toNat false shape.repeats shape.registers rt.val true true =
      rawStorePrefix sz.bits sz.elements sz.lane.bits rn.toNat shape.repeats shape.registers rt.val finish := rfl
  rw [prefix_eq, normalized, rawStorePrefix_eq]
  rfl

theorem structurePostStore_reads (sz : StructureSize) (shape : StructureShape) (rn rm : BitVec 5) (rt : Fin 32) :
    (structurePostStoreProg sz shape rn rm rt).Reads vectorMemoryReads := by
  apply structureBase_reads
  intro acc base
  apply structureTransfers_property (fun p => p.Reads vectorMemoryReads)
  · intro e a next done
    exact .peek (readVectorState a.2 sz.bits) fun current =>
      .call (by intros; rfl) fun _ => done _
  · exact structureExit_reads rn (some rm) base

theorem structurePostStore_effects (sz : StructureSize) (shape : StructureShape) (rn rm : BitVec 5) (rt : Fin 32) :
    StructureEffectsAt false true (structurePostStoreProg sz shape rn rm rt) := by
  apply structureBase_effects
  intro acc base
  apply structureTransfers_property (StructureEffectsAt false true)
  · intro e a next done
    exact .peek (fun current => .call (fun _ => (by decide : CallKind.write ∈ structureCalls false)) (fun _ => done _))
  · exact structureExit_effects false rn (some rm) base



end IsaWitness.Std.LdstKit
