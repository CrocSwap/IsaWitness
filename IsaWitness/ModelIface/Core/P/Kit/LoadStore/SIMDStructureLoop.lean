/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDStructureLoop.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDStructureLoop.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.RangeTransfer
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDStructureLane

@[expose] public noncomputable section

/-! The element, register and repetition loops of the SIMD multiple-structure forms. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

private theorem cursorReg_value (rt : Int) (ok : registerInRange rt) : ((cursorReg rt).val : Int) =
    rt := by
  obtain ⟨lo, hi⟩ := ok
  change ((rt.toNat % 32 : Nat) : Int) = rt
  omega

private theorem advanceReg (rt : Int) (ok : registerInRange rt) :
    fmod_int (rt + 1) 32 = (rotateRegister (cursorReg rt) 1).val := by
  have nonneg : 0 ≤ rt + 1 := by have := ok.1; omega
  have index := cursorReg_value rt ok
  unfold fmod_int fdiv_int rotateRegister
  split
  · rename_i negative
    simp at negative
    omega
  · split
    · rename_i negative
      simp at negative
    · rw [Int.tdiv_eq_ediv_of_nonneg nonneg]
      change rt + 1 - 32 * ((rt + 1) / 32) = ((((cursorReg rt).val + 1) % 32 : Nat) : Int)
      omega

private theorem registerAdvance (rt : Int) (ok : registerInRange rt) :
    registerInRange (fmod_int (rt + 1) 32) := by
  rw [advanceReg rt ok]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast (rotateRegister (cursorReg rt) 1).isLt⟩

private theorem cursorAdvance (rt : Int) (ok : registerInRange rt) :
    cursorReg (fmod_int (rt + 1) 32) = rotateRegister (cursorReg rt) 1 := by
  apply Fin.ext
  exact Int.ofNat_inj.mp ((cursorReg_value _ (registerAdvance rt ok)).trans (advanceReg rt ok))

private theorem element_run (sz : StructureSize) (load : Bool) (base : BitVec 64) (acc :
    AccessDescriptor)
    (e : Nat) (he : e < sz.elements) (a : StructureCarry sz)
    (m : StructureCarry sz → SailM Unit) (k : StructureCursor → Prog) (s : State) (ready :
        CursorReady load a s)
    (next : ∀ a t, CursorReady load a t → m a t = (k (structureCursor a)).run t) :
    EStateM.bind (elementModel sz load base acc e a) m s = (elementProg sz load base acc e
        (structureCursor a) k).run s := by
  have hreg := cursorReg_value a.2.2 ready.1
  let after (v : BitVec sz.bits) : StructureCarry sz := (BitVec.addInt a.1 sz.lane.bytes, v,
      fmod_int (a.2.2 + 1) 32)
  let dest := k (BitVec.addInt a.1 sz.lane.bytes, rotateRegister (cursorReg a.2.2) 1)
  have works (v : BitVec sz.bits) (t : State) (ht : TransferReady load t) : m (after v) t = dest.run
      t := by
    have agree : structureCursor (after v) =
        (BitVec.addInt a.1 sz.lane.bytes, rotateRegister (cursorReg a.2.2) 1) :=
      congrArg (Prod.mk _) (cursorAdvance a.2.2 ready.1)
    rw [next _ t ⟨registerAdvance _ ready.1, ht⟩, agree]
  unfold elementModel elementProg
  change (((if load then loadStructureLaneModel sz e a.2.2 (base + a.1) acc
    else storeStructureLaneModel sz e a.2.2 (base + a.1) acc) >>= (fun v => pure (after v))) >>= m)
           s = _
  simp only [bind_assoc, pure_bind]
  cases load with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (show EStateM.bind (storeStructureLaneModel sz e a.2.2 (base + a.1) acc) (fun v =>
             m (after v)) s =
        (storeStructureLane sz e (cursorReg a.2.2) (base + a.1) acc dest).run s from by
      conv => lhs; rw [← hreg]
      exact storeStructureLane_run sz e he _ _ acc _ _ s (fun v t =>
          works v t (fun h => Bool.noConfusion h)))
  | true =>
    simp only [↓reduceIte]
    exact (show EStateM.bind (loadStructureLaneModel sz e a.2.2 (base + a.1) acc) (fun v =>
             m (after v)) s =
        (loadStructureLane sz e (cursorReg a.2.2) (base + a.1) acc dest).run s from by
      conv => lhs; rw [← hreg]
      exact loadStructureLane_run sz e he _ _ acc _ _ s (ready.2 rfl) (fun v t ht =>
          works v t (fun _ => ht)))

theorem structureRegisters_run (sz : StructureSize) (load : Bool) (base : BitVec 64) (acc :
    AccessDescriptor)
    (count : Nat) (e : Nat) (he : e < sz.elements) (a : StructureCarry sz)
    (m : StructureCarry sz → SailM Unit) (k : StructureCursor → Prog) (s : State) (ready :
        CursorReady load a s)
    (ends : ∀ a t, CursorReady load a t → m a t = (k (structureCursor a)).run t) :
    EStateM.bind (structureRegistersModel sz load base acc count e a) m s =
      (structureRegisters sz load base acc count e (structureCursor a) k).run s :=
  RangeTransfer.model_run count _ structureCursor _ (CursorReady load)
    (fun _ _ => element_run sz load base acc e he) a m k s ready ends


private theorem resetCursor {sz : StructureSize} (a : StructureCarry sz) (rt : Fin 32) :
    structureCursor (resetStructureRegister a rt) = (a.1, rt) := by
  change (a.1, cursorReg rt.val) = (a.1, rt)
  apply congrArg (fun x : Fin 32 => (a.1, x))
  apply Fin.ext
  simp [cursorReg, Nat.mod_eq_of_lt rt.isLt]

theorem structureElements_run (sz : StructureSize) (load : Bool) (base : BitVec 64) (acc :
    AccessDescriptor)
    (registers : Nat) (rt : Fin 32) (a : StructureCarry sz) (m : StructureCarry sz → SailM Unit)
    (k : BitVec 64 → Prog) (s : State) (ready : TransferReady load s)
    (ends : ∀ a t, TransferReady load t → m a t = (k a.1).run t) :
    EStateM.bind (structureElementsModel sz load base acc registers rt a) m s =
      (structureElements sz load base acc registers rt a.1 k).run s := by
  apply RangeTransfer.model_run sz.elements _ Prod.fst _ (fun _ => TransferReady load)
    (accum := a) (ends := ends) (hs := ready)
  intro e he v after rest t ht step
  have resetReady : CursorReady load (resetStructureRegister v rt) t := by
    change registerInRange rt.val ∧ _
    exact ⟨⟨Int.natCast_nonneg _, by exact_mod_cast rt.isLt⟩, ht⟩
  have run := structureRegisters_run sz load base acc registers e he (resetStructureRegister v rt)
    after (fun cursor => rest cursor.1) t resetReady (fun b u h => step b u h.2)
  rwa [resetCursor] at run

private theorem sourceIterationRegister_nat (rt : Fin 32) (r : Nat) :
    sourceIterationRegister rt r = rotateRegister rt r := by
  apply Fin.ext
  unfold sourceIterationRegister rotateRegister
  change Sail.Int.toNatChecked ((rt.val : Int) + r) % 32 = _
  rw [← Int.natCast_add]
  simp only [Int.toNatChecked, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]

theorem structureTransfers_run (sz : StructureSize) (shape : StructureShape) (load : Bool) (base :
    BitVec 64)
    (acc : AccessDescriptor) (rt : Fin 32) (a : StructureCarry sz) (m : StructureCarry sz → SailM
        Unit)
    (k : BitVec 64 → Prog) (s : State) (ready : TransferReady load s)
    (ends : ∀ a t, TransferReady load t → m a t = (k a.1).run t) :
    EStateM.bind (structureTransfersModel sz shape load base acc rt a) m s =
      (structureTransfers sz shape load base acc rt a.1 k).run s := by
  apply RangeTransfer.model_run shape.repeats _ Prod.fst _ (fun _ => TransferReady load)
    (accum := a) (ends := ends) (hs := ready)
  intro r _ v after rest t ht step
  simp only [sourceIterationRegister_nat]
  exact structureElements_run sz load base acc shape.registers (rotateRegister rt r) v after rest t
      ht step


end IsaWitness.Std.LdstKit
