/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.RangeTransfer
public import IsaWitness.Std.Kit.LoadStore.SIMDStructureLane

@[expose] public section

/-! The element, register and repetition loops of the SIMD multiple-structure forms. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

abbrev StructureCarry (sz : StructureSize) := BitVec 64 × BitVec sz.bits × Int
abbrev StructureCursor := BitVec 64 × Fin 32

def rotateRegister (first : Fin 32) (delta : Nat) : Fin 32 :=
  ⟨(first.val + delta) % 32, Nat.mod_lt _ (by decide)⟩

def cursorReg (rt : Int) : Fin 32 :=
  ⟨rt.toNat % 32, Nat.mod_lt _ (by decide)⟩

def structureCursor {sz : StructureSize} (a : StructureCarry sz) : StructureCursor :=
  (a.1, cursorReg a.2.2)

def registerInRange (rt : Int) : Prop := 0 ≤ rt ∧ rt < 32

def elementProg (sz : StructureSize) (load : Bool) (base : BitVec 64) (acc : AccessDescriptor) (e : Nat)
    (a : StructureCursor) (k : StructureCursor → Prog) : Prog :=
  let next := k (BitVec.addInt a.1 sz.lane.bytes, rotateRegister a.2 1)
  if load then loadStructureLane sz e a.2 (base + a.1) acc next
  else storeStructureLane sz e a.2 (base + a.1) acc next

noncomputable def elementModel (sz : StructureSize) (load : Bool) (base : BitVec 64) (acc : AccessDescriptor) (e : Int)
    (a : StructureCarry sz) : SailM (StructureCarry sz) := do
  let new ← (if load then loadStructureLaneModel sz e a.2.2 (base + a.1) acc
    else storeStructureLaneModel sz e a.2.2 (base + a.1) acc : SailM (BitVec sz.bits))
  pure (BitVec.addInt a.1 sz.lane.bytes, new, fmod_int (a.2.2 + 1) 32)

abbrev TransferReady (load : Bool) (s : State) : Prop := load = true → ReadyBtiStep.ExecutionConfig s.regs

abbrev CursorReady {sz : StructureSize} (load : Bool) (a : StructureCarry sz) (s : State) :=
  registerInRange a.2.2 ∧ TransferReady load s

def structureRegisters (sz : StructureSize) (load : Bool) (base : BitVec 64) (acc : AccessDescriptor)
    (count : Nat) (e : Nat) (a : StructureCursor) (k : StructureCursor → Prog) : Prog :=
  RangeTransfer.program count (fun _ => elementProg sz load base acc e) a k

noncomputable def structureRegistersModel (sz : StructureSize) (load : Bool) (base : BitVec 64) (acc : AccessDescriptor)
    (count : Nat) (e : Int) (a : StructureCarry sz) : SailM (StructureCarry sz) :=
  RangeTransfer.model count (fun _ => elementModel sz load base acc e) a

/-- The repetitions and register count of one structure-transfer opcode. -/
structure StructureShape where
  repeats : Nat
  registers : Nat
  repeatsPositive : 0 < repeats
  registersPositive : 0 < registers

def resetStructureRegister {sz : StructureSize} (a : StructureCarry sz) (rt : Fin 32) : StructureCarry sz :=
  (a.1, a.2.1, rt.val)

def structureElements (sz : StructureSize) (load : Bool) (base : BitVec 64) (acc : AccessDescriptor)
    (registers : Nat) (rt : Fin 32) (offset : BitVec 64) (k : BitVec 64 → Prog) : Prog :=
  RangeTransfer.program sz.elements
    (fun e a rest => structureRegisters sz load base acc registers e (a, rt) (fun cursor => rest cursor.1))
    offset k

noncomputable def structureElementsModel (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (registers : Nat) (rt : Fin 32) (a : StructureCarry sz) : SailM (StructureCarry sz) :=
  RangeTransfer.model sz.elements
    (fun e a => structureRegistersModel sz load base acc registers e (resetStructureRegister a rt)) a

def structureTransfers (sz : StructureSize) (shape : StructureShape) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (rt : Fin 32) (offset : BitVec 64) (k : BitVec 64 → Prog) : Prog :=
  RangeTransfer.program shape.repeats
    (fun r a rest => structureElements sz load base acc shape.registers (rotateRegister rt r) a rest)
    offset k

def sourceIterationRegister (rt : Fin 32) (r : Int) : Fin 32 :=
  ⟨Sail.Int.toNatChecked ((rt.val : Int) + r) % 32, Nat.mod_lt _ (by decide)⟩

noncomputable def structureTransfersModel (sz : StructureSize) (shape : StructureShape) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (rt : Fin 32) (a : StructureCarry sz) : SailM (StructureCarry sz) :=
  RangeTransfer.model shape.repeats
    (fun r a => structureElementsModel sz load base acc shape.registers (sourceIterationRegister rt r) a) a

end IsaWitness.Std.LdstKit
