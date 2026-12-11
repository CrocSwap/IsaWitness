/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.StoreWitness
public import IsaWitness.Std.Arch.Memory.Internal.AtomicCalls
public import IsaWitness.Std.Arch.Memory.Internal.ExclusivePayload
import IsaWitness.Std.Arch.Memory.Internal.StorePair

public section

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

set_option autoImplicit false

open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
open IsaWitness.Chip.GB10.TranslateScope

namespace IsaWitness.Chip.GB10

/-- CASB on the mapped GB10 fixture exercises both compare outcomes. -/
def atomicWitnessAcc : AccessDescriptor :=
  { scopeAcc with read := true, write := true, atomicop := true, modop := .MemAtomicOp_CAS }

noncomputable def atomicWitnessState : State :=
  { mappedState with mem := mappedState.mem.insert 0x40000000 0#8 }

private theorem memOf_atomicWitnessState : memOf atomicWitnessState = mappedMem := by
  funext pa
  by_cases hpa : pa = 0x40000000
  · subst pa
    change (mappedState.mem.insert 0x40000000 0#8).getD 0x40000000 0#8 = _
    rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getElem?_insert]
    decide +kernel
  · have hm := congrFun memOf_mapped pa
    change (mappedState.mem.insert 0x40000000 0#8).getD pa 0#8 = _
    rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getElem?_insert]
    have hkey : (0x40000000 == pa) = false := beq_eq_false_iff_ne.mpr (Ne.symm hpa)
    rw [hkey, ite_eq_right Bool.false_ne_true, ← Std.ExtHashMap.getD_eq_getD_getElem?]
    exact hm

private theorem atomicMappedInScope : InScope mappedState 0#64 atomicWitnessAcc mappedCfg where
  cfg := mappedCfg_eq
  el0 := rfl
  nonsecure := rfl
  kind := Or.inl rfl
  plain := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  s1on := gb10_inScope_mapped.s1on
  execEL0 := gb10_inScope_mapped.execEL0
  aarch64 := gb10_inScope_mapped.aarch64
  aa64el0 := gb10_inScope_mapped.aa64el0
  noA32 := gb10_inScope_mapped.noA32
  curSS := gb10_inScope_mapped.curSS
  noSPE := gb10_inScope_mapped.noSPE
  debugQuiet := gb10_inScope_mapped.debugQuiet
  descMem := by
    intro a ha i hi
    rw [reads_acc_irrel _ _ (accessOf atomicWitnessAcc true) (accessOf scopeAcc true) _ rfl] at ha
    exact gb10_inScope_mapped.descMem a ha i hi

private theorem atomicWitnessInScope : InScope atomicWitnessState 0#64 atomicWitnessAcc mappedCfg :=
  inScope_transport atomicMappedInScope rfl (by rw [memOf_atomicWitnessState, memOf_mapped]) fun pa present => by
    change ((mappedState.mem.insert 0x40000000 0#8)[pa]?).isSome
    rw [Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · exact present

private def mappedDataLeaf (alt : Alt) : Bool :=
  match alt.outcome with
  | .ok pa .. => (pa == 0x40000000) && alt.update.isNone
  | .fault .. => false

private theorem mappedDataChunk (alt : Alt) (leaf : mappedDataLeaf alt = true) :
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        (∀ i < 1, isMMIO (pa + i) = false) ∧
        pa + 1 < 2 ^ 56 ∧
        ∀ i < 1, ∃ b, (applyUpdate mappedCfg.ee atomicWitnessState.mem alt.update).get? (pa + i) = some b := by
  cases hout : alt.outcome with
  | fault f => simp [mappedDataLeaf, hout] at leaf
  | ok pa attrs ng gp =>
    simp only [mappedDataLeaf, hout, Bool.and_eq_true, beq_iff_eq] at leaf
    obtain ⟨rfl, hu⟩ := leaf
    refine ⟨_, _, _, _, rfl, ?_, by decide, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst i
      decide +kernel
    · intro i hi
      have : i = 0 := by omega
      subst i
      rw [Option.isNone_iff_eq_none.mp hu]
      change ∃ b, (mappedState.mem.insert 0x40000000 0#8)[0x40000000]? = some b
      exact ⟨0#8, by rw [Std.ExtHashMap.getElem?_insert]; rfl⟩

private theorem atomicMemPremises : MemPremises atomicWitnessState :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem atomicBigEndian :
    runVal (BigEndian .AccessType_GPR) atomicWitnessState = some false := by
  decide +kernel

private theorem atomicLeaves :
    (translate mappedCfg (memOf atomicWitnessState) (accessOf atomicWitnessAcc true) 0#64).alts.all
      mappedDataLeaf = true := by
  rw [memOf_atomicWitnessState]
  decide +kernel

private theorem atomicChunks :
    ∀ alt ∈ (translate mappedCfg (memOf atomicWitnessState) (accessOf atomicWitnessAcc true) 0#64).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        Atomic.DataChunk (applyUpdate mappedCfg.ee atomicWitnessState.mem alt.update) pa 1 := by
  intro alt ha
  obtain ⟨pa, attrs, ng, gp, success, regular, _, present⟩ :=
    mappedDataChunk alt (List.all_eq_true.mp atomicLeaves alt ha)
  exact ⟨pa, attrs, ng, gp, success, regular, present⟩

theorem gb10_atomic_call_witness (compare operand : BitVec 8) :
    Runs (Mem.Call.atomic 0#64 compare operand atomicWitnessAcc).run atomicWitnessState
      (Atomic.AtomicPost (n := 1) mappedCfg 0#64 atomicWitnessAcc compare operand atomicWitnessState) :=
  atomicCallPlan_holds atomicWitnessState 0#64 atomicWitnessAcc mappedCfg 1 compare operand
    atomicWitnessInScope ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl rfl) rfl atomicChunks



set_option maxRecDepth 12000

noncomputable def exclusiveWitnessAcc (op : MemOp) (ordered : Bool) : AccessDescriptor :=
  accExLDST0 op ordered false (adDraw atomicWitnessState) atomicWitnessState.regs

private theorem exclusiveGpr (op : MemOp) (ordered : Bool) :
    (exclusiveWitnessAcc op ordered).acctype = .AccessType_GPR := rfl

private theorem exclusiveScope (op : MemOp) (ordered : Bool) :
    InScope atomicWitnessState 0#64 (exclusiveWitnessAcc op ordered) mappedCfg where
  cfg := atomicWitnessInScope.cfg
  el0 := atomicWitnessInScope.execEL0
  nonsecure := (scope_security atomicWitnessInScope).2
  kind := Or.inl (exclusiveGpr op ordered)
  plain := ⟨by change Mem.tmeFlag atomicWitnessState.regs = false; decide +kernel, rfl, rfl, rfl, rfl, rfl⟩
  s1on := atomicWitnessInScope.s1on
  execEL0 := atomicWitnessInScope.execEL0
  aarch64 := atomicWitnessInScope.aarch64
  aa64el0 := atomicWitnessInScope.aa64el0
  noA32 := atomicWitnessInScope.noA32
  curSS := by
    have security := (scope_security atomicWitnessInScope).2
    change runVal (CurrentSecurityState ()) atomicWitnessState = some (Mem.security0 atomicWitnessState.regs)
    rw [security, ← atomicWitnessInScope.nonsecure]
    exact atomicWitnessInScope.curSS
  noSPE := atomicWitnessInScope.noSPE
  debugQuiet := atomicWitnessInScope.debugQuiet
  descMem := by
    intro a ha i hi
    rw [reads_acc_irrel _ _ (accessOf (exclusiveWitnessAcc op ordered) true)
      (accessOf atomicWitnessAcc true) _ rfl] at ha
    exact atomicWitnessInScope.descMem a ha i hi

private theorem exclusiveLeaves (op : MemOp) (ordered : Bool)
    (valid : op = .MemOp_LOAD ∨ op = .MemOp_STORE) :
    (translate mappedCfg (memOf atomicWitnessState) (accessOf (exclusiveWitnessAcc op ordered) true)
      0#64).alts.all mappedDataLeaf = true := by
  rw [memOf_atomicWitnessState]
  rcases valid with rfl | rfl <;> cases ordered <;> decide +kernel

private theorem exclusiveChunks (op : MemOp) (ordered : Bool) (valid : op = .MemOp_LOAD ∨ op = .MemOp_STORE) :
    ∀ alt ∈ (translate mappedCfg (memOf atomicWitnessState)
      (accessOf (exclusiveWitnessAcc op ordered) true) 0#64).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        (∀ i < 1, isMMIO (pa + i) = false) ∧
        pa + 1 < 2 ^ 56 ∧
        ∀ i < 1, ∃ b, (applyUpdate mappedCfg.ee atomicWitnessState.mem alt.update).get? (pa + i) = some b := by
  intro alt ha
  exact mappedDataChunk alt (List.all_eq_true.mp (exclusiveLeaves op ordered valid) alt ha)

/-- An exclusive byte load, with either acquire setting, reads the mapped payload
after the translation's leaf update. -/
theorem gb10_exclusive_load_payload (ordered : Bool) :
    let acc := exclusiveWitnessAcc .MemOp_LOAD ordered
    Runs (Mem.Call.read 0#64 1 acc).run atomicWitnessState
      (ReadPost atomicWitnessState (translate mappedCfg (memOf atomicWitnessState) (accessOf acc true) 0#64)
        mappedCfg.ee 1) := by
  intro acc
  refine alignedGprReadCall (exclusiveScope _ _) rfl atomicMemPremises (Or.inl rfl)
    rfl (by unfold inQuantity16; decide +kernel) atomicBigEndian ?_
  intro alt ha
  obtain ⟨pa, attrs, ng, gp, success, regular, _, present⟩ := exclusiveChunks .MemOp_LOAD ordered (Or.inl rfl) alt ha
  exact ⟨pa, attrs, ng, gp, success, regular, present⟩

/-- The exclusive byte write after a monitor pass, with either release setting. -/
theorem gb10_exclusive_store_payload (ordered : Bool) (value : BitVec 8) :
    let acc := exclusiveWitnessAcc .MemOp_STORE ordered
    Runs (Mem.Call.write 0#64 1 acc value).run atomicWitnessState
      (fun _ t => StorePost atomicWitnessState
        (translate mappedCfg (memOf atomicWitnessState) (accessOf acc true) 0#64) mappedCfg.ee 1 value t) := by
  intro acc
  refine alignedGprWriteCall value (exclusiveScope _ _) rfl rfl atomicMemPremises (Or.inl rfl)
    rfl (by unfold inQuantity16; decide +kernel) atomicBigEndian ?_
  intro alt ha
  obtain ⟨pa, attrs, ng, gp, success, regular, bound, _⟩ := exclusiveChunks .MemOp_STORE ordered (Or.inr rfl) alt ha
  exact ⟨pa, attrs, ng, gp, success, regular, Nat.le_of_lt bound⟩


end IsaWitness.Chip.GB10
