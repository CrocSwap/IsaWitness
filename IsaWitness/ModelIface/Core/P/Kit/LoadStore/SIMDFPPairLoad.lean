/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPPairLoad.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPPairLoad.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPPairStore
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPVectorWriteFrame

@[expose] public noncomputable section

/-! Exact data access and register updates for the SIMD/FP pair load. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.MemStep IsaWitness.Std.UserView IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

theorem readVectorPair_run (size : VectorTransferSize) (address : BitVec 64) (acc :
    AccessDescriptor)
    (m : BitVec size.bits → BitVec size.bits → SailM Unit) (k : BitVec size.bits → BitVec size.bits
        → Prog)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs)
    (after : ∀ left right t, ReadyBtiStep.ExecutionConfig t.regs → m left right t = (k left
        right).run t) :
    readVectorPairModel size address acc m s = (readVectorPair size address acc k).run s := by
  rw [readVectorPair, Prog.run_call]
  unfold readVectorPairModel
  cases left : Mem_read (BitVec.addInt address 0) size.bytes acc s with
  | error e t => simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, left]
  | ok v t =>
    simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, left, Prog.run_call]
    cases right : Mem_read (BitVec.addInt address (size.bytes : Int)) size.bytes acc t with
    | error e out => simp only [Call.run, Mem.Call.run, right]
    | ok w out =>
      simp only [Call.run, Mem.Call.run, right]
      have first := read_ok_execConfig (.mem (.read (BitVec.addInt address 0) size.bytes acc))
        (Or.inl rfl) s v t left ready
      have second := read_ok_execConfig (.mem (.read (BitVec.addInt address (size.bytes : Int))
          size.bytes acc))
        (Or.inl rfl) t w out right first
      exact after v w out second

private theorem unknownBits_model (n : Nat) :
    __UNKNOWN_bits n = (do
      let label ← occLabel 6
      undefined_bitvector_at label n : SailM (BitVec n)) := by
  unfold __UNKNOWN_bits
  simp only [map_eq_pure_bind, bind_assoc]
  change (do
    let label ← occLabel 6
    let value ← undefined_bitvector_at label n
    pure (Sail.BitVec.castWidth value : BitVec n) : SailM (BitVec n)) = _
  simp only [Sail.BitVec.castWidth_eq, bind_pure]

theorem pairUnknown_run (size : VectorTransferSize) (unknown : Bool) (left right : BitVec size.bits)
    (m : BitVec size.bits → BitVec size.bits → SailM Unit) (k : BitVec size.bits → BitVec size.bits
        → Prog)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs)
    (after : ∀ v w t, ReadyBtiStep.ExecutionConfig t.regs → m v w t = (k v w).run t) :
    pairUnknownModel size unknown left right m s = (pairUnknown size unknown left right k).run s :=
        by
  cases unknown
  · exact after left right s ready
  · have cfg : ReadyBtiStep.ExecutionConfig (bumpState 6 (bumpState 6 s)).regs := ready
    simp only [pairUnknown, pairUnknownModel, Bool.true_eq, ↓reduceIte, unknownBits_model,
      bind_assoc, Undef.run, Prog.run_choose, Bind.bind, EStateM.bind, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, Pure.pure, EStateM.pure]
    exact after _ _ _ cfg

theorem writeVectorPair_run (rt rt2 : Fin 32) {bits : Nat} (valid : SimdReg.Width bits) (v w :
    BitVec bits)
    (m : SailM Unit) (k : Prog) (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs)
    (after : ∀ t, ReadyBtiStep.ExecutionConfig t.regs → m t = k.run t) :
    writeVectorPairModel rt rt2 v w m s = (writeVectorPair rt rt2 v w k).run s := by
  rw [writeVectorPair, Prog.thenProg_run]
  unfold writeVectorPairModel
  simp only [Bind.bind, EStateM.bind]
  rw [← SimdReg.writeV_run rt valid (fun _ => v) s ready]
  cases first : V_set rt.val bits v s with
  | error e t => simp only [Bind.bind, EStateM.bind, first]
  | ok a t =>
    cases a
    simp only [Bind.bind, EStateM.bind, first, Prog.thenProg_run]
    have tReady := vectorSet_ok_execConfig rt.val bits v s t first ready
    rw [← SimdReg.writeV_run rt2 valid (fun _ => w) t tReady]
    cases second : V_set rt2.val bits w t with
    | error e out => simp only [second]
    | ok value out =>
      cases value
      simp only [second]
      exact after out (vectorSet_ok_execConfig rt2.val bits w t out second tReady)

theorem ldrVectorPair_lower (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5)
    (rt rt2 : Fin 32)
    (offset : BitVec 64) (unknown : Bool) (s : State) (ready : MemReady s) :
    ldrVectorPairModel mode size rn rt rt2 offset unknown s =
      (ldrVectorPairProg mode size rn rt rt2 offset unknown).run s := by
  have cfg : ReadyBtiStep.ExecutionConfig s.regs :=
    ⟨ready.el0, ready.nRW, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩
  unfold ldrVectorPairModel ldrVectorPairProg
  refine pairPrefix_run mode size .MemOp_LOAD rn _ _ s ready (fun acc base t agree => ?_)
  refine readVectorPair_run _ _ acc _ _ t (agree.symm ▸ cfg) (fun left right out ready' => ?_)
  refine pairUnknown_run _ _ left right _ _ out ready' (fun v w mid midReady => ?_)
  refine writeVectorPair_run rt rt2 size.transfer.width v w _ _ mid midReady (fun final
      finalReady => ?_)
  exact vectorPairExit_run mode rn (base + offset) final (fun _ => finalReady.el0)


end IsaWitness.Std.LdstKit
