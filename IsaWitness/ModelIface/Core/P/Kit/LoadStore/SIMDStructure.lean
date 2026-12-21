/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDStructure.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDStructure.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDStructureModel

@[expose] public noncomputable section

/-! ASIMD access, descriptor and base setup for a multiple-structure transfer. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

private theorem structureReady (s : State) (ready : MemReady s) : ReadyBtiStep.ExecutionConfig
    s.regs :=
  ⟨ready.el0, ready.nRW, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩

private theorem memReady_same {s t : State} (ready : MemReady s) (same : t.regs = s.regs) : MemReady
    t := by
  constructor <;> rw [same]
  · exact ready.el0
  · exact ready.nRW
  · exact ready.noAArch32Above
  · exact ready.aa64el0
  · exact ready.securityEncoding
  · exact ready.implementationParameters

private theorem structureBody_run (sz : StructureSize) (shape : StructureShape) (load : Bool)
    (rn : BitVec 5) (rt : Fin 32) (s : State) (ready : MemReady s) :
    structureBodyModel sz shape load rn rt s =
      (BtiStep.bumps [4362, 4363, 4364] <|
        accASIMDProg (structureOp load) false (rn.toNat != 31) fun acc =>
        baseProg rn fun base =>
            structureTransfers sz shape load base acc rt 0#64 (fun _ => speSIMDFPTail)).run s := by
  let drawn := bumpState 4364 (bumpState 4363 (bumpState 4362 s))
  let out := skipState (accVectorSites drawn.regs) (bumpState 769 drawn)
  have kept : out.regs = s.regs := by simp only [out, drawn, skipState_regs, bump_regs]
  have desc := createAccDescASIMD_run (structureOp load) false (rn.toNat != 31) drawn
    (memReady_same ready (by simp only [drawn, bump_regs]))
  simp only [structureBodyModel, Bind.bind, EStateM.bind, occLabel_run, BtiStep.bumps, List.foldr,
    Prog.run_bump, accASIMDProg_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
        PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure]
  change _ = (baseProg rn _).run out
  simp only [drawn] at desc
  rw [desc]
  apply vectorBase_runWith rn _ _ out (memReady_same ready kept)
  intro base t same
  rw [show sourceStructureTransfers sz shape (structureOp load) base _ rt _ =
      structureTransfersModel sz shape load base _ rt _ from sourceStructureTransfers_eq sz shape
          load base _ rt _]
  exact structureTransfers_run sz shape load base _ rt _ _ _ t
    (fun _ => structureReady t (memReady_same ready (same.trans kept))) (fun _ u _ =>
        speSIMDFPTail_run u)

theorem structure_run (sz : StructureSize) (shape : StructureShape) (load : Bool) (rn : BitVec 5)
    (rt : Fin 32)
    (s : State) (ready : MemReady s) :
    structureModel sz shape load rn rt s = (structureProg sz shape load rn rt).run s := by
  rw [structureProg, ← checkAdvSimd_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold structureModel CheckFPAdvSIMDEnabled64
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err out => simp only [Bind.bind, EStateM.bind, h]
  | ok value out =>
    cases value
    have kept := checkAdvSimd_regs s out ready.el0 ready.noAArch32Above ready.aa64el0 h
    simp only [Bind.bind, EStateM.bind, h]
    exact structureBody_run sz shape load rn rt out (memReady_same ready kept)

private theorem structureSeed (width : Nat) (label : ChoiceLabel) :
    ((Sail.BitVec.castWidth (m := width)) <$> undefined_bitvector_at label (Sail.Int.toNatChecked
        (width : Int))) =
      undefined_bitvector_at label width := by
  rw [map_eq_pure_bind]
  change (undefined_bitvector_at label width >>= fun v => pure (Sail.BitVec.castWidth v)) = _
  simp only [Sail.BitVec.castWidth_eq, bind_pure]

theorem frozenStructure_eq (sz : StructureSize) (shape : StructureShape) (load : Bool) (rn : BitVec
    5)
    (rt : Fin 32) (unused : Int) :
    execute_aarch64_instrs_memory_vector_multiple_no_wb sz.bits sz.elements sz.lane.bits unused
      (structureOp load) rn.toNat false shape.repeats shape.registers rt.val (rn.toNat != 31) false
          =
      structureModel sz shape load rn rt := by
  obtain ⟨q, lane⟩ := sz
  cases lane <;>
    simp only [execute_aarch64_instrs_memory_vector_multiple_no_wb, structureModel,
        structureBodyModel,
      sourceStructureTransfers, vectorBaseModel, structureSeed, bind_assoc,
      pure_bind, bind_pure, bind_pure_unit, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] <;> rfl



end IsaWitness.Std.LdstKit
