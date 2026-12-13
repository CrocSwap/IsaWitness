/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdPairExecuteBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexedMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpPairNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpPairNoME

public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
import IsaWitness.ModelIface.Step.Kit.Memory.Internal.AccDesc
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open IsaWitness.Std.UserView.Btt
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Mem IsaWitness.Std.Forms.SimdFpPair
set_option autoImplicit false


namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
open IsaWitness.Std.UserView.Btt IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
    IsaWitness.Std.Exception
open IsaWitness.Std.Translate.Proof

theorem vectorPairSource (mode : VectorPairAddressing) (size : VectorPairSize) (op : MemOp)
    (rn : BitVec 5) (rt rt2 : Fin 32) (offset : BitVec 64) (unknown : Bool) :
    BttKeep (frozenVectorPair mode size op rn rt rt2 offset unknown) := by
  unfold frozenVectorPair
  cases mode.nonTemp
  · simp only [ Bool.false_eq_true, ↓reduceIte]
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_post_idx _ _ _ _ _ _ _
        _ _ _ _
  · simp only [ ↓reduceIte]
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_no_alloc _ _ _ _ _ _ _
        _ _ _ _

theorem vectorPairLoadDecode_btt {real : Type} [SailReal real]
    (word : BitVec 32) (s : State) (step : StepReady s) (decoded : State)
    (controls : AtEL0 decoded) (memCfg : MemReady decoded)
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      (pairDecodeProg mode rn rt rt2 imm opc (featureAt decoded.regs .FEAT_BTI)).run decoded)
    (cfg : ReadyBtiStep.ExecutionConfig decoded.regs)
    (btiInvalid : TakenBtiEdge decoded)
    (btiValid : TakenBtiEdge (vectorPairDecodeState rt rt2 decoded))
    (fp : FpAccessEdge (vectorPairDecodeState rt rt2 decoded))
    (stack : ∀ t, AArch64_CheckFPEnabled () (vectorPairDecodeState rt rt2 decoded) = .ok () t →
      LoadStackEntry rn (vectorPairBaseState mode t))
    (memory : ∀ size t address before, pairSize opc = some size →
      AArch64_CheckFPEnabled () (vectorPairDecodeState rt rt2 decoded) = .ok () t →
      SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
      SimdPairReadOutcomes size.transfer (mode.accessAddress address (pairOffset size imm))
        (vectorPairAccess mode .MemOp_LOAD rn t) before) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 word) s := by
  apply decodeProgram_keepsBtt word s step.off _ decoded dispatch (fun _ => controls.2)
  unfold pairDecodeProg
  cases width : pairSize opc with
  | none => exact eodProgram_keepsBtt _ _ decoded rfl btiInvalid controls cfg.aarch64
      (fun _ => ⟨fun hb => hb, rfl⟩)
  | some size =>
    let flag := featureAt decoded.regs .FEAT_BTI
    let after := vectorPairDecodeState rt rt2 decoded
    have regs : after.regs = decoded.regs := vectorPairDecodeState_regs rt rt2 decoded
    have enabled : featureAt after.regs .FEAT_BTI = flag := by rw [regs]
    have same : BttNotReset decoded.regs → BttNotReset after.regs := fun hb => regs.symm ▸ hb
    have ctl : AtEL0 after := by unfold AtEL0; rw [regs]; exact controls
    have a64 : after.regs.PSTATE.nRW = 0#1 := regs.symm ▸ cfg.aarch64
    have prepared : MemReady after := memReady_regs regs memCfg
    have casesAt (action : PairAction) :
        let body := match action with
          | .transfer unknown => ldrVectorPairProg mode size rn (pairRegister rt) (pairRegister rt2)
              (pairOffset size imm) unknown
          | .undefined => .raise (fun _ => .Error_Undefined ())
          | .stop => .raise (fun _ => .Error_ExceptionTaken ())
        KeepsBtt (EodCases.eodW flag body).run after ∧ NoSee ((EodCases.eodW flag body).run after)
            :=
          by
      apply eodProgram_keepsBtt flag _ after enabled btiValid ctl a64
      intro _
      cases action with
      | transfer unknown =>
        refine ⟨?_, (ldrVectorPair_noME mode size rn _ _ _ unknown after (regs.symm ▸ cfg) fp stack
          (fun t a before pass base => memory size t a before width pass base)).2⟩
        have eq := ldrVectorPair_run mode size rn (pairRegister rt) (pairRegister rt2)
          (pairOffset size imm) unknown after prepared
        intro hb
        rw [← eq]
        exact toKeeps
            (vectorPairSource mode size .MemOp_LOAD rn (pairRegister rt) (pairRegister rt2)
          (pairOffset size imm) unknown) after hb
      | undefined => exact ⟨fun hb => hb, rfl⟩
      | stop => exact ⟨fun hb => hb, rfl⟩
    cases overlap : duplicates rt rt2
    · simp only [pairOverlap, Bool.false_eq_true, ite_false]
      exact keepsAndClean_of_eq
          (by simp only [after, vectorPairDecodeState, overlap, Bool.false_eq_true, ite_false,
                         flag]) same
        (casesAt (.transfer false))
    · have choose := undef_pure (.range 0 2) (by change (0 : Int) ≤ 2; decide)
        (nextLabel 1197 decoded) (bumpState 1197 decoded)
      obtain ⟨rank, draw⟩ := choose
      refine keepsAndClean_of_eq (s := decoded) (t := after) ?_ same (casesAt (pairAction rank))
      simp only [pairOverlap, overlap, ite_true, Prog.run_choose, draw, after,
                 vectorPairDecodeState]
      cases pairAction rank <;> rfl

theorem vectorPairStoreDecode_btt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit}
    (dispatch : BtiStep.DecodeEq encode model form.seeIndex []) (x : F) (s : State)
    (ready : UserReady form s) (step : StepReady s) (source : BttKeep (model x))
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (programRun : ∀ t, MemStep.MemReady t →
      model x t = (vectorPairStoreProgram mode rn rt rt2 imm opc).run t)
    (bti : TakenBtiEdge (loadDecodeState form [] s)) (fp : FpAccessEdge (loadDecodeState form [] s))
    (stack : ∀ t, AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      LoadStackEntry rn (vectorPairBaseState mode t))
    (memory : ∀ size t address before, pairSize opc = some size →
      AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
      SimdPairStoreOutcomes size.transfer (pairRegister rt) (pairRegister rt2)
          (mode.accessAddress address (pairOffset size imm))
        (vectorPairAccess mode .MemOp_STORE rn t) before) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine btt_of_bti_source x s ready step (dispatch real x _ s (BtiStep.ready_see form s ready)) ?_
      source bti
  dsimp only
  intro _
  suffices checked : NoME (model x) (loadDecodeState form [] s) ∧ NoSee
      (model x (loadDecodeState form [] s)) from checked.2
  let decoded := loadDecodeState form [] s
  refine outcomes_of_eq
      (programRun decoded (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))) ?_
  unfold vectorPairStoreProgram
  cases width : pairSize opc with
  | none => exact undefinedProgram_noME decoded
  | some size =>
    exact strVectorPair_noME mode size rn (pairRegister rt) (pairRegister rt2) _ decoded
      (ReadyBtiStep.preparedConfig ready _ _) fp stack
      (fun t a before enabled base => memory size t a before width enabled base)

end IsaWitness.Std.UserView.Decode
end
