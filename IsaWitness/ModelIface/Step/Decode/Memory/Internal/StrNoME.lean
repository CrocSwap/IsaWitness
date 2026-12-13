/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Effects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Reads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Reads.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Writeback.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.MemStep IsaWitness.Std.UserView IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- The exact GPR descriptor of a store before any stack check or data access. -/
def storeAccess (first second : Nat) (tag : Bool) (s : State) : AccessDescriptor :=
  let atDescriptor := loadDescriptorState first second s
  accGPR0 .MemOp_STORE false false tag (adDraw atDescriptor) atDescriptor.regs

theorem writeAndSample_checked {n : Nat} {s : State} (va : BitVec 64)
    (acc : AccessDescriptor) (value : BitVec (n * 8))
    (write : (∃ u, Mem_set__2 va n acc false false value s = .ok () u) ∨
      ∃ u, Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken ())) u) :
    Checked ((.call (fun _ => .mem (.write va n acc value)) (fun _ => speTail) : Prog).run s) := by
  change Checked (((Mem_set va n acc value : SailM Unit) >>= fun _ => speTail.run) s)
  unfold Mem_set
  simp only [Sail.BitVec.castWidth_eq]
  rcases write with ⟨u, completed⟩ | ⟨u, taken⟩
  · rw [bind_okS completed]
    simp only [speTail, Prog.run_test]
    split <;> simp only [Prog.run_setRegs, Prog.run_done] <;> trivial
  · exact checkedOfTaken (state := u) (by simp only [bind, EStateM.bind, taken])

/-- The actual write at the address accepted by the non-writeback store. -/
def StoreWriteReady (Rn Rt : BitVec 5) (dsz : Nat) (offset : BitVec 64)
    (atBase : State) (acc : AccessDescriptor) : Prop :=
  let atWrite := if Rn.toNat = 31 then spCheckState atBase else atBase
  let base := if Rn.toNat = 31 then atWrite.regs.SP_EL0 else rd64 Rn atWrite.regs
  let value := Sail.BitVec.castWidth (m := dbytes dsz * 8) (storeData dsz Rt atWrite.regs)
  (Rn.toNat = 31 → spBad atBase.regs = false) →
    (∃ final, Mem_set__2 (base + offset) (dbytes dsz) acc false false value atWrite = .ok () final)
        ∨
      ∃ final, Mem_set__2 (base + offset) (dbytes dsz) acc false false value atWrite =
        .error (.User (.Error_ExceptionTaken ())) final

theorem storeNoWriteback_decode_noME {real : Type} [SailReal real] {form : Form} {s : State}
    {sites : List Nat} {word : BitVec 32} {body : SailM Unit}
    (ready : UserReady form s) (off : Debug.Off s)
    (first second : Nat) (tag : Bool) (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body) (loadDecodeState form sites s))
    (execution : body (loadDecodeState form sites s) =
      (storeProg first second dsz Rn Rt offset false false false false tag).run
          (loadDecodeState form sites s))
    (stack : LoadStackEntry Rn (loadBaseState first second (loadDecodeState form sites s)))
    (memory : let decoded := loadDecodeState form sites s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady Rn Rt dsz offset (loadBaseState first second decoded)
            (storeAccess first second tag decoded))
    (bti : TakenBtiEdge (loadDecodeState form sites s)) :
    NoME (__DecodeExecute (real := real) .__A64 word) s := by
  refine noME_a64_bti_at_of_guard (encode := fun _ => word) (body := fun _ => body)
    () s ready off dispatch ?_ ((takenBtiEdge_iff _).1 bti)
  dsimp only
  intro ordinary
  let decoded := loadDecodeState form sites s
  have leaf := memory ordinary
  unfold StoreWriteReady at leaf
  refine noME_noSee_of_checked (s := decoded) (act := body) ?_
  rw [execution]
  simp only [storeProg, Prog.run_bump, accGPRProg_run, storeDataProg, wbTail, Bool.false_eq_true,
             ite_false]
  refine baseProg_checked Rn _ (loadBaseState first second decoded) stack ?_ ?_
  · intro isSP goodSP
    simp only [Prog.run_peek]
    apply writeAndSample_checked
    simpa only [isSP, ite_true, storeAccess, loadDescriptorState,
                decoded] using leaf (fun _ => goodSP)
  · intro isGpr
    simp only [Prog.run_peek]
    apply writeAndSample_checked
    simpa only [ite_eq_right isGpr, storeAccess, loadDescriptorState,
                decoded] using leaf (fun impossible => False.elim (isGpr impossible))

open Forms.LoadStore.StrImmU in
/-- The exact unsigned-immediate STR decoder and store body. -/
theorem strImmU_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4463 4464 (loadDecodeState form [4525, 4526, 4527] s)))
    (memory : let decoded := loadDecodeState form [4525, 4526, 4527] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (offset x) (loadBaseState 4463 4464 decoded)
          (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4525, 4526, 4527] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine storeNoWriteback_decode_noME (sites := [4525, 4526, 4527]) ready off
    4463 4464 (x.Rn.toNat != 31) (dsz x) x.Rn x.Rt (offset x)
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_ stack memory bti
  have executed := exec_eq x _
      (memReady_decode form.seeIndex [4525, 4526, 4527] (memReady_of ready))
  simpa only [loadDecodeState, execSpec, storeUProg, storeProg, storeDataProg, wbTail,
              Bool.false_eq_true, ite_false] using executed

open Forms.LoadStore.Stur in
/-- The exact signed unscaled STUR decoder and store body. -/
theorem stur_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4637, 4638, 4639] s)))
    (memory : let decoded := loadDecodeState form [4637, 4638, 4639] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (offset x) (loadBaseState 4614 4615 decoded)
          (storeAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4637, 4638, 4639] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4637, 4638, 4639] s
  let code := storeProg 4614 4615 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x)
  let b := featureAt s.regs .FEAT_BTI
  have cfg : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = b := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq b real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapST,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind b code.run code after feature cfg.nRW cfg.aa64el0 rfl).symm
  exact storeNoWriteback_decode_noME (sites := [4637, 4638, 4639]) ready off 4614 4615 (tc x)
    (dsz x) x.Rn x.Rt (offset x) dispatch rfl stack memory bti

end IsaWitness.Std.UserView.Decode
end
