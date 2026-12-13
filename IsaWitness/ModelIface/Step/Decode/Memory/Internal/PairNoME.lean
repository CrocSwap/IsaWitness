/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.LoadStore.Pair
public import IsaWitness.ModelIface.Arch.Interface.Defs.LoadStore.Pair.Defs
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
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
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

/-- The base-register read begins after the pair decoder's descriptor draws. -/
def pairBaseState (s : State) : State := loadBaseState 4457 4458 (bumpState 4456 s)

theorem pairBaseState_regs (s : State) : (pairBaseState s).regs = s.regs :=
  (loadBaseState_regs 4457 4458 (bumpState 4456 s)).trans (bump_regs 4456 s)

def pairStoreAccess (tag : Bool) (s : State) : AccessDescriptor :=
  storeAccess 4457 4458 tag (bumpState 4456 s)

def pairLoadAccess (tag : Bool) (s : State) : AccessDescriptor :=
  loadAccess 4457 4458 tag (bumpState 4456 s)

theorem pairSpState_regs (s : State) : (spCheckState (pairBaseState s)).regs = s.regs := by
  simp only [spCheckState, skipState_regs, bump_regs, pairBaseState_regs]

/-- The actual memory-state and payload of an LSE2 pair store. -/
def PairStoreReady (Rn Rt Rt2 : BitVec 5) (dsz : Nat) (offset : BitVec 64)
    (atBase : State) (acc : AccessDescriptor) : Prop :=
  let baseRead := if Rn.toNat = 31 then spCheckState atBase else atBase
  let base := if Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 Rn baseRead.regs
  let atWrite := bigEndState (bumpState 4459 baseRead)
  let value := Sail.BitVec.castWidth (m := pbytes2 dsz * 8)
    (pairFull dsz (bigEnd atWrite.regs) (storeData dsz Rt baseRead.regs)
     (storeData dsz Rt2 baseRead.regs))
  (Rn.toNat = 31 → spBad atBase.regs = false) →
    (∃ final, Mem_set__2 (base + offset) (pbytes2 dsz) acc true false value atWrite = .ok () final)
        ∨
      ∃ final, Mem_set__2 (base + offset) (pbytes2 dsz) acc true false value atWrite =
        .error (.User (.Error_ExceptionTaken ())) final

private theorem pairWriteAndSample_checked {n : Nat} {s : State} (va : BitVec 64)
    (acc : AccessDescriptor) (value : BitVec (n * 8))
    (write : (∃ u, Mem_set__2 va n acc true false value s = .ok () u) ∨
      ∃ u, Mem_set__2 va n acc true false value s = .error (.User (.Error_ExceptionTaken ())) u) :
    Checked ((.call (fun _ => .mem (.writeP va n acc true value)) (fun _ => speTail) : Prog).run
             s) :=
      by
  change Checked (((Mem_set__1 va n acc true value : SailM Unit) >>= fun _ => speTail.run) s)
  unfold Mem_set__1
  simp only [Sail.BitVec.castWidth_eq]
  rcases write with ⟨u, completed⟩ | ⟨u, taken⟩
  · rw [bind_okS completed]
    simp only [speTail, Prog.run_test]
    split <;> simp only [Prog.run_setRegs, Prog.run_done] <;> trivial
  · exact checkedOfTaken (state := u) (by simp only [bind, EStateM.bind, taken])

set_option maxHeartbeats 1500000 in
theorem pairStoreProg_checked (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64)
    (tag : Bool) (s : State) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : LoadStackEntry Rn (pairBaseState s))
    (memory : PairStoreReady Rn Rt Rt2 dsz offset (pairBaseState s) (pairStoreAccess tag s)) :
    Checked ((pairStoreProg dsz Rn Rt Rt2 offset false false false false tag).run s) := by
  unfold PairStoreReady at memory
  simp only [pairStoreProg, Prog.run_bump, accGPRProg_run, Bool.false_and, storeDataProg, wbTail,
    Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
  refine baseProg_checked Rn _ (pairBaseState s) stack ?_ ?_
  · intro usesSP good
    simp only [Prog.run_peek, Prog.run_test, pairSpState_regs, lse, ite_true, Prog.run_bump,
               bigEndProg,
      Prog.run_skip, Prog.run_peek]
    apply pairWriteAndSample_checked
    simpa only [PairStoreReady, usesSP, ite_true, pairStoreAccess, pairBaseState, storeAccess,
      loadDescriptorState, bigEndState, spCheckState, skipState_regs, loadBaseState_regs, bump_regs]
          using memory (fun _ => good)
  · intro usesGpr
    simp only [Prog.run_peek, Prog.run_test, pairBaseState_regs, lse, ite_true, Prog.run_bump,
               bigEndProg,
      Prog.run_skip, Prog.run_peek]
    apply pairWriteAndSample_checked
    simpa only [PairStoreReady, ite_eq_right usesGpr, pairStoreAccess, pairBaseState, storeAccess,
      loadDescriptorState, bigEndState, spCheckState, skipState_regs, loadBaseState_regs, bump_regs]
          using memory (fun h => False.elim (usesGpr h))

open Forms.LoadStore.StpOffset in
/-- The actual signed-offset pair store, including its BTI and stack entries. -/
theorem stpOffset_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : LoadStackEntry x.Rn (pairBaseState (loadDecodeState form [] s)))
    (memory : let decoded := loadDecodeState form [] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        PairStoreReady x.Rn x.Rt x.Rt2 (dsz x) (offset x) (pairBaseState decoded)
            (pairStoreAccess (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [] s
  let b := featureAt s.regs .FEAT_BTI
  let code := pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) false false false false (tc x)
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have feature : featureAt after.regs .FEAT_BTI = b := by rw [regs]; rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (EodCases.eodW b code).run after := by
    rw [decode_eq b real x _ s ready rfl]
    rfl
  refine decodeProgram_noME _ s off _ after dispatch (eodProgram_noME b code after feature bti ?_)
  intro ordinary
  apply noME_noSee_of_checked
  exact pairStoreProg_checked (dsz x) x.Rn x.Rt x.Rt2 (offset x) (tc x) after
    (by rw [regs]; exact lse) stack (memory (by rwa [feature]))


/-- The actual memory action of the LSE2 pair-load body after the base is selected. -/
def PairLoadReady (Rn : BitVec 5) (dsz : Nat) (offset : BitVec 64)
    (atBase : State) (acc : AccessDescriptor) : Prop :=
  let atRead := if Rn.toNat = 31 then spCheckState atBase else atBase
  let base := if Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 Rn atRead.regs
  (Rn.toNat = 31 → spBad atBase.regs = false) →
    (∃ value final, Mem_read__2 (base + offset) (pbytes2 dsz) acc true false atRead = .ok value
     final) ∨
      ∃ final, Mem_read__2 (base + offset) (pbytes2 dsz) acc true false atRead =
        .error (.User (.Error_ExceptionTaken ())) final

private theorem setPairAndSample_checked (dsz : Nat) (rtU : Bool) (Rt Rt2 : BitVec 5)
    (d1 d2 : BitVec dsz) (s : State) :
    Checked ((setPair dsz false rtU Rt Rt2 d1 d2 speTail).run s) := by
  have sample (t : State) : Checked (speTail.run t) := by
    simp only [speTail, Prog.run_test]
    split <;> simp only [Prog.run_setRegs, Prog.run_done] <;> trivial
  cases rtU
  · simp only [setPair, Bool.false_eq_true, ite_false, setX, Prog.run_setRegs]
    apply sample
  · simp only [setPair, ite_true, Prog.run_choose]
    let choice := Undef.bits (Sail.Int.toNatChecked (dsz : Int))
    obtain ⟨v, draw⟩ := undef_pure choice (by trivial) (nextLabel 6 s) (bumpState 6 s)
    obtain ⟨w, draw2⟩ :=
      undef_pure choice (by trivial) (nextLabel 6 (bumpState 6 s)) (bumpState 6 (bumpState 6 s))
    change choice.run (nextLabel 6 s) (bumpState 6 s) = _ at draw
    rw [show (Undef.bits (Sail.Int.toNatChecked (dsz : Int))) = choice from rfl, draw]
    dsimp only
    rw [draw2]
    simp only [setX, Prog.run_setRegs]
    apply sample

private theorem pairReadAndSample_checked (dsz : Nat) (rtU : Bool) (Rt Rt2 : BitVec 5)
    (va : BitVec 64) (acc : AccessDescriptor) (s : State)
    (width : pbytes2 dsz = 8 ∨ pbytes2 dsz = 16)
    (read : (∃ value u, Mem_read__2 va (pbytes2 dsz) acc true false s = .ok value u) ∨
      ∃ u, Mem_read__2 va (pbytes2 dsz) acc true false s = .error (.User (.Error_ExceptionTaken ()))
          u) :
    Checked ((.call (fun _ => .mem (.readP va (pbytes2 dsz) acc true)) (fun full =>
      bigEndProg fun be => setPair dsz false rtU Rt Rt2
        (halves dsz be (Sail.BitVec.castWidth full)).1
        (halves dsz be (Sail.BitVec.castWidth full)).2 speTail) : Prog).run s) := by
  let body (full : BitVec (pbytes2 dsz * 8)) := bigEndProg fun be => setPair dsz false rtU Rt Rt2
    (halves dsz be (Sail.BitVec.castWidth full)).1 (halves dsz be (Sail.BitVec.castWidth full)).2
        speTail
  change Checked (((Mem_read__1 va (pbytes2 dsz) acc true) >>= fun v => (body v).run) s)
  have sizeOK : ArmFull.assert (((((pbytes2 dsz == 1) || (pbytes2 dsz == 2)) ||
      (pbytes2 dsz == 4)) || (pbytes2 dsz == 8)) || (pbytes2 dsz == 16))
      "sail-inputs/03-v8_base.sail:28184.48-28184.49" s = .ok () s := by
    rcases width with h | h <;> rw [h] <;> rfl
  unfold Mem_read__1
  dsimp only
  rw [bind_assoc, bind_okS sizeOK]
  rcases read with ⟨value, final, completed⟩ | ⟨final, error⟩
  · have mapped : (Sail.BitVec.castWidth <$> Mem_read__2 va (pbytes2 dsz) acc true false) s =
        .ok value final :=
          by simp only [Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
    rw [bind_okS mapped]
    simp only [body, bigEndProg, Prog.run_bump, Prog.run_skip, Prog.run_peek]
    exact setPairAndSample_checked _ _ _ _ _ _ _
  · exact checkedOfTaken (state := final) (by simp only [Functor.map, EStateM.map, bind,
                                                         EStateM.bind, error])

theorem pairLoadProg_checked (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64)
    (tag rtU : Bool) (s : State) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (width : pbytes2 dsz = 8 ∨ pbytes2 dsz = 16)
    (stack : LoadStackEntry Rn (pairBaseState s))
    (memory : PairLoadReady Rn dsz offset (pairBaseState s) (pairLoadAccess tag s)) :
    Checked ((pairLoadProg dsz false Rn Rt Rt2 offset false false false rtU tag).run s) := by
  unfold PairLoadReady at memory
  simp only [pairLoadProg, Prog.run_bump, accGPRProg_run, wbTail, Bool.false_eq_true, ite_false,
    Bool.not_false, ite_true, Bool.and_true]
  refine baseProg_checked Rn _ (pairBaseState s) stack ?_ ?_
  · intro usesSP good
    simp only [Prog.run_test, pairSpState_regs, lse, ite_true]
    apply pairReadAndSample_checked _ _ _ _ _ _ _ width
    simpa only [usesSP, ite_true, pairLoadAccess, pairBaseState, loadAccess, loadDescriptorState,
                spCheckState, skipState_regs, loadBaseState_regs, bump_regs]
      using memory (fun _ => good)
  · intro usesGpr
    simp only [Prog.run_test, pairBaseState_regs, lse, ite_true]
    apply pairReadAndSample_checked _ _ _ _ _ _ _ width
    simpa only [ite_eq_right usesGpr, pairLoadAccess, pairBaseState, loadAccess,
                loadDescriptorState, spCheckState, skipState_regs, loadBaseState_regs, bump_regs]
      using memory (fun h => False.elim (usesGpr h))

open Forms.LoadStore.LdpOffset in
/-- The pair-load end-of-decode state includes the register-overlap draw when present. -/
noncomputable def ldpEntryState (x : Fields) (s : State) : State :=
  let decoded := loadDecodeState form [] s
  if ovLDP x then bumpState 1197 decoded else decoded

open Forms.LoadStore.LdpOffset in
/-- The actual signed-offset pair load, including the equal-destination decoder outcomes. -/
theorem ldpOffset_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : LoadStackEntry x.Rn (pairBaseState (ldpEntryState x s)))
    (memory : let cut := ldpEntryState x s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        PairLoadReady x.Rn (dsz x) (offset x) (pairBaseState cut) (pairLoadAccess (tc x) cut))
    (bti : TakenBtiEdge (ldpEntryState x s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [] s
  let cut := ldpEntryState x s
  let b := featureAt s.regs .FEAT_BTI
  let code rtU := pairLoadProg (dsz x) false x.Rn x.Rt x.Rt2 (offset x) false false false rtU (tc x)
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have cutRegs : cut.regs = after.regs := by
    unfold cut ldpEntryState
    split
    · exact bump_regs _ _
    · rfl
  have feature : featureAt cut.regs .FEAT_BTI = b := by rw [cutRegs, regs]; rfl
  have width : pbytes2 (dsz x) = 8 ∨ pbytes2 (dsz x) = 16 := by unfold dsz; split <;> decide
  have live (rtU : Bool) : NoME (EodCases.eodW b (code rtU)).run cut ∧ NoSee
      ((EodCases.eodW b (code rtU)).run cut) :=
    by
    refine eodProgram_noME b _ cut feature bti fun ordinary => noME_noSee_of_checked ?_
    exact pairLoadProg_checked (dsz x) x.Rn x.Rt x.Rt2 (offset x) (tc x) rtU cut
      (by rw [cutRegs, regs]; exact lse) width stack (memory (by rwa [feature]))
  have dispatch := decode_eq b real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off (D b x) after dispatch ?_
  by_cases overlap : ovLDP x = true
  · let chooser : Undef Int := .range 0 2
    have safe : chooser.Safe := by change (0 : Int) ≤ 2; decide
    obtain ⟨v, draw⟩ := undef_pure chooser safe (nextLabel 1197 after) (bumpState 1197 after)
    have atCut : cut = bumpState 1197 after :=
      by simp only [cut, ldpEntryState, overlap, ite_true, after]
    have runEq : (D b x).run after =
        ((match Sail.Int.toNatChecked v with
          | 0 => EodCases.eodW b nopProg
          | 1 => EodCases.eodW b undefProg
          | _ => EodCases.eodW b (code true)).run cut) := by
      simp only [D, ovWB, pairOverlapLD, Bool.false_eq_true, ite_false, ldpOverlap, overlap,
                 ite_true,
        Prog.run_choose, atCut]
      rw [show (Undef.range 0 2) = chooser from rfl, draw]
      rfl
    refine outcomes_of_eq runEq ?_
    cases selected : Sail.Int.toNatChecked v with
    | zero =>
      exact eodProgram_noME b nopProg cut feature bti (fun _ => noME_noSee_of_checked (by rfl))
    | succ k =>
      cases k
      · exact eodProgram_noME b undefProg cut feature bti (fun _ => noME_noSee_of_checked (by rfl))
      · exact live true
  · have atCut : cut = after := by simp only [cut, ldpEntryState, ite_eq_right overlap, after]
    apply outcomes_of_eq (b := (EodCases.eodW b (code false)).run) (t := cut) ?_ (live false)
    simp only [D, ovWB, pairOverlapLD, Bool.false_eq_true, ite_false, ldpOverlap,
               ite_eq_right overlap, atCut, code]

end IsaWitness.Std.UserView.Decode
end
