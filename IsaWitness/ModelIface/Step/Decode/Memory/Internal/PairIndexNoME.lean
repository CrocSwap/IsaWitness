/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexNoME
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

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem
    IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- The actual memory action of the LSE2 pair-load body after the base is selected. -/
def PairIndexLoadReady (Rn : BitVec 5) (dsz : Nat) (offset : BitVec 64) (post : Bool)
    (atBase : State) (acc : AccessDescriptor) : Prop :=
  let atRead := if Rn.toNat = 31 then spCheckState atBase else atBase
  let base := if Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 Rn atRead.regs
  (Rn.toNat = 31 → spBad atBase.regs = false) →
    (∃ value final, Mem_read__2 (if !post then base + offset else base) (pbytes2 dsz) acc true
     false atRead = .ok value final) ∨
      ∃ final, Mem_read__2 (if !post then base + offset else base) (pbytes2 dsz) acc true false
          atRead =
        .error (.User (.Error_ExceptionTaken ())) final

private theorem setPairAndWriteback_checked (dsz : Nat) (rtU : Bool) (Rt Rt2 : BitVec 5)
    (d1 d2 : BitVec dsz) (Rn : BitVec 5) (wb wbU : Bool) (address : BitVec 64) (s : State) :
    Checked ((setPair dsz false rtU Rt Rt2 d1 d2 (wbTail Rn wb wbU address)).run s) := by
  have sample (t : State) : Checked ((wbTail Rn wb wbU address).run t) :=
    wbTail_checked Rn wb wbU address t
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

private theorem pairReadAndWriteback_checked (dsz : Nat) (rtU : Bool) (Rt Rt2 : BitVec 5)
    (va address : BitVec 64) (Rn : BitVec 5) (wb wbU : Bool) (acc : AccessDescriptor) (s : State)
    (width : pbytes2 dsz = 8 ∨ pbytes2 dsz = 16)
    (read : (∃ value u, Mem_read__2 va (pbytes2 dsz) acc true false s = .ok value u) ∨
      ∃ u, Mem_read__2 va (pbytes2 dsz) acc true false s = .error (.User (.Error_ExceptionTaken ()))
          u) :
    Checked ((.call (fun _ => .mem (.readP va (pbytes2 dsz) acc true)) (fun full =>
      bigEndProg fun be => setPair dsz false rtU Rt Rt2
        (halves dsz be (Sail.BitVec.castWidth full)).1
        (halves dsz be (Sail.BitVec.castWidth full)).2
            (wbTail Rn wb wbU address)) : Prog).run s) := by
  let body (full : BitVec (pbytes2 dsz * 8)) := bigEndProg fun be => setPair dsz false rtU Rt Rt2
    (halves dsz be (Sail.BitVec.castWidth full)).1 (halves dsz be (Sail.BitVec.castWidth full)).2
        (wbTail Rn wb wbU address)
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
    exact setPairAndWriteback_checked _ _ _ _ _ _ _ _ _ _ _
  · exact checkedOfTaken (state := final) (by simp only [Functor.map, EStateM.map, bind,
                                                         EStateM.bind, error])

theorem pairIndexLoadProg_checked (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64)
    (tag rtU post wb wbU : Bool) (s : State) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (width : pbytes2 dsz = 8 ∨ pbytes2 dsz = 16)
    (stack : LoadStackEntry Rn (pairBaseState s))
    (memory : PairIndexLoadReady Rn dsz offset post (pairBaseState s) (pairLoadAccess tag s)) :
    Checked ((pairLoadProg dsz false Rn Rt Rt2 offset post wb wbU rtU tag).run s) := by
  unfold PairIndexLoadReady at memory
  simp only [pairLoadProg, Prog.run_bump, accGPRProg_run, Bool.not_false, Bool.and_true]
  refine baseProg_checked Rn _ (pairBaseState s) stack ?_ ?_
  · intro usesSP good
    simp only [Prog.run_test, pairSpState_regs, lse, ite_true]
    apply pairReadAndWriteback_checked _ _ _ _ _ _ _ _ _ _ _ width
    simpa only [usesSP, ite_true, pairLoadAccess, pairBaseState, loadAccess, loadDescriptorState,
                spCheckState, skipState_regs, loadBaseState_regs, bump_regs]
      using memory (fun _ => good)
  · intro usesGpr
    simp only [Prog.run_test, pairBaseState_regs, lse, ite_true]
    apply pairReadAndWriteback_checked _ _ _ _ _ _ _ _ _ _ _ width
    simpa only [ite_eq_right usesGpr, pairLoadAccess, pairBaseState, loadAccess,
                loadDescriptorState, spCheckState, skipState_regs, loadBaseState_regs, bump_regs]
      using memory (fun h => False.elim (usesGpr h))



/-- The pair store consumes an UNKNOWN draw for each source affected by writeback overlap. -/
def pairStoreDataState (Rn Rt Rt2 : BitVec 5) (rtU : Bool) (s : State) : State :=
  let first := if rtU && Rt.toNat == Rn.toNat then bumpState 6 s else s
  if rtU && Rt2.toNat == Rn.toNat then bumpState 6 first else first

theorem pairStoreDataState_regs (Rn Rt Rt2 : BitVec 5) (rtU : Bool) (s : State) :
    (pairStoreDataState Rn Rt Rt2 rtU s).regs = s.regs := by
  unfold pairStoreDataState
  dsimp only
  split <;> split <;> rfl

/-- The actual pre- or post-indexed pair store after either register-source choice. -/
def PairIndexStoreReady (Rn Rt Rt2 : BitVec 5) (dsz : Nat) (offset : BitVec 64) (post rtU : Bool)
    (atBase : State) (acc : AccessDescriptor) : Prop :=
  let baseRead := if Rn.toNat = 31 then spCheckState atBase else atBase
  let base := if Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 Rn baseRead.regs
  let atWrite := bigEndState (bumpState 4459 (pairStoreDataState Rn Rt Rt2 rtU baseRead))
  (Rn.toNat = 31 → spBad atBase.regs = false) →
    ∀ value : BitVec (pbytes2 dsz * 8),
      (∃ final, Mem_set__2 (if !post then base + offset else base) (pbytes2 dsz) acc true false
       value atWrite = .ok () final) ∨
      ∃ final, Mem_set__2 (if !post then base + offset else base) (pbytes2 dsz) acc true false value
          atWrite =
        .error (.User (.Error_ExceptionTaken ())) final

private theorem storeSource_checked (dsz : Nat) (Rt : BitVec 5) (unknown : Bool)
    (k : BitVec dsz → Prog) (s : State)
    (next : ∀ value, Checked ((k value).run (if unknown then bumpState 6 s else s))) :
    Checked ((storeDataProg dsz Rt unknown k).run s) := by
  cases unknown
  · simp only [storeDataProg, Bool.false_eq_true, ite_false, Prog.run_peek]
    exact next _
  · simp only [storeDataProg, ite_true, Prog.run_choose]
    let choice := Undef.bits (Sail.Int.toNatChecked (dsz : Int))
    obtain ⟨v, draw⟩ := undef_pure choice (by trivial) (nextLabel 6 s) (bumpState 6 s)
    rw [show (Undef.bits (Sail.Int.toNatChecked (dsz : Int))) = choice from rfl, draw]
    exact next _

private theorem pairWriteback_checked {n : Nat} {s : State} (va : BitVec 64)
    (acc : AccessDescriptor)
    (value : BitVec (n * 8)) (Rn : BitVec 5) (address : BitVec 64)
    (write : (∃ u, Mem_set__2 va n acc true false value s = .ok () u) ∨
      ∃ u, Mem_set__2 va n acc true false value s = .error (.User (.Error_ExceptionTaken ())) u) :
    Checked ((.call (fun _ => .mem (.writeP va n acc true value))
              (fun _ => wbTail Rn true false address) : Prog).run s) :=
      by
  change Checked (((Mem_set__1 va n acc true value : SailM Unit) >>= fun _ =>
                   (wbTail Rn true false address).run) s)
  unfold Mem_set__1
  simp only [Sail.BitVec.castWidth_eq]
  rcases write with ⟨u, completed⟩ | ⟨u, taken⟩
  · rw [bind_okS completed]
    exact wbTail_checked _ _ _ _ _
  · exact checkedOfTaken (state := u) (by simp only [bind, EStateM.bind, taken])

private theorem pairIndexStoreAccess_checked (dsz : Nat) (Rn Rt Rt2 : BitVec 5)
    (base offset : BitVec 64)
    (post rtU : Bool) (acc : AccessDescriptor) (s : State)
        (lse : featureAt s.regs .FEAT_LSE2 = true)
    (write : let atWrite := bigEndState (bumpState 4459 (pairStoreDataState Rn Rt Rt2 rtU s))
      ∀ value : BitVec (pbytes2 dsz * 8),
        (∃ final, Mem_set__2 (if !post then base + offset else base) (pbytes2 dsz) acc true false
         value atWrite = .ok () final) ∨
        ∃ final, Mem_set__2 (if !post then base + offset else base) (pbytes2 dsz) acc true false
            value atWrite =
          .error (.User (.Error_ExceptionTaken ())) final) :
    Checked ((storeDataProg dsz Rt (rtU && Rt.toNat == Rn.toNat) fun d1 =>
      storeDataProg dsz Rt2 (rtU && Rt2.toNat == Rn.toNat) fun d2 =>
      .test (fun t => featureAt t.regs .FEAT_LSE2)
        (.bump 4459 <| bigEndProg fun be =>
          .call (fun _ => .mem (.writeP (if !post then base + offset else base) (pbytes2 dsz) acc true
              (Sail.BitVec.castWidth (pairFull dsz be d1 d2)))) fun _ =>
            wbTail Rn true false (base + offset))
        (.call (fun _ => .mem (.write (BitVec.addInt (if !post then base + offset else base) 0) (pbytes dsz) acc
            (Sail.BitVec.castWidth d1))) fun _ =>
         .call (fun _ => .mem (.write (BitVec.addInt (if !post then base + offset else base)
                                       (pbytes dsz)) (pbytes dsz) acc
            (Sail.BitVec.castWidth d2))) fun _ => wbTail Rn true false (base + offset))).run s) :=
            by
  apply storeSource_checked
  intro d1
  apply storeSource_checked
  intro d2
  have feature : featureAt (pairStoreDataState Rn Rt Rt2 rtU s).regs .FEAT_LSE2 = true := by
    rw [pairStoreDataState_regs]
    exact lse
  simp only [Prog.run_test]
  change Checked
      ((if featureAt (pairStoreDataState Rn Rt Rt2 rtU s).regs .FEAT_LSE2 = true then _ else _) )
  rw [ite_eq_left feature]
  simp only [Prog.run_bump, bigEndProg, Prog.run_skip, Prog.run_peek]
  exact pairWriteback_checked _ _ _ _ _ (write _)

set_option maxHeartbeats 1200000 in
theorem pairIndexStoreProg_checked (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64)
    (tag post rtU : Bool) (s : State) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : LoadStackEntry Rn (pairBaseState s))
    (memory : PairIndexStoreReady Rn Rt Rt2 dsz offset post rtU (pairBaseState s)
     (pairStoreAccess tag s)) :
    Checked ((pairStoreProg dsz Rn Rt Rt2 offset post true false rtU tag).run s) := by
  unfold PairIndexStoreReady at memory
  simp only [pairStoreProg, Prog.run_bump, accGPRProg_run]
  refine baseProg_checked Rn _ (pairBaseState s) stack ?_ ?_
  · intro usesSP good
    refine pairIndexStoreAccess_checked dsz Rn Rt Rt2 _ offset post rtU _ _ ?_ ?_
    · rw [pairSpState_regs]; exact lse
    · simpa only [usesSP, ite_true, pairStoreAccess, pairBaseState, storeAccess,
        loadDescriptorState, spCheckState, skipState_regs, loadBaseState_regs, bump_regs]
            using memory (fun _ => good)
  · intro usesGpr
    refine pairIndexStoreAccess_checked dsz Rn Rt Rt2 _ offset post rtU _ _ ?_ ?_
    · rw [pairBaseState_regs]; exact lse
    · simpa only [ite_eq_right usesGpr, pairStoreAccess, pairBaseState, storeAccess,
        loadDescriptorState, spCheckState, skipState_regs, loadBaseState_regs, bump_regs]
        using memory (fun h => False.elim (usesGpr h))


private theorem choiceRange_noME (site : Nat) (upper : Int) (valid : 0 ≤ upper) (s : State)
    (body : Int → Prog)
    (checked : ∀ value, NoME (body value).run (bumpState site s) ∧ NoSee
     ((body value).run (bumpState site s))) :
    NoME (Prog.choose site (.range 0 upper) body).run s ∧
      NoSee ((Prog.choose site (.range 0 upper) body).run s) := by
  let choice : Undef Int := .range 0 upper
  have safe : choice.Safe := valid
  obtain ⟨value, draw⟩ := undef_pure choice safe (nextLabel site s) (bumpState site s)
  have actual : (Prog.choose site (.range 0 upper) body).run s = (body value).run (bumpState site s)
      :=
    by
    rw [Prog.run_choose, show (Undef.range 0 upper) = choice from rfl, draw]
  exact outcomes_of_eq actual (checked value)

private theorem pairIndexNop_noME (b : Bool) (s : State) (feature : featureAt s.regs .FEAT_BTI = b)
    (bti : TakenBtiEdge s) : NoME (EodCases.eodW b nopProg).run s ∧
      NoSee ((EodCases.eodW b nopProg).run s) :=
  eodProgram_noME b nopProg s feature bti (fun _ => noME_noSee_of_checked (by rfl))

private theorem pairIndexUndef_noME (b : Bool) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = b)
    (bti : TakenBtiEdge s) : NoME (EodCases.eodW b undefProg).run s ∧
      NoSee ((EodCases.eodW b undefProg).run s) :=
  eodProgram_noME b undefProg s feature bti (fun _ => noME_noSee_of_checked (by rfl))

private theorem ldpOverlap_noME (b overlap : Bool) (body : Bool → Prog) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = b)
    (bti : TakenBtiEdge (indexedEodState 1197 overlap s))
    (execute : ∀ rtU, let cut := indexedEodState 1197 overlap s
      b = false ∨ btiFault cut = false → NoME (body rtU).run cut ∧ NoSee ((body rtU).run cut)) :
    NoME (ldpOverlap b overlap body).run s ∧ NoSee ((ldpOverlap b overlap body).run s) := by
  let cut := indexedEodState 1197 overlap s
  have flag : featureAt cut.regs .FEAT_BTI = b := by rw [indexedEodState_regs]; exact feature
  cases overlap
  · exact eodProgram_noME b _ s feature bti (execute false)
  · simp only [ldpOverlap, ite_true]
    apply choiceRange_noME _ _ (by decide)
    intro value
    generalize Sail.Int.toNatChecked value = rank
    rcases rank with _ | _ | rank
    · exact pairIndexNop_noME b cut flag bti
    · exact pairIndexUndef_noME b cut flag bti
    · exact eodProgram_noME b _ cut flag bti (execute true)

theorem pairIndexOverlap_noME (b overlapWB overlapPair : Bool) (body : Bool → Bool → Bool → Prog)
    (s : State)
    (feature : featureAt s.regs .FEAT_BTI = b)
    (earlyBti : TakenBtiEdge (indexedEodState 1208 overlapWB s))
    (bodyBti : TakenBtiEdge (indexedEodState 1197 overlapPair (indexedEodState 1208 overlapWB s)))
    (execute : ∀ rtU wbU wb, let cut := indexedEodState 1197 overlapPair (indexedEodState 1208 overlapWB s)
      b = false ∨ btiFault cut = false → NoME (body rtU wbU wb).run cut ∧ NoSee
          ((body rtU wbU wb).run cut)) :
    NoME (pairOverlapLD b overlapWB overlapPair true body).run s ∧
      NoSee ((pairOverlapLD b overlapWB overlapPair true body).run s) := by
  let wbCut := indexedEodState 1208 overlapWB s
  have flag : featureAt wbCut.regs .FEAT_BTI = b := by rw [indexedEodState_regs]; exact feature
  have bodyPath (wbU wb : Bool) :=
    ldpOverlap_noME b overlapPair (fun rtU => body rtU wbU wb) wbCut flag bodyBti
        (fun rtU => execute rtU wbU wb)
  cases overlapWB
  · exact bodyPath false true
  · simp only [pairOverlapLD, ite_true]
    apply choiceRange_noME _ _ (by decide)
    intro value
    generalize Sail.Int.toNatChecked value = rank
    rcases rank with _ | _ | _ | rank
    · exact pairIndexNop_noME b wbCut flag earlyBti
    · exact pairIndexUndef_noME b wbCut flag earlyBti
    · exact bodyPath true true
    · exact bodyPath false false


/-- The pair-load execution branch performs the register-overlap draw after the writeback choice. -/
def pairIndexLoadEntry (overlapWB overlapPair : Bool) (s : State) : State :=
  indexedEodState 1197 overlapPair (indexedEodState 1208 overlapWB s)

theorem pairIndexLoadEntry_regs (overlapWB overlapPair : Bool) (s : State) :
    (pairIndexLoadEntry overlapWB overlapPair s).regs = s.regs := by
  unfold pairIndexLoadEntry
  rw [indexedEodState_regs, indexedEodState_regs]

open Forms.LoadStore.LdpPost in
/-- Actual post-indexed LDP, with both writeback and destination-overlap choices. -/
theorem ldpPost_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      LoadStackEntry x.Rn (pairBaseState cut))
    (memory : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        PairIndexLoadReady x.Rn (dsz x) (offset x) true (pairBaseState cut)
            (pairLoadAccess (tc x) cut))
    (earlyBti : TakenBtiEdge (indexedEodState 1208 (ovWB x) (loadDecodeState form [] s)))
    (bodyBti : TakenBtiEdge (pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [] s
  let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) after
  let flag := featureAt s.regs .FEAT_BTI
  let body rtU wbU wb := pairLoadProg (dsz x) false x.Rn x.Rt x.Rt2 (offset x) true wb wbU rtU
      (tc x)
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have feature : featureAt after.regs .FEAT_BTI = flag := by rw [regs]; rfl
  have featureCut : featureAt cut.regs .FEAT_BTI = flag := by
    rw [pairIndexLoadEntry_regs]
    exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (pairOverlapLD flag (ovWB x) (ovLDP x) true body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (pairIndexOverlap_noME flag _ _ body after feature earlyBti bodyBti ?_)
  intro rtU wbU wb
  dsimp only
  intro ordinary
  apply noME_noSee_of_checked
  exact pairIndexLoadProg_checked (dsz x) x.Rn x.Rt x.Rt2 (offset x) (tc x) rtU true wb wbU cut
    (by rw [pairIndexLoadEntry_regs, regs]; exact lse) (by unfold dsz; split <;> decide)
    stack (memory (by rwa [featureCut]))

open Forms.LoadStore.StpPre in
/-- Actual pre-indexed STP, with the model's UNKNOWN writeback-overlap inputs. -/
theorem stpPre_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      LoadStackEntry x.Rn (pairBaseState cut))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        PairIndexStoreReady x.Rn x.Rt x.Rt2 (dsz x) (offset x) false rtU (pairBaseState cut)
          (pairStoreAccess (tc x) cut))
    (bti : TakenBtiEdge (indexedEodState 1209 (ovST x) (loadDecodeState form [] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [] s
  let cut := indexedEodState 1209 (ovST x) after
  let flag := featureAt s.regs .FEAT_BTI
  let body rtU := pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) false true false rtU (tc x)
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have feature : featureAt after.regs .FEAT_BTI = flag := by rw [regs]; rfl
  have featureCut : featureAt cut.regs .FEAT_BTI = flag := by
    rw [indexedEodState_regs]
    exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (ovST x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (storeIndexOverlap_noME flag _ body after feature bti ?_)
  intro rtU
  dsimp only
  intro ordinary
  apply noME_noSee_of_checked
  exact pairIndexStoreProg_checked (dsz x) x.Rn x.Rt x.Rt2 (offset x) (tc x) false rtU cut
    (by rw [indexedEodState_regs, regs]; exact lse) stack (memory rtU (by rwa [featureCut]))

open Forms.LoadStore.LdpPre in
/-- Actual pre-indexed LDP, with both writeback and destination-overlap choices. -/
theorem ldpPre_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      LoadStackEntry x.Rn (pairBaseState cut))
    (memory : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        PairIndexLoadReady x.Rn (dsz x) (offset x) false (pairBaseState cut)
            (pairLoadAccess (tc x) cut))
    (earlyBti : TakenBtiEdge (indexedEodState 1208 (ovWB x) (loadDecodeState form [] s)))
    (bodyBti : TakenBtiEdge (pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [] s
  let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) after
  let flag := featureAt s.regs .FEAT_BTI
  let body rtU wbU wb := pairLoadProg (dsz x) false x.Rn x.Rt x.Rt2 (offset x) false wb wbU rtU
      (tc x)
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have feature : featureAt after.regs .FEAT_BTI = flag := by rw [regs]; rfl
  have featureCut : featureAt cut.regs .FEAT_BTI = flag := by
    rw [pairIndexLoadEntry_regs]
    exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (pairOverlapLD flag (ovWB x) (ovLDP x) true body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (pairIndexOverlap_noME flag _ _ body after feature earlyBti bodyBti ?_)
  intro rtU wbU wb
  dsimp only
  intro ordinary
  apply noME_noSee_of_checked
  exact pairIndexLoadProg_checked (dsz x) x.Rn x.Rt x.Rt2 (offset x) (tc x) rtU false wb wbU cut
    (by rw [pairIndexLoadEntry_regs, regs]; exact lse) (by unfold dsz; split <;> decide)
    stack (memory (by rwa [featureCut]))

open Forms.LoadStore.StpPost in
/-- Actual post-indexed STP, with the model's UNKNOWN writeback-overlap inputs. -/
theorem stpPost_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      LoadStackEntry x.Rn (pairBaseState cut))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        PairIndexStoreReady x.Rn x.Rt x.Rt2 (dsz x) (offset x) true rtU (pairBaseState cut)
          (pairStoreAccess (tc x) cut))
    (bti : TakenBtiEdge (indexedEodState 1209 (ovST x) (loadDecodeState form [] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [] s
  let cut := indexedEodState 1209 (ovST x) after
  let flag := featureAt s.regs .FEAT_BTI
  let body rtU := pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) true true false rtU (tc x)
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have feature : featureAt after.regs .FEAT_BTI = flag := by rw [regs]; rfl
  have featureCut : featureAt cut.regs .FEAT_BTI = flag := by
    rw [indexedEodState_regs]
    exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (ovST x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (storeIndexOverlap_noME flag _ body after feature bti ?_)
  intro rtU
  dsimp only
  intro ordinary
  apply noME_noSee_of_checked
  exact pairIndexStoreProg_checked (dsz x) x.Rn x.Rt x.Rt2 (offset x) (tc x) true rtU cut
    (by rw [indexedEodState_regs, regs]; exact lse) stack (memory rtU (by rwa [featureCut]))


end IsaWitness.Std.UserView.Decode
end
