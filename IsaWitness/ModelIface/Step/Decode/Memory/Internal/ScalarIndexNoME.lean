/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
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

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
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

theorem wbTail_checked (Rn : BitVec 5) (wb wbU : Bool) (address : BitVec 64) (s : State) :
    Checked ((wbTail Rn wb wbU address).run s) := by
  have sample (t : State) : Checked (speTail.run t) := by
    simp only [speTail, Prog.run_test]
    split <;> simp only [Prog.run_setRegs, Prog.run_done] <;> trivial
  have write (value : BitVec 64) (t : State) : Checked ((setBase Rn value speTail).run t) := by
    unfold setBase
    split <;> simp only [setSP, setX, Prog.run_setRegs] <;> apply sample
  cases wb
  · exact sample s
  cases wbU
  · exact write address s
  · simp only [wbTail, ite_true, Prog.run_choose]
    let unknown := Undef.bits (Sail.Int.toNatChecked ((64 : Nat) : Int))
    obtain ⟨v, draw⟩ := undef_pure unknown (by trivial) (nextLabel 6 s) (bumpState 6 s)
    rw [show (Undef.bits (Sail.Int.toNatChecked ((64 : Nat) : Int))) = unknown from rfl, draw]
    exact write (Sail.BitVec.castWidth v) (bumpState 6 s)

private theorem indexReadTail_checked {n : Nat} {s : State} (action : SailM (BitVec n))
    (Rn Rt : BitVec 5) (value : BitVec n → BitVec 64) (wb wbU : Bool) (address : BitVec 64)
    (read : (∃ data u, action s = .ok data u) ∨ ∃ u, action s = .error
     (.User (.Error_ExceptionTaken ())) u) :
    Checked ((action >>= fun d => (setX Rt (value d) (wbTail Rn wb wbU address)).run) s) := by
  rcases read with ⟨data, u, completed⟩ | ⟨u, taken⟩
  · rw [bind_okS completed]
    simp only [setX, Prog.run_setRegs]
    exact wbTail_checked _ _ _ _ _
  · exact checkedOfTaken (state := u) (by simp only [bind, EStateM.bind, taken])

private theorem indexWriteTail_checked {n : Nat} {s : State} (va : BitVec 64)
    (acc : AccessDescriptor) (value : BitVec (n * 8)) (Rn : BitVec 5) (wb : Bool)
        (address : BitVec 64)
    (write : (∃ u, Mem_set__2 va n acc false false value s = .ok () u) ∨
      ∃ u, Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken ())) u) :
    Checked ((.call (fun _ => .mem (.write va n acc value)) (fun _ => wbTail Rn wb false address) :
              Prog).run s) :=
      by
  change Checked (((Mem_set va n acc value : SailM Unit) >>= fun _ =>
                   (wbTail Rn wb false address).run) s)
  unfold Mem_set
  simp only [Sail.BitVec.castWidth_eq]
  rcases write with ⟨u, completed⟩ | ⟨u, taken⟩
  · rw [bind_okS completed]
    exact wbTail_checked _ _ _ _ _
  · exact checkedOfTaken (state := u) (by simp only [bind, EStateM.bind, taken])

/-- The stage-1 and backing premises at the actual pre- or post-indexed load address. -/
def IndexedLoadReadReady (Rn : BitVec 5) (n : Nat) (offset : BitVec 64) (post : Bool)
    (atBase : State) (acc : AccessDescriptor) : Prop :=
  let atRead := if Rn.toNat = 31 then spCheckState atBase else atBase
  let base := if Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 Rn atRead.regs
  (Rn.toNat = 31 → spBad atBase.regs = false) →
    ∃ c, PlainGprReadReady atRead (if post then base else base + offset) n acc c

/-- The actual store may consume a source-register UNKNOWN draw before writing its payload. -/
def IndexedStoreWriteReady (Rn : BitVec 5) (n : Nat) (offset : BitVec 64) (post rtU : Bool)
    (atBase : State) (acc : AccessDescriptor) : Prop :=
  let baseRead := if Rn.toNat = 31 then spCheckState atBase else atBase
  let base := if Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 Rn baseRead.regs
  let atWrite := if rtU then bumpState 6 baseRead else baseRead
  (Rn.toNat = 31 → spBad atBase.regs = false) →
  ∀ value : BitVec (n * 8),
    (∃ final, Mem_set__2 (if post then base else base + offset) n acc false false value atWrite =
     .ok () final) ∨
      ∃ final, Mem_set__2 (if post then base else base + offset) n acc false false value atWrite =
        .error (.User (.Error_ExceptionTaken ())) final

theorem indexLoadProg_noME {s : State} (first second : Nat) (dsz regsz : Nat) (signed : Bool)
    (Rn Rt : BitVec 5) (offset : BitVec 64) (post wb wbU tag : Bool)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (stack : LoadStackEntry Rn (loadBaseState first second s))
    (memory : IndexedLoadReadReady Rn (dbytes dsz) offset post (loadBaseState first second s)
      (loadAccess first second tag s)) :
    NoME (loadProg first second dsz regsz signed Rn Rt offset post wb wbU tag).run s ∧
      NoSee ((loadProg first second dsz regsz signed Rn Rt offset post wb wbU tag).run s) := by
  apply noME_noSee_of_checked
  unfold IndexedLoadReadReady at memory
  have memoryRun (spOK : Rn.toNat = 31 → spBad (loadBaseState first second s).regs = false) :
      let atBase := loadBaseState first second s
      let atRead := if Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 Rn atRead.regs
      let action :=
          (Mem.Call.read (if post then base else base + offset) (dbytes dsz)
           (loadAccess first second tag s)).run
      (∃ data u, action atRead = .ok data u) ∨
        ∃ u, action atRead = .error (.User (.Error_ExceptionTaken ())) u := by
    obtain ⟨_, readReady⟩ := memory spOK
    exact readReady.normalOrFault_ofWidth rfl ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl width
  simp only [loadProg, Prog.run_bump, accGPRProg_run]
  refine baseProg_checked Rn _ (loadBaseState first second s) stack ?_ ?_
  · intro usesSP good
    refine indexReadTail_checked _ _ _ _ _ _ _ ?_
    simpa only [usesSP, ite_true, loadAccess, loadDescriptorState,
                IsaWitness.Std.Call.run] using memoryRun (fun _ => good)
  · intro usesGpr
    refine indexReadTail_checked _ _ _ _ _ _ _ ?_
    simpa only [ite_eq_right usesGpr, loadAccess, loadDescriptorState, IsaWitness.Std.Call.run]
      using memoryRun (fun impossible => False.elim (usesGpr impossible))

private theorem storeDataAndTail_checked (dsz : Nat) (Rn Rt : BitVec 5) (base offset : BitVec 64)
    (post wb rtU : Bool) (acc : AccessDescriptor) (s : State)
    (write : ∀ value : BitVec (dbytes dsz * 8),
      let atWrite := if rtU then bumpState 6 s else s
      (∃ final, Mem_set__2 (if post then base else base + offset) (dbytes dsz) acc false false value atWrite =
        .ok () final) ∨
      ∃ final, Mem_set__2 (if post then base else base + offset) (dbytes dsz) acc false false value
          atWrite =
        .error (.User (.Error_ExceptionTaken ())) final) :
    Checked ((storeDataProg dsz Rt rtU fun d =>
      .call (fun _ => .mem (.write (if post then base else base + offset) (dbytes dsz) acc
        (Sail.BitVec.castWidth d))) fun _ => wbTail Rn wb false (base + offset)).run s) := by
  cases rtU
  · simp only [storeDataProg, Bool.false_eq_true, ite_false, Prog.run_peek]
    exact indexWriteTail_checked _ _ _ _ _ _ (write _)
  · simp only [storeDataProg, ite_true, Prog.run_choose]
    let unknown := Undef.bits (Sail.Int.toNatChecked (dsz : Int))
    obtain ⟨v, draw⟩ := undef_pure unknown (by trivial) (nextLabel 6 s) (bumpState 6 s)
    rw [show (Undef.bits (Sail.Int.toNatChecked (dsz : Int))) = unknown from rfl, draw]
    exact indexWriteTail_checked _ _ _ _ _ _ (write _)

theorem indexStoreProg_noME {s : State} (first second : Nat) (dsz : Nat)
    (Rn Rt : BitVec 5) (offset : BitVec 64) (post wb rtU tag : Bool)
    (stack : LoadStackEntry Rn (loadBaseState first second s))
    (memory : IndexedStoreWriteReady Rn (dbytes dsz) offset post rtU (loadBaseState first second s)
      (storeAccess first second tag s)) :
    NoME (storeProg first second dsz Rn Rt offset post wb false rtU tag).run s ∧
      NoSee ((storeProg first second dsz Rn Rt offset post wb false rtU tag).run s) := by
  apply noME_noSee_of_checked
  unfold IndexedStoreWriteReady at memory
  simp only [storeProg, Prog.run_bump, accGPRProg_run]
  refine baseProg_checked Rn _ (loadBaseState first second s) stack ?_ ?_
  · intro usesSP good
    apply storeDataAndTail_checked
    simpa only [usesSP, ite_true, storeAccess, loadDescriptorState] using memory (fun _ => good)
  · intro usesGpr
    apply storeDataAndTail_checked
    simpa only [ite_eq_right usesGpr, storeAccess, loadDescriptorState]
      using memory (fun impossible => False.elim (usesGpr impossible))


/-- The EOD action starts after the constrained writeback-overlap choice when the registers overlap.
    -/
def indexedEodState (site : Nat) (overlap : Bool) (s : State) : State :=
  if overlap then bumpState site s else s

theorem indexedEodState_regs (site : Nat) (overlap : Bool) (s : State) :
    (indexedEodState site overlap s).regs = s.regs := by
  unfold indexedEodState
  split
  · exact bump_regs _ _
  · rfl

theorem loadIndexOverlap_noME (b overlap : Bool) (body : Bool → Bool → Prog) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = b)
    (bti : TakenBtiEdge (indexedEodState 1208 overlap s))
    (execute : ∀ wb wbU, let cut := indexedEodState 1208 overlap s
      b = false ∨ btiFault cut = false → NoME (body wb wbU).run cut ∧ NoSee
          ((body wb wbU).run cut)) :
    NoME (wbOverlapLD b overlap body).run s ∧ NoSee ((wbOverlapLD b overlap body).run s) := by
  let cut := indexedEodState 1208 overlap s
  have flag : featureAt cut.regs .FEAT_BTI = b := by rw [indexedEodState_regs]; exact feature
  have runBody (wb wbU : Bool) := eodProgram_noME b (body wb wbU) cut flag bti (execute wb wbU)
  cases overlap
  · exact runBody true false
  · let choice : Undef Int := .range 0 3
    have valid : choice.Safe := by change (0 : Int) ≤ 3; decide
    obtain ⟨v, draw⟩ := undef_pure choice valid (nextLabel 1208 s) (bumpState 1208 s)
    let selected := match Sail.Int.toNatChecked v with
      | 0 => nopProg
      | 1 => undefProg
      | 2 => body true true
      | _ => body false false
    have result : (wbOverlapLD b true body).run s = (EodCases.eodW b selected).run cut := by
      simp only [wbOverlapLD, ite_true, Prog.run_choose]
      rw [show (Undef.range 0 3) = choice from rfl, draw]
      dsimp only [selected, cut, indexedEodState, ite_true]
      generalize Sail.Int.toNatChecked v = rank
      rcases rank with _ | _ | _ | rank <;> rfl
    refine outcomes_of_eq result ?_
    have selectedLive (k : Nat) :
        NoME (EodCases.eodW b (match k with
          | 0 => nopProg | 1 => undefProg | 2 => body true true | _ => body false false)).run cut ∧
        NoSee ((EodCases.eodW b (match k with
          | 0 => nopProg | 1 => undefProg | 2 => body true true | _ => body false false)).run cut)
          := by
      rcases k with _ | _ | _ | k
      · exact eodProgram_noME b nopProg cut flag bti (fun _ => noME_noSee_of_checked (by rfl))
      · exact eodProgram_noME b undefProg cut flag bti (fun _ => noME_noSee_of_checked (by rfl))
      · exact runBody true true
      · exact runBody false false
    exact selectedLive (Sail.Int.toNatChecked v)

theorem storeIndexOverlap_noME (b overlap : Bool) (body : Bool → Prog) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = b)
    (bti : TakenBtiEdge (indexedEodState 1209 overlap s))
    (execute : ∀ rtU, let cut := indexedEodState 1209 overlap s
      b = false ∨ btiFault cut = false → NoME (body rtU).run cut ∧ NoSee ((body rtU).run cut)) :
    NoME (wbOverlapST b overlap body).run s ∧ NoSee ((wbOverlapST b overlap body).run s) := by
  let cut := indexedEodState 1209 overlap s
  have flag : featureAt cut.regs .FEAT_BTI = b := by rw [indexedEodState_regs]; exact feature
  have runBody (rtU : Bool) := eodProgram_noME b (body rtU) cut flag bti (execute rtU)
  cases overlap
  · exact runBody false
  · let choice : Undef Int := .range 0 3
    have valid : choice.Safe := by change (0 : Int) ≤ 3; decide
    obtain ⟨v, draw⟩ := undef_pure choice valid (nextLabel 1209 s) (bumpState 1209 s)
    let selected := match Sail.Int.toNatChecked v with
      | 0 => body false
      | 1 => nopProg
      | 2 => undefProg
      | _ => body true
    have result : (wbOverlapST b true body).run s = (EodCases.eodW b selected).run cut := by
      simp only [wbOverlapST, ite_true, Prog.run_choose]
      rw [show (Undef.range 0 3) = choice from rfl, draw]
      dsimp only [selected, cut, indexedEodState, ite_true]
      generalize Sail.Int.toNatChecked v = rank
      rcases rank with _ | _ | _ | rank <;> rfl
    refine outcomes_of_eq result ?_
    have selectedLive (k : Nat) :
        NoME (EodCases.eodW b (match k with
          | 0 => body false | 1 => nopProg | 2 => undefProg | _ => body true)).run cut ∧
        NoSee ((EodCases.eodW b (match k with
          | 0 => body false | 1 => nopProg | 2 => undefProg | _ => body true)).run cut) := by
      rcases k with _ | _ | _ | k
      · exact runBody false
      · exact eodProgram_noME b nopProg cut flag bti (fun _ => noME_noSee_of_checked (by rfl))
      · exact eodProgram_noME b undefProg cut flag bti (fun _ => noME_noSee_of_checked (by rfl))
      · exact runBody true
    exact selectedLive (Sail.Int.toNatChecked v)


open Forms.LoadStore.LdrImmPost in
/-- Actual post-indexed LDR, including the writeback-overlap outcomes. -/
theorem ldrPost_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) true (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4465, 4466, 4467] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (loadIndexOverlap_noME flag _ body after feature bti ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  exact indexLoadProg_noME 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))

open Forms.LoadStore.LdrImmPre in
/-- Actual pre-indexed LDR, including the writeback-overlap outcomes. -/
theorem ldrPre_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) false (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4468, 4469, 4470] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (loadIndexOverlap_noME flag _ body after feature bti ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  exact indexLoadProg_noME 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))

open Forms.LoadStore.LdrbImmPost in
/-- Actual post-indexed LDRB, including the writeback-overlap outcomes. -/
theorem ldrbPost_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) true (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4474, 4475, 4476] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (loadIndexOverlap_noME flag _ body after feature bti ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  exact indexLoadProg_noME 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))

open Forms.LoadStore.LdrbImmPre in
/-- Actual pre-indexed LDRB, including the writeback-overlap outcomes. -/
theorem ldrbPre_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) false (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4477, 4478, 4479] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (loadIndexOverlap_noME flag _ body after feature bti ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  exact indexLoadProg_noME 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))

open Forms.LoadStore.StrImmPost in
/-- Actual post-indexed STR, including the UNKNOWN source and writeback-overlap outcomes. -/
theorem strPost_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s))))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedStoreWriteReady x.Rn (dbytes (dsz x)) (offset x) true rtU
            (loadBaseState 4463 4464 cut)
          (storeAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4519, 4520, 4521] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1209 (overlap x) after
  let body rtU := storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) true true false rtU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (storeIndexOverlap_noME flag _ body after feature bti ?_)
  intro rtU
  dsimp only
  intro ordinary
  exact indexStoreProg_noME 4463 4464 (dsz x) x.Rn x.Rt (offset x) true true rtU true
    stack (memory rtU (by rwa [atCut]))

open Forms.LoadStore.StrImmPre in
/-- Actual pre-indexed STR, including the UNKNOWN source and writeback-overlap outcomes. -/
theorem strPre_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s))))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedStoreWriteReady x.Rn (dbytes (dsz x)) (offset x) false rtU
            (loadBaseState 4463 4464 cut)
          (storeAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4522, 4523, 4524] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1209 (overlap x) after
  let body rtU := storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) false true false rtU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (storeIndexOverlap_noME flag _ body after feature bti ?_)
  intro rtU
  dsimp only
  intro ordinary
  exact indexStoreProg_noME 4463 4464 (dsz x) x.Rn x.Rt (offset x) false true rtU true
    stack (memory rtU (by rwa [atCut]))

open Forms.LoadStore.StrbImmPost in
/-- Actual post-indexed STRB, including the UNKNOWN source and writeback-overlap outcomes. -/
theorem strbPost_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s))))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedStoreWriteReady x.Rn (dbytes (dsz x)) (offset x) true rtU
            (loadBaseState 4463 4464 cut)
          (storeAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4528, 4529, 4530] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1209 (overlap x) after
  let body rtU := storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) true true false rtU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (storeIndexOverlap_noME flag _ body after feature bti ?_)
  intro rtU
  dsimp only
  intro ordinary
  exact indexStoreProg_noME 4463 4464 (dsz x) x.Rn x.Rt (offset x) true true rtU true
    stack (memory rtU (by rwa [atCut]))

open Forms.LoadStore.StrbImmPre in
/-- Actual pre-indexed STRB, including the UNKNOWN source and writeback-overlap outcomes. -/
theorem strbPre_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s))))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedStoreWriteReady x.Rn (dbytes (dsz x)) (offset x) false rtU
            (loadBaseState 4463 4464 cut)
          (storeAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4531, 4532, 4533] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1209 (overlap x) after
  let body rtU := storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) false true false rtU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (storeIndexOverlap_noME flag _ body after feature bti ?_)
  intro rtU
  dsimp only
  intro ordinary
  exact indexStoreProg_noME 4463 4464 (dsz x) x.Rn x.Rt (offset x) false true rtU true
    stack (memory rtU (by rwa [atCut]))

open Forms.LoadStore.LdrhImmPost in
/-- Actual post-indexed LDRH, including the writeback-overlap outcomes. -/
theorem ldrhPost_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) true (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4483, 4484, 4485] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (loadIndexOverlap_noME flag _ body after feature bti ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  exact indexLoadProg_noME 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))

open Forms.LoadStore.LdrhImmPre in
/-- Actual pre-indexed LDRH, including the writeback-overlap outcomes. -/
theorem ldrhPre_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) false (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4486, 4487, 4488] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (loadIndexOverlap_noME flag _ body after feature bti ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  exact indexLoadProg_noME 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))

open Forms.LoadStore.LdrsbImmPost in
/-- Actual post-indexed LDRSB, including the writeback-overlap outcomes. -/
theorem ldrsbPost_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) true (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4492, 4493, 4494] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb wbU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (loadIndexOverlap_noME flag _ body after feature bti ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  exact indexLoadProg_noME 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))

open Forms.LoadStore.LdrsbImmPre in
/-- Actual pre-indexed LDRSB, including the writeback-overlap outcomes. -/
theorem ldrsbPre_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) false (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4495, 4496, 4497] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (loadIndexOverlap_noME flag _ body after feature bti ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  exact indexLoadProg_noME 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false wb wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))

open Forms.LoadStore.LdrshImmPost in
/-- Actual post-indexed LDRSH, including the writeback-overlap outcomes. -/
theorem ldrshPost_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) true (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4501, 4502, 4503] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb wbU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (loadIndexOverlap_noME flag _ body after feature bti ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  exact indexLoadProg_noME 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))

open Forms.LoadStore.LdrswImmPost in
/-- Actual post-indexed LDRSW, including the writeback-overlap outcomes. -/
theorem ldrswPost_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) true (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4510, 4511, 4512] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb wbU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (loadIndexOverlap_noME flag _ body after feature bti ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  exact indexLoadProg_noME 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))

open Forms.LoadStore.LdrswImmPre in
/-- Actual pre-indexed LDRSW, including the writeback-overlap outcomes. -/
theorem ldrswPre_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) false (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4513, 4514, 4515] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (loadIndexOverlap_noME flag _ body after feature bti ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  exact indexLoadProg_noME 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false wb wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))

open Forms.LoadStore.StrhImmPost in
/-- Actual post-indexed STRH, including the UNKNOWN source and writeback-overlap outcomes. -/
theorem strhPost_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s))))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedStoreWriteReady x.Rn (dbytes (dsz x)) (offset x) true rtU
            (loadBaseState 4463 4464 cut)
          (storeAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4537, 4538, 4539] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1209 (overlap x) after
  let body rtU := storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) true true false rtU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (storeIndexOverlap_noME flag _ body after feature bti ?_)
  intro rtU
  dsimp only
  intro ordinary
  exact indexStoreProg_noME 4463 4464 (dsz x) x.Rn x.Rt (offset x) true true rtU true
    stack (memory rtU (by rwa [atCut]))

open Forms.LoadStore.StrhImmPre in
/-- Actual pre-indexed STRH, including the UNKNOWN source and writeback-overlap outcomes. -/
theorem strhPre_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s))))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedStoreWriteReady x.Rn (dbytes (dsz x)) (offset x) false rtU
            (loadBaseState 4463 4464 cut)
          (storeAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s))) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4540, 4541, 4542] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1209 (overlap x) after
  let body rtU := storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) false true false rtU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ after dispatch
      (storeIndexOverlap_noME flag _ body after feature bti ?_)
  intro rtU
  dsimp only
  intro ordinary
  exact indexStoreProg_noME 4463 4464 (dsz x) x.Rn x.Rt (offset x) false true rtU true
    stack (memory rtU (by rwa [atCut]))

end IsaWitness.Std.UserView.Decode
end
