/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
public import IsaWitness.ModelIface.Step.Kit.LoadStore.RegOffset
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubExtend.Extend.Defs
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
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.Forms.AddSubExtend (regValue extendSites kind)

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- On a legal register offset, execution consumes the exact ExtendReg draw sites before the memory
    setup. -/
noncomputable def regOffsetState (s : State) : State := BtiStep.bumpsState extendSites s

def regOffsetValue (Rm : BitVec 5) (ext : ExtendType) (shift : Nat) (s : State) : BitVec 64 :=
  regValue ext shift (rd64 Rm s.regs)

theorem regLoadProg_noME {s : State} (dsz regsz : Nat) (signed : Bool)
    (Rn Rt Rm : BitVec 5) (ext : ExtendType) (shift : Nat)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (stack : LoadStackEntry Rn (loadBaseState 4546 4547 (regOffsetState s)))
    (memory : LoadReadReady Rn (dbytes dsz) (regOffsetValue Rm ext shift s)
      (loadBaseState 4546 4547 (regOffsetState s)) (loadAccess 4546 4547 true (regOffsetState s))) :
    NoME (regLoadProg dsz regsz signed Rn Rt Rm ext shift).run s ∧
      NoSee ((regLoadProg dsz regsz signed Rn Rt Rm ext shift).run s) := by
  apply noME_noSee_of_checked
  simp only [regLoadProg, Prog.run_peek, BtiStep.run_bumps]
  let decoded := regOffsetState s
  let offset := regOffsetValue Rm ext shift s
  unfold LoadReadReady at memory
  have memoryRun (spOK : Rn.toNat = 31 → spBad (loadBaseState 4546 4547 decoded).regs = false) :
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 Rn atRead.regs
      let action :=
        (Mem.Call.read (base + offset) (dbytes dsz) (loadAccess 4546 4547 true decoded)).run
      (∃ data u, action atRead = .ok data u) ∨
        ∃ u, action atRead = .error (.User (.Error_ExceptionTaken ())) u := by
    obtain ⟨_, readReady⟩ := memory spOK
    exact readReady.normalOrFault_ofWidth rfl ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl width
  change Checked
      ((loadProg 4546 4547 dsz regsz signed Rn Rt offset false false false true).run decoded)
  refine loadNoWritebackProg_checked 4546 4547 true dsz regsz signed Rn Rt offset decoded stack ?_
      ?_
  · intro useSP goodSP
    apply checkedOfRead
    simpa only [useSP, ite_true] using memoryRun (fun _ => goodSP)
  · intro useGpr
    apply checkedOfRead
    simpa only [ite_eq_right useGpr]
        using memoryRun (fun impossible => False.elim (useGpr impossible))

theorem regStoreProg_noME {s : State} (dsz : Nat) (Rn Rt Rm : BitVec 5) (ext : ExtendType)
    (shift : Nat)
    (stack : LoadStackEntry Rn (loadBaseState 4546 4547 (regOffsetState s)))
    (memory : StoreWriteReady Rn Rt dsz (regOffsetValue Rm ext shift s)
      (loadBaseState 4546 4547 (regOffsetState s))
          (storeAccess 4546 4547 true (regOffsetState s))) :
    NoME (regStoreProg dsz Rn Rt Rm ext shift).run s ∧
      NoSee ((regStoreProg dsz Rn Rt Rm ext shift).run s) := by
  apply noME_noSee_of_checked
  simp only [regStoreProg, Prog.run_peek, BtiStep.run_bumps]
  let decoded := regOffsetState s
  let offset := regOffsetValue Rm ext shift s
  unfold StoreWriteReady at memory
  change Checked ((storeProg 4546 4547 dsz Rn Rt offset false false false false true).run decoded)
  simp only [storeProg, Prog.run_bump, accGPRProg_run, storeDataProg, wbTail, Bool.false_eq_true,
             ite_false]
  refine baseProg_checked Rn _ (loadBaseState 4546 4547 decoded) stack ?_ ?_
  · intro isSP goodSP
    simp only [Prog.run_peek]
    apply writeAndSample_checked
    simpa only [isSP, ite_true, storeAccess, loadDescriptorState,
                decoded] using memory (fun _ => goodSP)
  · intro isGpr
    simp only [Prog.run_peek]
    apply writeAndSample_checked
    simpa only [ite_eq_right isGpr, storeAccess, loadDescriptorState, decoded]
      using memory (fun impossible => False.elim (isGpr impossible))

/-- Invalid extend options reach EndOfDecode and its undefined edge before the execute draws. -/
noncomputable def regOffsetDecodeState (form : Form) (valid : Bool) (sites : List Nat) (s : State) :
    State :=
  loadDecodeState form (if valid then sites else []) s

theorem regOffsetState_afterDecode (form : Form) (valid : Bool) (sites : List Nat) (s : State) :
    regOffsetState (regOffsetDecodeState form valid sites s) =
      loadDecodeState form ((if valid then sites else []) ++ extendSites) s := by
  simp only [regOffsetState, regOffsetDecodeState, loadDecodeState, BtiStep.bumpsState,
             List.foldl_append]

theorem regOffsetDecode_noME {real : Type} [SailReal real] {form : Form}
    (word : BitVec 32) (s : State) (valid : Bool) (sites : List Nat) (body : Prog)
        (off : Debug.Off s)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      (regDecode valid (featureAt s.regs .FEAT_BTI) sites body).run (loadDecodeState form [] s))
    (bti : TakenBtiEdge (regOffsetDecodeState form valid sites s))
    (ordinary : let after := regOffsetDecodeState form valid sites s
      valid = true → (featureAt after.regs .FEAT_BTI = false ∨ btiFault after = false) →
        NoME body.run after ∧ NoSee (body.run after)) :
    NoME (__DecodeExecute (real := real) .__A64 word) s := by
  let entry := regOffsetDecodeState form valid sites s
  have regs : entry.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have feature : featureAt entry.regs .FEAT_BTI = featureAt s.regs .FEAT_BTI := by rw [regs]; rfl
  let selected := if valid then body else undefProg
  have exactRun : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      (EodCases.eodW (featureAt s.regs .FEAT_BTI) selected).run entry := by
    rw [dispatch]
    cases valid <;>
      simp only [regDecode, selected, entry, regOffsetDecodeState, loadDecodeState,
                 BtiStep.run_bumps,
        Bool.false_eq_true, ite_false, ite_true] <;> rfl
  refine decodeProgram_noME word s off _ entry exactRun
      (eodProgram_noME _ selected entry feature bti ?_)
  intro guard
  cases valid with
  | false => exact noME_noSee_of_checked (by rfl)
  | true => exact ordinary rfl (by rwa [feature])

open Forms.LoadStore.LdrReg in
/-- Actual decoder outcomes for register-offset LDR, including the reserved extend option. -/
theorem ldrReg_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (loadAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regLoadProg (dsz x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_noME (form := form) (encode x) s (x.opt.getLsbD 1) [4548, 4549, 4550] body
      off
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  exact regLoadProg_noME (dsz x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (by unfold dbytes dsz; first | decide | split <;> decide) (stack legal) (memory legal ordinary)

open Forms.LoadStore.LdrbReg in
/-- Actual decoder outcomes for register-offset LDRB, including the reserved extend option. -/
theorem ldrbReg_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (loadAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regLoadProg (dsz x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_noME (form := form) (encode x) s (x.opt.getLsbD 1) [4551, 4552, 4553] body
      off
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  exact regLoadProg_noME (dsz x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (by unfold dbytes dsz; first | decide | split <;> decide) (stack legal) (memory legal ordinary)

open Forms.LoadStore.LdrhReg in
/-- Actual decoder outcomes for register-offset LDRH, including the reserved extend option. -/
theorem ldrhReg_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (loadAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regLoadProg (dsz x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_noME (form := form) (encode x) s (x.opt.getLsbD 1) [4554, 4555, 4556] body
      off
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  exact regLoadProg_noME (dsz x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (by unfold dbytes dsz; first | decide | split <;> decide) (stack legal) (memory legal ordinary)

open Forms.LoadStore.LdrsbReg in
/-- Actual decoder outcomes for register-offset LDRSB, including the reserved extend option. -/
theorem ldrsbReg_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (loadAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regLoadProg (dsz x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_noME (form := form) (encode x) s (x.opt.getLsbD 1) [4557, 4558, 4559] body
      off
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  exact regLoadProg_noME (dsz x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (by unfold dbytes dsz; first | decide | split <;> decide) (stack legal) (memory legal ordinary)

open Forms.LoadStore.LdrshReg in
/-- Actual decoder outcomes for register-offset LDRSH, including the reserved extend option. -/
theorem ldrshReg_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (loadAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regLoadProg (dsz x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_noME (form := form) (encode x) s (x.opt.getLsbD 1) [4560, 4561, 4562] body
      off
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  exact regLoadProg_noME (dsz x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (by unfold dbytes dsz; first | decide | split <;> decide) (stack legal) (memory legal ordinary)

open Forms.LoadStore.LdrswReg in
/-- Actual decoder outcomes for register-offset LDRSW, including the reserved extend option. -/
theorem ldrswReg_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (loadAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regLoadProg (dsz x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_noME (form := form) (encode x) s (x.opt.getLsbD 1) [4563, 4564, 4565] body
      off
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  exact regLoadProg_noME (dsz x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (by unfold dbytes dsz; first | decide | split <;> decide) (stack legal) (memory legal ordinary)

open Forms.LoadStore.StrReg in
/-- Actual decoder outcomes for register-offset STR, including the reserved extend option. -/
theorem strReg_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (storeAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regStoreProg (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_noME (form := form) (encode x) s (x.opt.getLsbD 1) [4569, 4570, 4571] body
      off
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  exact regStoreProg_noME (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (stack legal) (memory legal ordinary)

open Forms.LoadStore.StrbReg in
/-- Actual decoder outcomes for register-offset STRB, including the reserved extend option. -/
theorem strbReg_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (storeAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regStoreProg (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_noME (form := form) (encode x) s (x.opt.getLsbD 1) [4572, 4573, 4574] body
      off
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  exact regStoreProg_noME (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (stack legal) (memory legal ordinary)

open Forms.LoadStore.StrhReg in
/-- Actual decoder outcomes for register-offset STRH, including the reserved extend option. -/
theorem strhReg_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (storeAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regStoreProg (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_noME (form := form) (encode x) s (x.opt.getLsbD 1) [4575, 4576, 4577] body
      off
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  exact regStoreProg_noME (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (stack legal) (memory legal ordinary)

end IsaWitness.Std.UserView.Decode
end
