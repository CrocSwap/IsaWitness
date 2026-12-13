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
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BtiNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Generator
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Contracts
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Primitives

import IsaWitness.ModelIface.Step.Kit.Memory.Internal.AccDesc
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.MemStep IsaWitness.Std.Kit.Closure.UserOnly IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

abbrev Checked {α : Type} :=
  @Allowed α (fun _ _ => True) (fun e _ => IsSEE e = false)

theorem checkedOfOk {α : Type} {outcome : EStateM.Result (Sail.Error exception) State α}
    {value : α} {state : State} (normal : outcome = .ok value state) : Checked outcome := by
  rw [normal]
  trivial

theorem checkedOfTaken {α : Type} {outcome : EStateM.Result (Sail.Error exception) State α}
    {state : State} (taken : outcome = .error (.User (.Error_ExceptionTaken ())) state) :
    Checked outcome := by
  rw [taken]
  rfl

theorem noME_noSee_of_checked {α : Type} {act : SailM α} {s : State}
    (h : Checked (act s)) : NoME act s ∧ NoSee (act s) := by
  refine ⟨noME_iff.2 ?_, ?_⟩
  · intro error after outcome
    rw [outcome] at h
    cases error with
    | User reason => exact ⟨reason, rfl⟩
    | _ => exact False.elim h
  · cases outcome : act s with
    | ok => trivial
    | error error after =>
      rw [outcome] at h
      cases error <;> first | trivial | exact h

#user_only_gen ArmFull.Functions.SPESampleGeneralPurposeLoadStore

def loadUModelContinuation {n : Nat} (memory : SailM (BitVec n)) (_ : UserOnly memory)
    (commit : BitVec n → SailM Unit) (_ : ∀ data, UserOnly (commit data)) : SailM Unit := do
  let data ← memory
  commit data
  let sample ← readReg Register.SPESampleInFlight
  if sample then SPESampleGeneralPurposeLoadStore () else pure ()

#user_only_gen IsaWitness.Std.UserView.Decode.loadUModelContinuation

private theorem loadSuffix_checked {n : Nat} (action : SailM (BitVec n)) (s : State)
    (Rt : BitVec 5) (value : BitVec n → BitVec 64) (safe : Checked (action s)) :
    Checked ((action >>= fun data => (setX Rt (value data) speTail).run) s) := by
  let memory : SailM (BitVec n) := fun _ => action s
  have memorySafe : UserOnly memory := by
    apply (userOnly_iff _).2
    intro _ _
    change Allowed _ _ (action s)
    cases eq : action s with
    | ok => trivial
    | error error after =>
      rw [eq] at safe
      cases error <;> first | trivial | exact safe
  let commit (data : BitVec n) := (setX Rt (value data) .done).run
  have commitOk (data : BitVec n) (t : State) :
      commit data t = .ok () {t with regs := Forms.AddSubShift.writeX64 Rt (value data) t.regs} :=
          by
    simp only [commit, setX, Prog.run_setRegs, Prog.run_done]
  have commitSafe (data : BitVec n) : UserOnly (commit data) :=
    ofAlwaysOk fun t => ⟨(), _, commitOk data t⟩
  have generated := (userOnly_iff _).1
    (Auto.IsaWitness.Std.UserView.Decode.loadUModelContinuation memory memorySafe commit commitSafe)
        s trivial
  have sameRun : loadUModelContinuation memory memorySafe commit commitSafe s =
      (action >>= fun data => (setX Rt (value data) speTail).run) s := by
    unfold loadUModelContinuation
    simp only [bind, EStateM.bind, memory]
    split
    · rename_i data state result
      rw [commitOk]
      simp only [setX, Prog.run_setRegs]
      rw [← speTail_run]
      rfl
    · rfl
  rw [sameRun] at generated
  cases eq : action s with
  | ok data state =>
    change Checked (EStateM.bind action _ s)
    simp only [EStateM.bind, eq, setX, Prog.run_setRegs, speTail, Prog.run_test]
    split
    · simp only [Prog.run_done]
      trivial
    · simp only [Prog.run_done]
      trivial
  | error error after =>
    change Checked (EStateM.bind action _ s)
    simp only [EStateM.bind, eq]
    rw [eq] at safe
    cases error with
    | User reason => exact safe
    | _ => simp only [bind, EStateM.bind, eq, Allowed] at generated

theorem baseProg_checked (Rn : BitVec 5) (k : BitVec 64 → Prog) (s : State)
    (check : Rn.toNat = 31 → spBad s.regs = true →
      ∃ u, AArch64_SPAlignmentFault () (spCheckState s) =
        .error (.User (.Error_ExceptionTaken ())) u)
    (stack : Rn.toNat = 31 → spBad s.regs = false →
      Checked ((k (spCheckState s).regs.SP_EL0).run (spCheckState s)))
    (general : Rn.toNat ≠ 31 → Checked ((k (rd64 Rn s.regs)).run s)) :
    Checked ((baseProg Rn k).run s) := by
  unfold baseProg
  by_cases useSP : Rn.toNat = 31
  · simp only [useSP, ite_true]
    have cut : skipState (regime0Sites (bumpState 1352 s).regs ++ [667]) (bumpState 1352 s) =
        spCheckState s := by rw [LdstKit.skipState_append]; rfl
    have regs : (spCheckState s).regs = s.regs := by
      simp [spCheckState, skipState_regs, bump_regs]
    simp only [spCheckProg, Prog.run_bump, Prog.run_skip, cut, Prog.run_test]
    cases bad : spBad s.regs with
    | false =>
      simpa only [regs, bad, Bool.false_eq_true, ite_false, Prog.run_peek] using stack useSP bad
    | true =>
      obtain ⟨u, taken⟩ := check useSP bad
      simp only [regs, bad, ite_true, Prog.run_call, Call.run, Exc.run]
      exact checkedOfTaken (state := u) (by rw [taken])
  · simpa only [ite_eq_right useSP, Prog.run_peek] using general useSP

def loadDescriptorState (first second : Nat) (s : State) : State :=
  bumpState second (bumpState first s)

/-- The descriptor of the actual unsigned-offset GPR load. -/
def loadAccess (first second : Nat) (tag : Bool) (s : State) : AccessDescriptor :=
  let atDescriptor := loadDescriptorState first second s
  accGPR0 .MemOp_LOAD false false tag (adDraw atDescriptor) atDescriptor.regs

/-- The state after the load has built its access descriptor. -/
def loadBaseState (first second : Nat) (s : State) : State :=
  let atDescriptor := loadDescriptorState first second s
  skipState (accSites atDescriptor.regs) (bumpState 769 atDescriptor)

def loadUAccess (Rn : BitVec 5) (s : State) : AccessDescriptor :=
  loadAccess 4463 4464 (Rn.toNat != 31) s

def loadUBaseState (s : State) : State := loadBaseState 4463 4464 s

theorem loadNoWritebackProg_checked (first second : Nat) (tag : Bool) (dsz regsize : Nat)
    (signed : Bool) (Rn Rt : BitVec 5)
    (offset : BitVec 64) (s : State)
    (spFault : Rn.toNat = 31 → spBad (loadBaseState first second s).regs = true →
      ∃ u, AArch64_SPAlignmentFault () (spCheckState (loadBaseState first second s)) =
        .error (.User (.Error_ExceptionTaken ())) u)
    (stackRead : Rn.toNat = 31 → spBad (loadBaseState first second s).regs = false →
      let atRead := spCheckState (loadBaseState first second s)
      Checked ((Mem.Call.read (atRead.regs.SP_EL0 + offset) (dbytes dsz)
                (loadAccess first second tag s)).run atRead))
    (gprRead : Rn.toNat ≠ 31 →
      let atRead := loadBaseState first second s
      Checked ((Mem.Call.read (rd64 Rn atRead.regs + offset) (dbytes dsz)
                (loadAccess first second tag s)).run atRead)) :
    Checked ((loadProg first second dsz regsize signed Rn Rt offset false false false tag).run s) :=
      by
  simp only [loadProg, Prog.run_bump, accGPRProg_run, wbTail, Bool.false_eq_true, ite_false]
  refine baseProg_checked Rn _ (loadBaseState first second s) spFault ?_ ?_
  · intro isSP goodSP
    let atRead := spCheckState (loadBaseState first second s)
    change Checked
        (((Mem.Call.read (atRead.regs.SP_EL0 + offset) (dbytes dsz) (loadAccess first second tag s)).run >>=
      fun data => (setX Rt (loadVal dsz regsize signed (Sail.BitVec.castWidth data)) speTail).run)
      atRead)
    exact loadSuffix_checked _ _ Rt _ (stackRead isSP goodSP)
  · intro isGPR
    let atRead := loadBaseState first second s
    change Checked
        (((Mem.Call.read (rd64 Rn atRead.regs + offset) (dbytes dsz)
           (loadAccess first second tag s)).run >>=
      fun data => (setX Rt (loadVal dsz regsize signed (Sail.BitVec.castWidth data)) speTail).run)
      atRead)
    exact loadSuffix_checked _ _ Rt _ (gprRead isGPR)

theorem loadBaseState_regs (first second : Nat) (s : State) : (loadBaseState first second s).regs =
    s.regs :=
  by
  simp only [loadBaseState, loadDescriptorState, skipState_regs, bump_regs]

theorem checkedOfRead {n : Nat} {action : SailM (BitVec n)} {s : State}
    (readRun : (∃ data u, action s = .ok data u) ∨
      (∃ u, action s = .error (.User (.Error_ExceptionTaken ())) u)) : Checked (action s) := by
  rcases readRun with ⟨data, u, completed⟩ | ⟨u, taken⟩
  · exact checkedOfOk completed
  · exact checkedOfTaken taken

/-- Data-translation scope and physical backing for the model's ordinary GPR read.
A single request is backed inside one quantity. A split request uses the byte
states preserved by the preceding successful translations. -/
def PlainGprReadReady (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Cfg) :
    Prop :=
  InScope s va acc c ∧
  (¬ inQuantity16 va n → ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c) ∧
  MemPremises s ∧
  runVal (BigEndian acc.acctype) s = some false ∧
  (inQuantity16 va n →
    ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update}) ∧
  (¬ inQuantity16 va n →
    ∀ i < n, ∀ aligned (t : State), t.regs = s.regs →
      CrossingReadMemory s c acc va n t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
              ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) ∧
  (∀ state, state.regs = s.regs → DataReadAbortEntry state acc)

theorem PlainGprReadReady.normalOrFault_ofWidth {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (ready : PlainGprReadReady s va n acc c)
    (gpr : acc.acctype = .AccessType_GPR) (data : DataLoadAcc acc)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    (∃ value final, Mem_read va n acc s = .ok value final) ∨
      ∃ final, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨scope, lanes, memory, little, wholeBacking, byteBacking, abort⟩ := ready
  by_cases quantity : inQuantity16 va n
  · exact memRead_quantity_normal_or_fault scope gpr width data unordered quantity memory
      little (wholeBacking quantity) (abort s rfl)
  · have nonByte : n ≠ 1 := by
      intro one
      subst n
      exact quantity (inQuantity16_of (by omega) (by omega))
    refine memRead_cross_normal_or_fault scope (lanes quantity) gpr data memory unordered
      (width.resolve_left nonByte) quantity ?_ ?_
    · intro i hi aligned t regs stable alt member pa attrs ng gp result
      obtain ⟨ram, wrap, bytes⟩ :=
        byteBacking quantity i hi aligned t regs stable alt member pa attrs ng gp result
      refine ⟨fun k hk => ?_, wrap, bytes⟩
      have zero : k = 0 := by omega
      simpa only [zero, Nat.add_zero] using ram
    · exact fun _ _ t regs _ => abort t regs

theorem PlainGprReadReady.normalOrFault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (ready : PlainGprReadReady s va n acc c)
    (gpr : acc.acctype = .AccessType_GPR) (data : DataLoadAcc acc)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    (∃ value final, Mem_read va n acc s = .ok value final) ∨
      ∃ final, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) final :=
  ready.normalOrFault_ofWidth gpr data unordered (.inr width)

/-- The actual SP-alignment edge of the non-writeback GPR load. -/
def LoadStackEntry (Rn : BitVec 5) (atBase : State) : Prop :=
  Rn.toNat = 31 → spBad atBase.regs = true →
    ∃ final, AArch64_SPAlignmentFault () (spCheckState atBase) =
      .error (.User (.Error_ExceptionTaken ())) final

def LoadUStackEntry (Rn : BitVec 5) (decoded : State) : Prop :=
  LoadStackEntry Rn (loadUBaseState decoded)

/-- The load's physical readiness is needed only after its base register is accepted. -/
def LoadReadReady (Rn : BitVec 5) (n : Nat) (offset : BitVec 64)
    (atBase : State) (acc : AccessDescriptor) : Prop :=
  let atRead := if Rn.toNat = 31 then spCheckState atBase else atBase
  let base := if Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 Rn atRead.regs
  (Rn.toNat = 31 → spBad atBase.regs = false) →
    ∃ c, PlainGprReadReady atRead (base + offset) n acc c

def LoadUReadReady (Rn : BitVec 5) (n : Nat) (offset : BitVec 64) (decoded : State) : Prop :=
  LoadReadReady Rn n offset (loadUBaseState decoded) (loadUAccess Rn decoded)

/-- A memory-form decoder state after its exact SEE and draw prefix. -/
noncomputable def loadDecodeState (form : Form) (sites : List Nat) (s : State) : State :=
  BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}

/-- Share the generated non-writeback GPR load across decoders that select
the same family core. The exact execute equation is the form-specific input. -/
theorem loadNoWriteback_decode_noME {real : Type} [SailReal real] {form : Form} {s : State}
    {sites : List Nat} {word : BitVec 32} {body : SailM Unit}
    (ready : UserReady form s) (off : Debug.Off s)
    (first second : Nat) (tag : Bool) (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5)
        (offset : BitVec 64)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body) (loadDecodeState form sites s))
    (execution : body (loadDecodeState form sites s) =
      (loadProg first second dsz regsize signed Rn Rt offset false false false tag).run
          (loadDecodeState form sites s))
    (stackEntry : LoadStackEntry Rn (loadBaseState first second (loadDecodeState form sites s)))
    (memoryReady : let decoded := loadDecodeState form sites s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady Rn (dbytes dsz) offset (loadBaseState first second decoded)
            (loadAccess first second tag decoded))
    (bti : TakenBtiEdge (loadDecodeState form sites s)) :
    NoME (__DecodeExecute (real := real) .__A64 word) s := by
  refine noME_a64_bti_at_of_guard (encode := fun _ => word) (body := fun _ => body)
    () s ready off dispatch ?_ ((takenBtiEdge_iff _).1 bti)
  dsimp only
  intro ordinary
  let decoded := loadDecodeState form sites s
  have prepared : MemReady decoded := memReady_decode form.seeIndex sites (memReady_of ready)
  have spFault : LoadStackEntry Rn (loadBaseState first second decoded) := stackEntry
  have leaf := memoryReady ordinary
  unfold LoadReadReady at leaf
  have memoryRun (spOK : Rn.toNat = 31 → spBad (loadBaseState first second decoded).regs = false) :
      let atBase := loadBaseState first second decoded
      let atRead := if Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 Rn atRead.regs
      let action :=
        (Mem.Call.read (base + offset) (dbytes dsz) (loadAccess first second tag decoded)).run
      (∃ data u, action atRead = .ok data u) ∨
        ∃ u, action atRead = .error (.User (.Error_ExceptionTaken ())) u := by
    obtain ⟨_, readReady⟩ := leaf spOK
    exact readReady.normalOrFault_ofWidth rfl ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl width
  refine noME_noSee_of_checked (s := decoded) (act := body) ?_
  rw [execution]
  refine loadNoWritebackProg_checked first second tag dsz regsize signed Rn Rt offset decoded
      spFault ?_ ?_
  · intro useSP goodSP
    apply checkedOfRead
    simpa only [useSP, ite_true] using memoryRun (fun _ => goodSP)
  · intro useGPR
    apply checkedOfRead
    simpa only [ite_eq_right useGPR]
        using memoryRun (fun impossible => False.elim (useGPR impossible))

theorem loadU_decode_noME {real : Type} [SailReal real] {form : Form} {s : State}
    {sites : List Nat} {word : BitVec 32} {body : SailM Unit}
    (ready : UserReady form s) (off : Debug.Off s)
    (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body) (loadDecodeState form sites s))
    (execution : body (loadDecodeState form sites s) =
      (loadUProg dsz regsize signed Rn Rt offset).run (loadDecodeState form sites s))
    (stackEntry : LoadUStackEntry Rn (loadDecodeState form sites s))
    (memoryReady : let decoded := loadDecodeState form sites s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadUReadReady Rn (dbytes dsz) offset decoded)
    (bti : TakenBtiEdge (loadDecodeState form sites s)) :
    NoME (__DecodeExecute (real := real) .__A64 word) s :=
  loadNoWriteback_decode_noME ready off 4463 4464 (Rn.toNat != 31) dsz regsize signed
    Rn Rt offset width dispatch
    (by simpa only [loadUProg, loadProg, wbTail, Bool.false_eq_true, ite_false] using execution)
    stackEntry memoryReady bti

/-- The LDR decoder sets SEE and consumes these three draw sites before EndOfDecode. -/
noncomputable def ldrDecodeState (s : State) : State :=
  BtiStep.bumpsState [4471, 4472, 4473]
    { s with regs := Register.SEE.set Forms.LoadStore.LdrImmU.form.seeIndex s.regs }

open Forms.LoadStore.LdrImmU in
/-- The actual unsigned-immediate LDR body uses the checked data-read path.
Architectural stack and BTI exceptions use their respective entry handoffs. -/
theorem ldrImmU_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (stackEntry : LoadUStackEntry x.Rn (ldrDecodeState s))
    (memory : let decoded := ldrDecodeState s
      let atBase := loadUBaseState decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
      ∃ c, PlainGprReadReady atRead (base + offset x) (dbytes (dsz x)) (loadUAccess x.Rn decoded) c)
    (btiTaken : let decoded := ldrDecodeState s
      featureAt decoded.regs .FEAT_BTI = true → btiFault decoded = true →
      ∃ u, AArch64_BranchTargetException (pcBits decoded) decoded =
        .error (.User (.Error_ExceptionTaken ())) u) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have width : dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    split <;> decide
  exact loadU_decode_noME (sites := [4471, 4472, 4473]) ready off (dsz x) (regsz x) false x.Rn x.Rt
      (offset x)
    (.inr width) (decode_eq real x _ s (BtiStep.ready_see form s ready))
    (exec_eq x _ (memReady_decode form.seeIndex [4471, 4472, 4473] (memReady_of ready)))
    stackEntry memory (by
      rw [takenBtiEdge_iff]
      intro enabled fault
      obtain ⟨u, actual⟩ := btiTaken enabled fault
      exact ⟨_, u, actual, rfl⟩)


open Forms.LoadStore.LdrhImmU in
/-- Unsigned-immediate LDRH uses the same checked load core at width two. -/
theorem ldrhImmU_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadUStackEntry x.Rn (loadDecodeState form [4489, 4490, 4491] s))
    (memory : let decoded := loadDecodeState form [4489, 4490, 4491] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadUReadReady x.Rn (dbytes (dsz x)) (offset x) decoded)
    (bti : TakenBtiEdge (loadDecodeState form [4489, 4490, 4491] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  loadU_decode_noME (sites := [4489, 4490,
                               4491]) ready off (dsz x) (regsz x) false x.Rn x.Rt (offset x)
    (.inr (.inl (by unfold dbytes dsz; decide +kernel)))
        (decode_eq real x _ s (BtiStep.ready_see form s ready))
    (exec_eq x _ (memReady_decode form.seeIndex [4489, 4490, 4491] (memReady_of ready)))
    stack memory bti

open Forms.LoadStore.Ldur in
/-- Signed, unscaled LDUR reaches the same generated GPR load core after its own decode draws. -/
theorem ldur_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4616, 4617, 4618] s)))
    (memory : let decoded := loadDecodeState form [4616, 4617, 4618] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4614 4615 decoded)
          (loadAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4616, 4617, 4618] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4616, 4617, 4618] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false
      (tc x)
  let b := featureAt s.regs .FEAT_BTI
  have config : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = b := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq b real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind b code.run code after feature config.nRW config.aa64el0 rfl).symm
  have width : dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    split <;> decide
  exact loadNoWriteback_decode_noME (sites := [4616, 4617, 4618]) ready off
    4614 4615 (tc x) (dsz x) (regsz x) false x.Rn x.Rt (offset x) (.inr width) dispatch rfl stack
        memory bti


end IsaWitness.Std.UserView.Decode
