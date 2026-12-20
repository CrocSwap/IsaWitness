/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunMachineTop
public import IsaWitness.Release.TwoRun.SingleAccessDefs
import IsaWitness.Release.TwoRun.StorePairOp
import IsaWitness.Release.TwoRun.StoreDecode
import IsaWitness.Release.Export.FormsStepLoadStoreSingle
import IsaWitness.ModelIface.Core.Export.RealCarrier
import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.Forms.Export.TwoRun

/-! Scalar stores without writeback, per form, through the whole machine cycle: the decode of the
form's word is one memory write followed by the profiling tail, so the cycle either commits with
the exact store or takes a data abort with no user data written. -/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun
open IsaWitness.Std (Loc Form State UserReady featureAt btiFault Prog FormData Footprint)
open IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun LdstKit Forms.LoadStore
open IsaWitness.Release.TwoRun.Store IsaWitness.Release.FormsStep.LoadStoreSingle
open IsaWitness.Release.TwoRun.SingleAccess
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
namespace IsaWitness.Release.Export.TwoRunScalarForms

/-- The decode of an unsigned-offset `STR` is its one write, then the profiling tail. -/
theorem strImmU_decode (x : StrImmU.Fields) (s : State) (d : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor)
    (h : Prepared (strimmu x) .MemOp_STORE s d va acc)
    {real : Type} [SailReal real] (pc : Int) :
    (__DecodeA64 (real := real) pc (StrImmU.data.encode x) : SailM Unit) s =
      (do let _ ← (strimmu x).write va acc s
          speTail.run : SailM Unit) ((strimmu x).before s) := by
  refine Eq.trans (decodeWithBumps [4525, 4526, 4527] StrImmU.data
    (fun b y => EodCases.eodW b (StrImmU.execSpec.prog y)) rfl rfl step_StrImmU
    real x pc s h.ready) ?_
  change (EodCases.eodW _ (StrImmU.execSpec.prog x)).run _ = _
  have hb : btiFault (advance [4525, 4526, 4527] (seen StrImmU.form s)) = false := h.bti
  rw [eodRun _ _ _ hb]
  unfold StrImmU.execSpec
  dsimp only
  unfold storeUProg
  rw [bumpRun, bumpRun]
  erw [accessRun x.Rn (x.Rn.toNat != 31) ((strimmu x).start s) d h.drawn h.sp]
  rw [peekRun]
  have ha : base x.Rn ((strimmu x).start s) + StrImmU.offset x = va := h.address
  have hc : descriptor (x.Rn.toNat != 31) d ((strimmu x).start s) = acc := h.access
  rw [ha, hc]
  rfl

/-- The unsigned-offset half-word store as a scalar transfer. -/
@[expose] def strhimmu (x : StrhImmU.Fields) : Transfer :=
  ⟨StrhImmU.form, [4543, 4544, 4545, 4463, 4464], x.Rn, x.Rt, StrhImmU.offset x, StrhImmU.dsz x⟩

theorem strhimmu_decode (x : StrhImmU.Fields) (s : State) (d : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor)
    (h : Prepared (strhimmu x) .MemOp_STORE s d va acc)
    {real : Type} [SailReal real] (pc : Int) :
    (__DecodeA64 (real := real) pc (StrhImmU.data.encode x) : SailM Unit) s =
      (do let _ ← (strhimmu x).write va acc s
          speTail.run : SailM Unit) ((strhimmu x).before s) := by
  refine Eq.trans (decodeWithBumps [4543, 4544, 4545] StrhImmU.data
    (fun b y => EodCases.eodW b (StrhImmU.execSpec.prog y)) rfl rfl step_StrhImmU
    real x pc s h.ready) ?_
  change (EodCases.eodW _ (StrhImmU.execSpec.prog x)).run _ = _
  have hb : btiFault (advance [4543, 4544, 4545] (seen StrhImmU.form s)) = false := h.bti
  rw [eodRun _ _ _ hb]
  unfold StrhImmU.execSpec
  dsimp only
  unfold storeUProg
  rw [bumpRun, bumpRun]
  erw [accessRun x.Rn (x.Rn.toNat != 31) ((strhimmu x).start s) d h.drawn h.sp]
  rw [peekRun]
  have ha : base x.Rn ((strhimmu x).start s) + StrhImmU.offset x = va := h.address
  have hc : descriptor (x.Rn.toNat != 31) d ((strhimmu x).start s) = acc := h.access
  rw [ha, hc]
  rfl

/-- The unsigned-offset byte store as a scalar transfer. -/
@[expose] def strbimmu (x : StrbImmU.Fields) : Transfer :=
  ⟨StrbImmU.form, [4534, 4535, 4536, 4463, 4464], x.Rn, x.Rt, StrbImmU.offset x, StrbImmU.dsz x⟩

theorem strbimmu_decode (x : StrbImmU.Fields) (s : State) (d : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor)
    (h : Prepared (strbimmu x) .MemOp_STORE s d va acc)
    {real : Type} [SailReal real] (pc : Int) :
    (__DecodeA64 (real := real) pc (StrbImmU.data.encode x) : SailM Unit) s =
      (do let _ ← (strbimmu x).write va acc s
          speTail.run : SailM Unit) ((strbimmu x).before s) := by
  refine Eq.trans (decodeWithBumps [4534, 4535, 4536] StrbImmU.data
    (fun b y => EodCases.eodW b (StrbImmU.execSpec.prog y)) rfl rfl step_StrbImmU
    real x pc s h.ready) ?_
  change (EodCases.eodW _ (StrbImmU.execSpec.prog x)).run _ = _
  have hb : btiFault (advance [4534, 4535, 4536] (seen StrbImmU.form s)) = false := h.bti
  rw [eodRun _ _ _ hb]
  unfold StrbImmU.execSpec
  dsimp only
  unfold storeUProg
  rw [bumpRun, bumpRun]
  erw [accessRun x.Rn (x.Rn.toNat != 31) ((strbimmu x).start s) d h.drawn h.sp]
  rw [peekRun]
  have ha : base x.Rn ((strbimmu x).start s) + StrbImmU.offset x = va := h.address
  have hc : descriptor (x.Rn.toNat != 31) d ((strbimmu x).start s) = acc := h.access
  rw [ha, hc]
  rfl

/-- The stored value of a scalar transfer, at the width of its memory call. -/
@[expose] noncomputable def storeValue (a : Transfer) (s : State) : BitVec (dbytes a.width * 8) :=
  Sail.BitVec.castWidth
    (Sail.BitVec.castWidth (storeData a.width a.rt (a.before s).regs) : BitVec (dbytes a.width * 8))

/-- The write of a scalar transfer is the model's plain store call. -/
theorem write_eq (a : Transfer) (va : BitVec 64) (acc : AccessDescriptor) (s u : State) :
    a.write va acc s u = Mem_set__2 va (dbytes a.width) acc false false (storeValue a s) u := by
  unfold Transfer.write IsaWitness.Std.Mem.Call.run storeValue
  unfold Mem_set
  rfl

open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store in
open IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof in
open IsaWitness.Std.Exception IsaWitness.Release.Export.TwoRunMachineTop in
open IsaWitness.ModelIface.Step.Export.PairRetrySupply in
open IsaWitness.ModelIface.Step.Export.ScalarLdpSupply in
open IsaWitness.Release.Export.TwoRunPairRetry in
/-- A machine cycle whose word decodes to one scalar store and the profiling tail either commits
with the exact store, or takes a data abort before any user data is written, with the full saved
user view. -/
theorem machineTop_scalarTransfer_store
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
    (a : Transfer) {word : BitVec 32} {real : Type} [SailReal real]
    {s s0 s1 s2 s3 s4 s5 m : State}
    {req : InterruptReq} {drawn : __InstrEnc × BitVec 32} {pc va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg}
    (hoff : Debug.Off s)
    (hdraws : cycleDraws s = .ok req s0)
    (htpi : TakePendingInterrupts req s0 = .ok false s1)
    (hreset : resetCheck s1 = .ok () s2)
    (hpre : userPrefix s2 = .ok drawn s3)
    (haddr : userFetchAddr s3 = .ok pc s4)
    (hfetch : __FetchInstr pc s4 = .ok (.__A64, word) s5)
    (hmid : userMid .__A64 (word) s5 = .ok () m)
    (hnoHalt : Halted () m = .ok false m)
    (dec : (__DecodeA64 (real := real) m.regs._PC.toNat word : SailM Unit) m =
      (do let _ ← a.write va acc m
          speTail.run : SailM Unit) (a.before m))
    (scope : InScope (a.before m) va acc c) (store : StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR)
    (memory : MemPremises (a.before m))
    (width : dbytes a.width = 1 ∨ dbytes a.width = 2 ∨
      dbytes a.width = 4 ∨ dbytes a.width = 8 ∨
      dbytes a.width = 16)
    (quantity : inQuantity16 va (dbytes a.width))
    (little : runVal (BigEndian acc.acctype) (a.before m) = some false)
    (ready : CycleExecReady (a.before m))
    (frame : ExecFrame (a.before m).regs)
    (hNoIT : Register.ShouldAdvanceIT.get (a.before m).regs = false)
    (hA64 : (a.before m).regs.«__ThisInstrEnc» = .__A64)
    (ram : ∀ alt ∈ (translate c (memOf (a.before m))
        (accessOf acc (IsAligned__1 va (dbytes a.width))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < dbytes a.width, isMMIO (pa + i) = false) ∧
          pa + dbytes a.width ≤ 2 ^ 56)
    (hCommitEnd : ∀ fin y,
      StorePost (a.before m)
        (translate c (memOf (a.before m))
          (accessOf acc (IsAligned__1 va (dbytes a.width))) va)
        c.ee (dbytes a.width) (Sail.BitVec.castWidth (storeValue a m)) fin →
      speTail.run fin = .ok () y →
      ∃ r t, PMUEvent PMU_EVENT_INST_RETIRED y = .ok () r ∧ userEnd r = .ok () t) :
    (∃ fin y r t,
      machineTop real s = .ok () t ∧
      StorePost (a.before m)
        (translate c (memOf (a.before m))
          (accessOf acc (IsAligned__1 va (dbytes a.width))) va)
        c.ee (dbytes a.width) (Sail.BitVec.castWidth (storeValue a m)) fin ∧
      speTail.run fin = .ok () y ∧
      PMUEvent PMU_EVENT_INST_RETIRED y = .ok () r ∧
      userEnd r = .ok () t) ∨
    (∃ tE t, machineTop real s = .ok () t ∧ userEnd tE = .ok () t ∧
      DataAbortWitness (a.before m) c acc
        (IsAligned__1 va (dbytes a.width)) va tE ∧
      AbortUserProjection (a.before m) c acc
        (IsAligned__1 va (dbytes a.width)) va t) := by
  have hdata : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  have hEntry := dataAbort_entry_projection (c := c) (acc := acc)
    (aligned := IsAligned__1 va (dbytes a.width)) (va := va) ready frame
    scope.aarch64 hdata (fun _ _ => rfl)
  rcases memSet2_scalar_dichotomy scope store gpr memory (storeValue a m) width
      quantity little ram hEntry with ⟨fin, hok, hpost⟩ | ⟨tE, herr, hw, hprojR⟩
  · obtain ⟨y, hy, _, _⟩ := prog_pureNoMem_run
      (PureNoMem.test (PureNoMem.setRegs PureNoMem.done) PureNoMem.done) fin
    have hy' : speTail.run fin = .ok () y := hy
    obtain ⟨r, t, hpmu, hend⟩ := hCommitEnd fin y hpost hy'
    have hdec : (__DecodeA64 (real := real) m.regs._PC.toNat (word) :
        SailM Unit) m = .ok () y := by
      rw [dec]
      show EStateM.bind (a.write va acc m) (fun _ => speTail.run) _ = _
      unfold EStateM.bind
      rw [write_eq, hok]
      exact hy'
    exact Or.inl ⟨fin, y, r, t,
      machineTop_of_decodeA64_ok hoff hdraws htpi hreset hpre haddr hfetch hmid hnoHalt hdec
        hpmu hend, hpost, hy', hpmu, hend⟩
  · obtain ⟨t, hend, hproj⟩ := abortUserProjection_through_userEnd hprojR hNoIT hA64
    have hdec : (__DecodeA64 (real := real) m.regs._PC.toNat (word) :
        SailM Unit) m = .error (.User (.Error_ExceptionTaken ())) tE := by
      rw [dec]
      show EStateM.bind (a.write va acc m) (fun _ => speTail.run) _ = _
      unfold EStateM.bind
      rw [write_eq, herr]
    exact Or.inr ⟨tE, t,
      machineTop_of_decodeA64_exceptionTaken hoff hdraws htpi hreset hpre haddr hfetch hmid
        hnoHalt hdec hend, hend, hw, hproj⟩

end IsaWitness.Release.Export.TwoRunScalarForms
