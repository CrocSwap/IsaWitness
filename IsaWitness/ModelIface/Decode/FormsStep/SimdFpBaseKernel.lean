/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.Model.Add2
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.RangeTransfer
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel
public import IsaWitness.Forms.SimdFpLiteral.Data
public import IsaWitness.Forms.SimdFpOrdered.Data
public import IsaWitness.Forms.SimdFpUnsigned.Data

/-!
# `IsaWitness.ModelIface.Decode.FormsStep.SimdFpBaseKernel` (D934 / D969)

Mechanically ported from v10 `IsaWitness/Std/Kit/LoadStore/SIMDFP*.lean`:
shared execution lowering lemmas for `SimdFpUnsigned`, `SimdFpLiteral`, and `SimdFpOrdered`.
-/

@[expose] public noncomputable section
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.MemStep
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit (readV_run)
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel
  (checkAdvSimd_regs bumpsState_regs run_bumps)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdFpBaseKernel

variable
  [hGPR : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [hSP0 : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [hEC : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [hAl : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [hSF1 : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Add1.Facts]
  [hSeq : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts]
  [hAD0 : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]
  [hAD1 : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Add1.Facts]
  [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
  [hSVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
  [hRO0 : IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0]
  [hRO1 : IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1]
  [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [hBTI : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [hRun0 : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [hRun1 : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
  [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]
  [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
  [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
  [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]

abbrev VTS := IsaWitness.Forms.Impl.LdstKit.VectorTransferSize
abbrev VPS := IsaWitness.Forms.Impl.LdstKit.VectorPairSize
abbrev VPA := IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing

theorem vts_width (size : VTS) : SimdReg.Width size.bits := by
  unfold SimdReg.Width
  cases size <;> decide

theorem sameMemReady {s t : State} (ready : MemReady s) (same : t.regs = s.regs) :
    MemReady t := by
  constructor <;> rw [same]
  · exact ready.el0
  · exact ready.nRW
  · exact ready.noAArch32Above
  · exact ready.aa64el0
  · exact ready.securityEncoding
  · exact ready.implementationParameters

theorem execCfg_of_memReady {s : State} (ready : MemReady s) :
    ReadyBtiStep.ExecutionConfig s.regs :=
  ⟨ready.el0, ready.nRW, ready.aa64el0, ready.noAArch32Above,
    ready.implementationParameters⟩

theorem read_ok_execConfig (va : BitVec 64) (size : Nat) (acc : Model.AccessDescriptor)
    (s : State) (v : BitVec (size * 8)) (t : State)
    (hrun : ArmFull.Functions.Mem_read va size acc s = .ok v t)
    (hc : ReadyBtiStep.ExecutionConfig s.regs) :
    ReadyBtiStep.ExecutionConfig t.regs := by
  have h1 : ArmFull.Functions.Mem_read__1 va size acc false s = .ok v t := by
    unfold ArmFull.Functions.Mem_read at hrun
    unfold ArmFull.Functions.Mem_read__1
    cases hok : ((((size == 1) || (size == 2)) || (size == 4)) || (size == 8)) || (size == 16)
    · simp only [hok, ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert,
        Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte] at hrun
      exact absurd hrun (by intro h; cases h)
    · simpa only [hok, ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert,
        Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, ↓reduceIte] using hrun
  exact hRO1.execConfig_of_readCfg (hRO0.memReadP_readCfg va size acc false s v t h1) hc

private def KeepsRC (p : Prog) : Prop :=
  ∀ s t, p.run s = .ok () t → UserView.readCfg t = UserView.readCfg s

private theorem testRegs_rc (p : Model.Regs → Bool) {a b : Prog}
    (ha : KeepsRC a) (hb : KeepsRC b) : KeepsRC (SimdAccess.testRegs p a b) := by
  intro s t h
  unfold SimdAccess.testRegs at h
  rw [hRun1.run_test] at h
  cases hp : p s.regs <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
  · exact hb s t h
  · exact ha s t h

private theorem bump_rc (site : Nat) {k : Prog} (hk : KeepsRC k) : KeepsRC (Prog.bump site k) := by
  intro s t h
  rw [hRun1.run_bump] at h
  simpa [UserView.readCfg, hReg.bump_regs] using hk _ _ h

private theorem bumps_rc (sites : List Nat) {k : Prog} (hk : KeepsRC k) :
    KeepsRC (BtiStep.bumps sites k) := by
  induction sites with
  | nil => exact hk
  | cons a rest ih => exact bump_rc a ih

private theorem storeWith_rc {n : Nat} (i : Fin 32) (v : State → BitVec n)
    (w : Model.Regs → Int) : KeepsRC (SimdReg.storeWith i v w) := by
  intro s t h
  unfold SimdReg.storeWith at h
  rw [hRun1.run_choose] at h
  simp only [Undef.run, Sail.ConcurrencyInterfaceV1.PreSail.undefined_bool_at,
    Sail.ConcurrencyInterfaceV1.PreSail.chooseAt, get, getThe, MonadStateOf.get,
    EStateM.get, Pure.pure, EStateM.pure, Bind.bind, EStateM.bind,
    hRun1.run_setRegs, hRun1.run_done] at h
  cases h
  simp [UserView.readCfg, SimdReg.updateZ, hReg.bump_regs]

private theorem askEL2_rc {k : Bool → Prog} (hk : ∀ b, KeepsRC (k b)) :
    KeepsRC (SimdAccess.askEL2 k) := by
  unfold SimdAccess.askEL2
  exact testRegs_rc _
    (testRegs_rc _
      (bump_rc _ (testRegs_rc _ (hk true)
        (testRegs_rc _ (bumps_rc _ (testRegs_rc _ (hk true) (hk false))) (hk false))))
      (hk true))
    (hk false)

private theorem askHost_rc {k : Bool → Prog} (hk : ∀ b, KeepsRC (k b)) :
    KeepsRC (SimdAccess.askHost k) := by
  unfold SimdAccess.askHost
  have hEL2 : KeepsRC (SimdAccess.askEL2 fun enabled =>
      if enabled then SimdAccess.testRegs SimdAccess.hostBits (k true) (k false) else k false) :=
    askEL2_rc fun b => by cases b; exact hk false; exact testRegs_rc _ (hk true) (hk false)
  exact testRegs_rc _ (testRegs_rc _ (bump_rc _ (bumps_rc _ hEL2)) (bumps_rc _ hEL2)) (hk false)

private theorem askEL0Mode_rc {k : Bool → Prog} (hk : ∀ b, KeepsRC (k b)) :
    KeepsRC (VectorEnable.askEL0Mode k) := by
  unfold VectorEnable.askEL0Mode
  have hAfter : KeepsRC (SimdAccess.testRegs (fun r => featureAt r .FEAT_AA32EL0)
      (.bump 8 (SimdAccess.testRegs VectorEnable.el0A32 (k true) (k false))) (k false)) :=
    testRegs_rc _ (bump_rc _ (testRegs_rc _ (hk true) (hk false))) (hk false)
  exact testRegs_rc _ (bump_rc _ (bumps_rc _ hAfter)) (bumps_rc _ hAfter)

private theorem queryMode_rc (stream : Bool) {k : Bool → Prog} (hk : ∀ b, KeepsRC (k b)) :
    KeepsRC (VectorEnable.queryMode stream k) := by
  unfold VectorEnable.queryMode
  have h3 : KeepsRC (SimdAccess.testRegs (fun r => SimdAccess.hasEL3 r &&
      VectorEnable.el3Blocked stream r) (k false) (k true)) :=
    testRegs_rc _ (hk false) (hk true)
  have h2 : KeepsRC (SimdAccess.askEL2 fun active =>
      if active then SimdAccess.testRegs (VectorEnable.el2Blocked stream) (k false)
        (SimdAccess.testRegs (fun r => SimdAccess.hasEL3 r && VectorEnable.el3Blocked stream r)
          (k false) (k true))
      else SimdAccess.testRegs (fun r => SimdAccess.hasEL3 r && VectorEnable.el3Blocked stream r)
        (k false) (k true)) :=
    askEL2_rc fun b => by cases b; exact h3; exact testRegs_rc _ (hk false) h3
  have h1 : KeepsRC (SimdAccess.askHost fun host =>
      if host then _ else SimdAccess.testRegs (VectorEnable.el1Blocked stream) (k false) _) :=
    askHost_rc fun b => by cases b; exact testRegs_rc _ (hk false) h2; exact h2
  exact bump_rc _ (askEL0Mode_rc fun b => by cases b; exact h1; exact hk false)

private theorem askEnabled_rc {k : Bool → Prog} (hk : ∀ b, KeepsRC (k b)) :
    KeepsRC (VectorEnable.askEnabled k) := by
  unfold VectorEnable.askEnabled
  exact testRegs_rc _ (queryMode_rc true hk)
    (testRegs_rc _ (queryMode_rc false hk) (hk false))

private theorem lengthSetup_rc (stream : Bool) {k : Prog} (hk : KeepsRC k) :
    KeepsRC (SimdLength.lengthSetup stream k) := by
  unfold SimdLength.lengthSetup
  refine bump_rc _ (askHost_rc fun _ => askHost_rc fun host => ?_)
  cases host <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact askEL2_rc fun _ => hk
  · exact hk

theorem vectorSet_ok_execConfig (rt : Fin 32) {width : Nat} (valid : SimdReg.Width width)
    (value : BitVec width) (s t : State)
    (done : ArmFull.Functions.V_set rt.val width value s = .ok () t)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ReadyBtiStep.ExecutionConfig t.regs := by
  have hw := hSVS.writeV_run rt valid (fun _ => value) s cfg
  rw [done] at hw
  have hrc : KeepsRC (SimdReg.writeV rt (fun _ => value)) := by
    rw [SimdReg.writeV]
    exact testRegs_rc _
      (lengthSetup_rc true (askEnabled_rc fun _ => storeWith_rc rt _ _))
      (lengthSetup_rc false (askEnabled_rc fun _ => storeWith_rc rt _ _))
  exact hRO1.execConfig_of_readCfg (hrc s t hw.symm) cfg

theorem speSIMDFPTail_run_impl (s : State) :
    (do
      let active ← Sail.ConcurrencyInterfaceV1.PreSail.readReg Model.Register.SPESampleInFlight
      if active then ArmFull.Functions.SPESampleSIMDFPLoadStore () else pure () :
        ArmFull.SailM Unit) s =
      IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail.run s := by
  rw [hSF1.speSIMDFPTail_run]
  unfold LdstKit.speSIMDFPTail IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail
  simp only [hRun1.run_test, hRun1.run_setRegs, hRun1.run_done,
    IsaWitness.Forms.Impl.LdstKit.speSIMDFP, LdstKit.speSIMDFP,
    IsaWitness.Forms.Impl.LdstKit.speGPR, LdstKit.speGPR]

private theorem occLabel_run (site : Nat) (s : State) :
    (Sail.ConcurrencyInterfaceV1.PreSail.occLabel site : ArmFull.SailM _) s =
      .ok (nextLabel site s) (bumpState site s) :=
  rfl

private theorem bind_okS {α β : Type} {m : ArmFull.SailM α} {f : α → ArmFull.SailM β}
    {s s' : State} {a : α} (h : m s = .ok a s') : (m >>= f) s = f a s' := by
  simp only [Bind.bind, EStateM.bind, h]

def vectorBaseModel (rn : BitVec 5) : ArmFull.SailM (BitVec 64) :=
  if rn.toNat = 31 then do ArmFull.Functions.CheckSPAlignment (); ArmFull.Functions.SP_read ()
  else ArmFull.Functions.X_read rn.toNat 64

theorem vectorBase_runWith (rn : BitVec 5) (m : BitVec 64 → ArmFull.SailM Unit)
    (k : BitVec 64 → Prog) (s : State) (ready : MemReady s)
    (tail : ∀ (a : BitVec 64) (t : State), t.regs = s.regs → m a t = (k a).run t) :
    (vectorBaseModel rn >>= m) s = (IsaWitness.Forms.Impl.LdstKit.baseProg rn k).run s := by
  by_cases sp : rn.toNat = 31
  · simp only [vectorBaseModel, IsaWitness.Forms.Impl.LdstKit.baseProg, sp, ↓reduceIte,
      bind_assoc]
    refine hAl.spCheckProg_run _ _ s ready.el0 ready.noAArch32Above ready.aa64el0 ?_
    rw [hRun1.run_peek]
    have same : (LdstKit.spCheckState s).regs = s.regs := by
      simp [LdstKit.spCheckState, hRun0.skipState_regs, hReg.bump_regs]
    refine (bind_okS (hSP0.sp_read_el0 _ (by rw [same]; exact ready.el0))).trans ?_
    exact tail _ _ same
  · simp only [vectorBaseModel, IsaWitness.Forms.Impl.LdstKit.baseProg, sp, ↓reduceIte,
      hRun1.run_peek]
    refine (bind_okS (hGPR.x_read64_total_spec rn.toNat s rn.isLt)).trans ?_
    simpa only [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, sp, ↓reduceIte] using
      tail (s.regs.gpr[rn.toNat]?.getD 0) s rfl

theorem storeVector_run (size : VTS) (rt : Fin 32) (address : BitVec 64)
    (acc : Model.AccessDescriptor) (s : State) :
    (do
      let value ← ArmFull.Functions.V_read rt.val size.bits
      ArmFull.Functions.Mem_set address size.bytes acc value
      let active ← Sail.ConcurrencyInterfaceV1.PreSail.readReg Model.Register.SPESampleInFlight
      if active then ArmFull.Functions.SPESampleSIMDFPLoadStore () else pure () :
        ArmFull.SailM Unit) s =
      (IsaWitness.Forms.Impl.LdstKit.storeVector size rt address acc).run s := by
  unfold IsaWitness.Forms.Impl.LdstKit.storeVector IsaWitness.Forms.Impl.LdstKit.storeVectorThen
  rw [hRun1.run_peek]
  refine (bind_okS (readV_run rt size.bits (vts_width size) s)).trans ?_
  rw [hRun1.run_call]
  simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind,
    IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits]
  have hrv : IsaWitness.Forms.Impl.SimdReg.readV rt (size.bytes * 8) s.regs =
      SimdReg.readV rt (size.bytes * 8) s.regs := rfl
  rw [hrv]
  cases output : ArmFull.Functions.Mem_set address size.bytes acc
      (SimdReg.readV rt (size.bytes * 8) s.regs) s with
  | error e t => simp only [output]
  | ok a t =>
    cases a
    simp only [output]
    exact speSIMDFPTail_run_impl t

def loadVectorModel (size : VTS) (rt : Fin 32) (address : BitVec 64)
    (acc : Model.AccessDescriptor) : ArmFull.SailM Unit := do
  let value ← ArmFull.Functions.Mem_read address size.bytes acc
  ArmFull.Functions.V_set rt.val size.bits value
  let active ← Sail.ConcurrencyInterfaceV1.PreSail.readReg Model.Register.SPESampleInFlight
  if active then ArmFull.Functions.SPESampleSIMDFPLoadStore () else pure ()

theorem loadVector_runWith (size : VTS) (rt : Fin 32) (address : BitVec 64)
    (acc : Model.AccessDescriptor) (s : State)
    (keeps : ∀ value t, ArmFull.Functions.Mem_read address size.bytes acc s = .ok value t →
      ReadyBtiStep.ExecutionConfig t.regs) :
    loadVectorModel size rt address acc s =
      (IsaWitness.Forms.Impl.LdstKit.loadVector size rt address acc).run s := by
  rw [IsaWitness.Forms.Impl.LdstKit.loadVector, IsaWitness.Forms.Impl.LdstKit.loadVectorThen,
    hRun1.run_call]
  unfold loadVectorModel
  cases read : ArmFull.Functions.Mem_read address size.bytes acc s with
  | error e t => simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, read]
  | ok value t =>
    simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, read]
    have htp : (IsaWitness.Forms.Impl.Prog.thenProg
        (IsaWitness.Forms.Impl.SimdReg.writeV rt fun _ => value)
        IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail).run t =
        (Prog.thenProg (SimdReg.writeV rt fun _ => value)
          IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail).run t := rfl
    have write := hSVS.writeV_run (n := size.bytes * 8) rt (vts_width size) (fun _ => value) t
      (keeps value t read)
    rw [htp, hSeq.thenProg_run]
    simp only [Bind.bind, EStateM.bind]
    rw [← write]
    cases written : ArmFull.Functions.V_set rt.val size.bits value t with
    | error e out => simp only [written]
    | ok done out =>
      cases done
      simp only [written]
      exact speSIMDFPTail_run_impl out

theorem createAccDescASIMDAcqRel_eq_bind (op : Model.MemOp) (tagchecked : Bool) :
    ArmFull.Functions.CreateAccDescASIMDAcqRel op tagchecked =
      (ArmFull.Functions.CreateAccDescASIMD op false tagchecked >>= fun acc =>
        pure (IsaWitness.Forms.Impl.Mem.markASIMDAcqRel op acc)) := by
  have hno :
      ArmFull.Functions.__IMPDEF_boolean
        "No tag checking of SIMD&FP loads and stores in Streaming SVE mode" =
        (pure false : ArmFull.SailM Bool) := rfl
  simp only [ArmFull.Functions.CreateAccDescASIMDAcqRel, ArmFull.Functions.CreateAccDescASIMD,
    ArmFull.Functions.NewAccDesc, Undef.run, hno, ite_self,
    IsaWitness.Forms.Impl.Mem.markASIMDAcqRel, map_eq_pure_bind, bind_assoc, pure_bind,
    Bool.false_eq_true, ↓reduceIte]

def vectorMemoryBaseModel (size : VTS) (first second : Nat) (load : Model.MemOp)
    (rn : BitVec 5) (tagchecked : Bool) (adjust : Model.AccessDescriptor → Model.AccessDescriptor)
    (m : Model.AccessDescriptor → BitVec 64 → ArmFull.SailM Unit) : ArmFull.SailM Unit := do
  let _ ← Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at
    (← Sail.ConcurrencyInterfaceV1.PreSail.occLabel first) 64
  let _ ← Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at
    (← Sail.ConcurrencyInterfaceV1.PreSail.occLabel second) size.bits
  let acc0 ← ArmFull.Functions.CreateAccDescASIMD load false tagchecked
  let base ← vectorBaseModel rn
  m (adjust acc0) base

theorem vectorMemoryBase_run (size : VTS) (first second : Nat) (load : Model.MemOp)
    (rn : BitVec 5) (tagchecked : Bool) (adjust : Model.AccessDescriptor → Model.AccessDescriptor)
    (m : Model.AccessDescriptor → BitVec 64 → ArmFull.SailM Unit)
    (k : Model.AccessDescriptor → BitVec 64 → Prog)
    (s : State) (ready : MemReady s)
    (tail : ∀ acc addr t, t.regs = s.regs → m acc addr t = (k acc addr).run t) :
    vectorMemoryBaseModel size first second load rn tagchecked adjust m s =
      (IsaWitness.Forms.Impl.LdstKit.vectorMemoryBaseProg first second load rn tagchecked adjust
        k).run s := by
  unfold vectorMemoryBaseModel IsaWitness.Forms.Impl.LdstKit.vectorMemoryBaseProg
  rw [hRun1.run_bump, hRun1.run_bump]
  refine (bind_okS (occLabel_run first s)).trans ?_
  refine (bind_okS (rfl : (Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at
      (nextLabel first s) 64 : ArmFull.SailM _) (bumpState first s) = .ok _ _)).trans ?_
  refine (bind_okS (occLabel_run second (bumpState first s))).trans ?_
  refine (bind_okS (rfl : (Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at
      (nextLabel second (bumpState first s)) size.bits : ArmFull.SailM _)
      (bumpState second (bumpState first s)) = .ok _ _)).trans ?_
  let s2 := bumpState second (bumpState first s)
  have same2 : s2.regs = s.regs := by simp [s2, hReg.bump_regs]
  have ready2 : MemReady s2 := sameMemReady ready same2
  have desc := hAD1.createAccDescASIMD_run load false tagchecked s2 ready2
  have hacc : (IsaWitness.Forms.Impl.Mem.accASIMDProg load false tagchecked
      (fun acc => IsaWitness.Forms.Impl.LdstKit.baseProg rn (k (adjust acc)))).run s2 =
      (IsaWitness.Forms.Impl.LdstKit.baseProg rn
        (k (adjust (Mem.accASIMD0 load false tagchecked (Mem.adDraw s2) s2.regs)))).run
        (skipState (Mem.accVectorSites s2.regs) (bumpState 769 s2)) :=
    hAD0.accASIMDProg_run load false tagchecked
      (fun acc => IsaWitness.Forms.Impl.LdstKit.baseProg rn (k (adjust acc))) s2
  refine (bind_okS desc).trans ?_
  rw [hacc]
  let s3 := skipState (Mem.accVectorSites s2.regs) (bumpState 769 s2)
  have same3 : s3.regs = s.regs := by
    simp only [s3, hRun0.skipState_regs, hReg.bump_regs, same2]
  exact vectorBase_runWith rn (m (adjust _)) (k (adjust _)) s3 (sameMemReady ready same3)
    (fun addr t agree => tail _ addr t (agree.trans same3))

def vectorImmediatePrefixModel (size : VTS) (first second : Nat) (load : Model.MemOp)
    (rn : BitVec 5) (tagchecked : Bool)
    (m : Model.AccessDescriptor → BitVec 64 → ArmFull.SailM Unit) : ArmFull.SailM Unit := do
  ArmFull.Functions.CheckFPEnabled64 ()
  vectorMemoryBaseModel size first second load rn tagchecked id m

theorem vectorImmediatePrefix_run (size : VTS) (first second : Nat) (load : Model.MemOp)
    (rn : BitVec 5) (tagchecked : Bool)
    (m : Model.AccessDescriptor → BitVec 64 → ArmFull.SailM Unit)
    (k : Model.AccessDescriptor → BitVec 64 → Prog)
    (s : State) (ready : MemReady s)
    (tail : ∀ acc addr t, t.regs = s.regs → m acc addr t = (k acc addr).run t) :
    vectorImmediatePrefixModel size first second load rn tagchecked m s =
      (IsaWitness.Forms.Impl.LdstKit.vectorImmediatePrefix first second load rn tagchecked
        k).run s := by
  rw [IsaWitness.Forms.Impl.LdstKit.vectorImmediatePrefix]
  change _ = (SimdAccess.checkFpen _).run s
  rw [← hSA.checkFpen_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold vectorImmediatePrefixModel ArmFull.Functions.CheckFPEnabled64
  cases h : ArmFull.Functions.AArch64_CheckFPEnabled () s with
  | error err t => simp only [Bind.bind, EStateM.bind, h]
  | ok value t =>
    cases value
    have same := hSA.checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 h
    simp only [Bind.bind, EStateM.bind, h]
    exact vectorMemoryBase_run size first second load rn tagchecked id m k t
      (sameMemReady ready same) (fun acc addr u agree => tail acc addr u (agree.trans same))

/-! ### 1. Unsigned immediate (`SimdFpUnsigned`) -/

theorem strVectorU_run (size : VTS) (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64)
    (s : State) (ready : MemReady s) :
    ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx
      size.bits .MemOp_STORE rn.toNat false offset false rt.val (rn.toNat != 31) false s =
      (IsaWitness.Forms.Impl.LdstKit.strVectorUProg size rn rt offset).run s := by
  rw [IsaWitness.Forms.Impl.LdstKit.strVectorUProg,
    IsaWitness.Forms.Impl.LdstKit.vectorUnsignedPrefix,
    ← vectorImmediatePrefix_run size 4460 4461 .MemOp_STORE rn (rn.toNat != 31)
      (fun acc base => do
        let value ← ArmFull.Functions.V_read rt.val size.bits
        ArmFull.Functions.Mem_set (base + offset) size.bytes acc value
        let active ← Sail.ConcurrencyInterfaceV1.PreSail.readReg Model.Register.SPESampleInFlight
        if active then ArmFull.Functions.SPESampleSIMDFPLoadStore () else pure ()) _
      s ready (fun acc base t _ => storeVector_run size rt (base + offset) acc t)]
  cases size <;>
    simp (config := {decide := true}) only [vectorImmediatePrefixModel, vectorMemoryBaseModel,
      vectorBaseModel, id,
      ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale, Nat.reducePow, Nat.reduceMul,
      beq_iff_eq, bind_assoc, pure_bind, map_eq_pure_bind, ArmFull.assert,
      Sail.ConcurrencyInterfaceV1.PreSail.assert, Sail.BitVec.castWidth_eq, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem ldrVectorU_run (size : VTS) (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64)
    (s : State) (ready : MemReady s) :
    ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx
      size.bits .MemOp_LOAD rn.toNat false offset false rt.val (rn.toNat != 31) false s =
      (IsaWitness.Forms.Impl.LdstKit.ldrVectorUProg size rn rt offset).run s := by
  have cfg := execCfg_of_memReady ready
  rw [IsaWitness.Forms.Impl.LdstKit.ldrVectorUProg,
    IsaWitness.Forms.Impl.LdstKit.vectorUnsignedPrefix,
    ← vectorImmediatePrefix_run size 4460 4461 .MemOp_LOAD rn (rn.toNat != 31)
      (fun acc base => loadVectorModel size rt (base + offset) acc) _
      s ready (fun acc base t agree =>
        loadVector_runWith size rt (base + offset) acc t
          (fun v out h => read_ok_execConfig _ _ _ t v out h (agree.symm ▸ cfg)))]
  cases size <;>
    simp (config := {decide := true}) only [vectorImmediatePrefixModel, vectorMemoryBaseModel,
      vectorBaseModel, id, loadVectorModel,
      ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale, Nat.reducePow, Nat.reduceMul,
      beq_iff_eq, bind_assoc, pure_bind, map_eq_pure_bind, ArmFull.assert,
      Sail.ConcurrencyInterfaceV1.PreSail.assert, Sail.BitVec.castWidth_eq, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] <;> rfl

/-! ### 2. PC-relative literal (`SimdFpLiteral`) -/

def vectorLiteralModel (size : VPS) (rt : Fin 32) (offset : BitVec 64) : ArmFull.SailM Unit := do
  let pc ← ArmFull.Functions.PC_read ()
  ArmFull.Functions.CheckFPEnabled64 ()
  let acc ← ArmFull.Functions.CreateAccDescASIMD .MemOp_LOAD false false
  loadVectorModel size.transfer rt (pc + offset) acc

private theorem literal_exact (size : VPS) (rt : Fin 32) (offset : BitVec 64) :
    ArmFull.Functions.execute_aarch64_instrs_memory_literal_simdfp false offset size.transfer.bytes
      rt.val false = vectorLiteralModel size rt offset := by
  cases size <;>
    simp only [ArmFull.Functions.execute_aarch64_instrs_memory_literal_simdfp, vectorLiteralModel,
      loadVectorModel, IsaWitness.Forms.Impl.LdstKit.VectorPairSize.transfer,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale, map_eq_pure_bind, bind_assoc,
      pure_bind, Sail.BitVec.castWidth_eq, Nat.reducePow, Nat.reduceMul] <;> rfl

theorem vectorLiteral_run (size : VPS) (rt : Fin 32) (offset : BitVec 64)
    (s : State) (ready : MemReady s) :
    ArmFull.Functions.execute_aarch64_instrs_memory_literal_simdfp false offset size.transfer.bytes
      rt.val false s =
      (IsaWitness.Forms.Impl.LdstKit.vectorLiteralProg size rt offset).run s := by
  rw [literal_exact, IsaWitness.Forms.Impl.LdstKit.vectorLiteralProg, hRun1.run_peek]
  change _ = (SimdAccess.checkFpen _).run s
  rw [← hSA.checkFpen_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold vectorLiteralModel ArmFull.Functions.PC_read ArmFull.Functions.CheckFPEnabled64
  cases h : ArmFull.Functions.AArch64_CheckFPEnabled () s with
  | error err t =>
    simp only [Bind.bind, EStateM.bind, Sail.ConcurrencyInterfaceV1.PreSail.readReg_apply, h]
  | ok success t =>
    cases success
    have same := hSA.checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 h
    have ht := sameMemReady ready same
    have desc := hAD1.createAccDescASIMD_run .MemOp_LOAD false false t ht
    have hacc : (IsaWitness.Forms.Impl.Mem.accASIMDProg .MemOp_LOAD false false
        (IsaWitness.Forms.Impl.LdstKit.loadVector size.transfer rt (s.regs._PC + offset))).run t =
        (IsaWitness.Forms.Impl.LdstKit.loadVector size.transfer rt (s.regs._PC + offset)
          (Mem.accASIMD0 .MemOp_LOAD false false (Mem.adDraw t) t.regs)).run
          (skipState (Mem.accVectorSites t.regs) (bumpState 769 t)) :=
      hAD0.accASIMDProg_run .MemOp_LOAD false false
        (IsaWitness.Forms.Impl.LdstKit.loadVector size.transfer rt (s.regs._PC + offset)) t
    simp only [Bind.bind, EStateM.bind, Sail.ConcurrencyInterfaceV1.PreSail.readReg_apply,
      h, desc, hacc]
    let out := skipState (Mem.accVectorSites t.regs) (bumpState 769 t)
    have hout : ReadyBtiStep.ExecutionConfig out.regs := by
      have sameOut : out.regs = s.regs := by
        simp only [out, hRun0.skipState_regs, hReg.bump_regs, same]
      rw [sameOut]
      exact execCfg_of_memReady ready
    exact loadVector_runWith size.transfer rt (s.regs._PC + offset) _ out
      (fun v after hread => read_ok_execConfig _ _ _ out v after hread hout)

/-! ### 3. Ordered (`SimdFpOrdered`) -/

def orderedVectorModel (size : VTS) (load : Bool) (rn : BitVec 5) (rt : Fin 32)
    (offset : BitVec 64) : ArmFull.SailM Unit := do
  ArmFull.Functions.CheckFPAdvSIMDEnabled64 ()
  vectorMemoryBaseModel size 4428 4429 (IsaWitness.Forms.Impl.LdstKit.structureOp load) rn
    (rn.toNat != 31)
    (IsaWitness.Forms.Impl.Mem.markASIMDAcqRel (IsaWitness.Forms.Impl.LdstKit.structureOp load))
    (fun acc base =>
      if load then loadVectorModel size rt (base + offset) acc
      else do
        let value ← ArmFull.Functions.V_read rt.val size.bits
        ArmFull.Functions.Mem_set (base + offset) size.bytes acc value
        let active ← Sail.ConcurrencyInterfaceV1.PreSail.readReg Model.Register.SPESampleInFlight
        if active then ArmFull.Functions.SPESampleSIMDFPLoadStore () else pure ())

private theorem orderedVector_exact (size : VTS) (load : Bool) (rn : BitVec 5) (rt : Fin 32)
    (offset : BitVec 64) :
    ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered
      size.bits (IsaWitness.Forms.Impl.LdstKit.structureOp load) rn.toNat offset false rt.val
      (rn.toNat != 31) false = orderedVectorModel size load rn rt offset := by
  cases load <;> cases size <;>
    simp (config := {decide := true}) only [
      ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered,
      orderedVectorModel, vectorMemoryBaseModel, vectorBaseModel,
      IsaWitness.Forms.Impl.LdstKit.structureOp, loadVectorModel,
      createAccDescASIMDAcqRel_eq_bind,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale, Nat.reducePow, Nat.reduceMul,
      map_eq_pure_bind, bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq, beq_iff_eq,
      ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert, Bool.true_eq, Bool.false_eq_true,
      Bool.not_false, ↓reduceIte] <;> rfl

theorem orderedVector_run (size : VTS) (load : Bool) (rn : BitVec 5) (rt : Fin 32)
    (offset : BitVec 64) (s : State) (ready : MemReady s) :
    ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered
      size.bits (IsaWitness.Forms.Impl.LdstKit.structureOp load) rn.toNat offset false rt.val
      (rn.toNat != 31) false s =
      (IsaWitness.Forms.Impl.LdstKit.orderedVectorProg size load rn rt offset).run s := by
  rw [orderedVector_exact, IsaWitness.Forms.Impl.LdstKit.orderedVectorProg]
  change _ = (SimdAccess.checkAdvSimd _).run s
  rw [← hSA.checkAdvSimd_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold orderedVectorModel ArmFull.Functions.CheckFPAdvSIMDEnabled64
  cases enabled : ArmFull.Functions.AArch64_CheckFPAdvSIMDEnabled () s with
  | error err t => simp only [Bind.bind, EStateM.bind, enabled]
  | ok done t =>
    cases done
    have kept := checkAdvSimd_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 enabled
    simp only [Bind.bind, EStateM.bind, enabled]
    apply vectorMemoryBase_run size _ _ _ _ _ _ _ _ t (sameMemReady ready kept)
    intro acc base u same
    cases load with
    | false => exact storeVector_run size rt _ acc u
    | true =>
      apply loadVector_runWith
      intro v out h
      have cfg : ReadyBtiStep.ExecutionConfig u.regs := by
        rw [same, kept]
        exact execCfg_of_memReady ready
      exact read_ok_execConfig _ _ _ u v out h cfg

end IsaWitness.ModelIface.Decode.FormsStep.SimdFpBaseKernel
