/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.Model.Add2
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.RangeTransfer
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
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
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpBaseKernel
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpImmRegKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel
public import IsaWitness.Forms.SimdFpPair.Data

/-!
# `IsaWitness.ModelIface.Decode.FormsStep.SimdFpPairKernel` (D934 / D969)

Mechanically ported from v10 `IsaWitness/Std/Kit/LoadStore/SIMDFPPair*.lean`:
shared execution lowering lemmas for SIMD/FP pair loads & stores (`SimdFpPair`).
-/

@[expose] public noncomputable section
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.MemStep
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit (readV_run)
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpBaseKernel
  (VTS VPS VPA vts_width sameMemReady execCfg_of_memReady read_ok_execConfig
   vectorSet_ok_execConfig vectorBaseModel vectorBase_runWith)
open IsaWitness.ModelIface.Decode.FormsStep.SimdFpImmRegKernel
  (vectorPairExitModel vectorPairExit_run)
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel
  (bumpsState_regs run_bumps)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdFpPairKernel

variable
  [hGPR : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [hSP0 : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [hSP1 : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]
  [hEC : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [hAl : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [hBE : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
  [hSg : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [hWbD : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [hWb : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Writeback.Facts]
  [hAEL0 : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescEL0.Facts]
  [hMS : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [hSF1 : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Add1.Facts]
  [hSeq : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts]
  [hSPF : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts]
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

private theorem occLabel_run (site : Nat) (s : State) :
    (Sail.ConcurrencyInterfaceV1.PreSail.occLabel site : ArmFull.SailM _) s =
      .ok (nextLabel site s) (bumpState site s) :=
  rfl

private theorem bind_okS {α β : Type} {m : ArmFull.SailM α} {f : α → ArmFull.SailM β}
    {s s' : State} {a : α} (h : m s = .ok a s') : (m >>= f) s = f a s' := by
  simp only [Bind.bind, EStateM.bind, h]

def pairDraws (mode : VPA) (size : VPS) : List (Nat × Nat) :=
  mode.sites.zip [64, size.transfer.bits, size.transfer.bits]

private theorem pairDraws_sites (mode : VPA) (size : VPS) :
    (pairDraws mode size).map Prod.fst = mode.sites := by
  cases mode <;> rfl

def discardVectorDraws : List (Nat × Nat) → ArmFull.SailM Unit
  | [] => pure ()
  | (site, width) :: rest => do
      let _ ← Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at
        (← Sail.ConcurrencyInterfaceV1.PreSail.occLabel site) width
      discardVectorDraws rest

private theorem discardVectorDraws_run (draws : List (Nat × Nat)) (s : State) :
    discardVectorDraws draws s = .ok () (BtiStep.bumpsState (draws.map Prod.fst) s) := by
  induction draws generalizing s with
  | nil => rfl
  | cons draw draws ih =>
    obtain ⟨site, width⟩ := draw
    simp only [discardVectorDraws, BtiStep.bumpsState, List.map_cons, List.foldl_cons]
    refine (bind_okS (occLabel_run site s)).trans ?_
    refine (bind_okS (rfl : (Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at
      (nextLabel site s) width : ArmFull.SailM _) (bumpState site s) = .ok _ _)).trans ?_
    exact ih (bumpState site s)

def pairPrefixModel (mode : VPA) (size : VPS) (op : Model.MemOp) (rn : BitVec 5)
    (m : Model.AccessDescriptor → BitVec 64 → ArmFull.SailM Unit) : ArmFull.SailM Unit := do
  ArmFull.Functions.CheckFPEnabled64 ()
  discardVectorDraws (pairDraws mode size)
  let acc ← ArmFull.Functions.CreateAccDescASIMD op mode.nonTemp (mode.writeback || rn.toNat != 31)
  let base ← vectorBaseModel rn
  m acc base

theorem pairPrefix_run (mode : VPA) (size : VPS) (op : Model.MemOp) (rn : BitVec 5)
    (m : Model.AccessDescriptor → BitVec 64 → ArmFull.SailM Unit)
    (k : Model.AccessDescriptor → BitVec 64 → Prog)
    (s : State) (ready : MemReady s)
    (tail : ∀ acc base t, t.regs = s.regs → m acc base t = (k acc base).run t) :
    pairPrefixModel mode size op rn m s =
      (IsaWitness.Forms.Impl.LdstKit.pairPrefix mode op rn k).run s := by
  rw [IsaWitness.Forms.Impl.LdstKit.pairPrefix]
  change _ = (SimdAccess.checkFpen _).run s
  rw [← hSA.checkFpen_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold pairPrefixModel ArmFull.Functions.CheckFPEnabled64
  cases h : ArmFull.Functions.AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, h]
  | ok value t =>
    cases value
    let drawn := BtiStep.bumpsState mode.sites t
    have setup : discardVectorDraws (pairDraws mode size) t = .ok () drawn := by
      rw [discardVectorDraws_run, pairDraws_sites]
    have agree : drawn.regs = s.regs :=
      (bumpsState_regs mode.sites t).trans
        (hSA.checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 h)
    have descriptor := hAD1.createAccDescASIMD_run op mode.nonTemp
      (mode.writeback || rn.toNat != 31) drawn (sameMemReady ready agree)
    have hacc : (IsaWitness.Forms.Impl.Mem.accASIMDProg op mode.nonTemp
        (mode.writeback || rn.toNat != 31)
        (fun acc => IsaWitness.Forms.Impl.LdstKit.baseProg rn (k acc))).run drawn =
        (IsaWitness.Forms.Impl.LdstKit.baseProg rn
          (k (Mem.accASIMD0 op mode.nonTemp (mode.writeback || rn.toNat != 31)
            (Mem.adDraw drawn) drawn.regs))).run
          (skipState (Mem.accVectorSites drawn.regs) (bumpState 769 drawn)) :=
      hAD0.accASIMDProg_run op mode.nonTemp (mode.writeback || rn.toNat != 31)
        (fun acc => IsaWitness.Forms.Impl.LdstKit.baseProg rn (k acc)) drawn
    have hbp : ∀ k, (IsaWitness.Forms.Impl.BtiStep.bumps mode.sites k).run t =
        k.run (BtiStep.bumpsState mode.sites t) := fun k => run_bumps _ k t
    let out := skipState (Mem.accVectorSites drawn.regs) (bumpState 769 drawn)
    have outAgree : out.regs = s.regs := by
      simp only [out, hRun0.skipState_regs, hReg.bump_regs, agree]
    simp only [Bind.bind, EStateM.bind, h]
    rw [hbp, hacc]
    refine (bind_okS setup).trans ?_
    refine (bind_okS descriptor).trans ?_
    exact vectorBase_runWith rn _ _ out (sameMemReady ready outAgree)
      (fun base t agree' => tail _ base t (agree'.trans outAgree))

def storeVectorPairModel (size : VTS) (rt rt2 : Fin 32) (address : BitVec 64)
    (acc : Model.AccessDescriptor) (m : ArmFull.SailM Unit) : ArmFull.SailM Unit := do
  let v1 ← ArmFull.Functions.V_read rt.val size.bits
  let v2 ← ArmFull.Functions.V_read rt2.val size.bits
  ArmFull.Functions.Mem_set (Sail.BitVec.addInt address 0) size.bytes acc v1
  ArmFull.Functions.Mem_set (Sail.BitVec.addInt address (size.bytes : Int)) size.bytes acc v2
  m

theorem storeVectorPair_run (size : VTS) (rt rt2 : Fin 32) (address : BitVec 64)
    (acc : Model.AccessDescriptor) (model : ArmFull.SailM Unit) (program : Prog) (s : State)
    (tail : ∀ v1 v2 mid out,
      ArmFull.Functions.Mem_set (Sail.BitVec.addInt address 0) size.bytes acc v1 s = .ok () mid →
      ArmFull.Functions.Mem_set (Sail.BitVec.addInt address (size.bytes : Int)) size.bytes acc v2 mid =
        .ok () out →
      model out = program.run out) :
    storeVectorPairModel size rt rt2 address acc model s =
      (IsaWitness.Forms.Impl.LdstKit.storeVectorPair size rt rt2 address acc program).run s := by
  rw [IsaWitness.Forms.Impl.LdstKit.storeVectorPair, hRun1.run_peek, hRun1.run_peek]
  unfold storeVectorPairModel
  refine (bind_okS (readV_run rt size.bits (vts_width size) s)).trans ?_
  refine (bind_okS (readV_run rt2 size.bits (vts_width size) s)).trans ?_
  rw [hRun1.run_call]
  have hrv1 : IsaWitness.Forms.Impl.SimdReg.readV rt size.bits s.regs =
      SimdReg.readV rt size.bits s.regs := rfl
  have hrv2 : IsaWitness.Forms.Impl.SimdReg.readV rt2 size.bits s.regs =
      SimdReg.readV rt2 size.bits s.regs := rfl
  simp only [Call.run, Mem.Call.run, hrv1, hrv2]
  cases left : ArmFull.Functions.Mem_set (Sail.BitVec.addInt address 0) size.bytes acc
      (SimdReg.readV rt size.bits s.regs) s with
  | error e mid => simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, left]
  | ok value mid =>
    cases value
    simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, left, hRun1.run_call]
    cases right : ArmFull.Functions.Mem_set (Sail.BitVec.addInt address (size.bytes : Int)) size.bytes
        acc (SimdReg.readV rt2 size.bits s.regs) mid with
    | error e out => simp only [Call.run, Mem.Call.run, right]
    | ok value out =>
      cases value
      simp only [Call.run, Mem.Call.run, right]
      exact tail _ _ mid out left right

def strVectorPairModel (mode : VPA) (size : VPS) (rn : BitVec 5) (rt rt2 : Fin 32)
    (offset : BitVec 64) : ArmFull.SailM Unit :=
  pairPrefixModel mode size .MemOp_STORE rn (fun acc base =>
    storeVectorPairModel size.transfer rt rt2 (mode.accessAddress base offset) acc
      (vectorPairExitModel mode rn (base + offset)))

theorem strVectorPair_lower (mode : VPA) (size : VPS) (rn : BitVec 5) (rt rt2 : Fin 32)
    (offset : BitVec 64) (s : State) (ready : MemReady s) :
    strVectorPairModel mode size rn rt rt2 offset s =
      (IsaWitness.Forms.Impl.LdstKit.strVectorPairProg mode size rn rt rt2 offset).run s := by
  unfold strVectorPairModel IsaWitness.Forms.Impl.LdstKit.strVectorPairProg
  refine pairPrefix_run mode size .MemOp_STORE rn _ _ s ready (fun acc base t same => ?_)
  apply storeVectorPair_run
  intro v1 v2 mid out left right
  apply vectorPairExit_run
  intro _
  have el0 : t.regs.PSTATE.EL = 0#2 := by rw [same, ready.el0]
  exact hSPF.store_ok_el0 _ _ _ _ mid out right (hSPF.store_ok_el0 _ _ _ _ t mid left el0)

def readVectorPairModel (size : VTS) (address : BitVec 64) (acc : Model.AccessDescriptor)
    (m : BitVec size.bits → BitVec size.bits → ArmFull.SailM Unit) : ArmFull.SailM Unit := do
  let left ← ArmFull.Functions.Mem_read (Sail.BitVec.addInt address 0) size.bytes acc
  let right ← ArmFull.Functions.Mem_read (Sail.BitVec.addInt address (size.bytes : Int)) size.bytes acc
  m left right

theorem readVectorPair_run (size : VTS) (address : BitVec 64) (acc : Model.AccessDescriptor)
    (m : BitVec size.bits → BitVec size.bits → ArmFull.SailM Unit)
    (k : BitVec size.bits → BitVec size.bits → Prog)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs)
    (after : ∀ left right t, ReadyBtiStep.ExecutionConfig t.regs →
      m left right t = (k left right).run t) :
    readVectorPairModel size address acc m s =
      (IsaWitness.Forms.Impl.LdstKit.readVectorPair size address acc k).run s := by
  rw [IsaWitness.Forms.Impl.LdstKit.readVectorPair, hRun1.run_call]
  unfold readVectorPairModel
  cases left : ArmFull.Functions.Mem_read (Sail.BitVec.addInt address 0) size.bytes acc s with
  | error e t => simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, left]
  | ok v t =>
    simp only [Call.run, Mem.Call.run, Bind.bind, EStateM.bind, left, hRun1.run_call]
    cases right : ArmFull.Functions.Mem_read (Sail.BitVec.addInt address (size.bytes : Int))
        size.bytes acc t with
    | error e out => simp only [Call.run, Mem.Call.run, right]
    | ok w out =>
      simp only [Call.run, Mem.Call.run, right]
      have first := read_ok_execConfig _ _ _ s v t left ready
      have second := read_ok_execConfig _ _ _ t w out right first
      exact after v w out second

private theorem unknownBits_model (n : Nat) :
    ArmFull.Functions.__UNKNOWN_bits n = (do
      let label ← Sail.ConcurrencyInterfaceV1.PreSail.occLabel 6
      Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at label n :
        ArmFull.SailM (BitVec n)) := by
  unfold ArmFull.Functions.__UNKNOWN_bits
  simp only [map_eq_pure_bind, bind_assoc]
  change (do
    let label ← Sail.ConcurrencyInterfaceV1.PreSail.occLabel 6
    let value ← Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at label n
    pure (Sail.BitVec.castWidth value : BitVec n) : ArmFull.SailM (BitVec n)) = _
  simp only [Sail.BitVec.castWidth_eq, bind_pure]

def pairUnknownModel (size : VTS) (unknown : Bool) (left right : BitVec size.bits)
    (m : BitVec size.bits → BitVec size.bits → ArmFull.SailM Unit) : ArmFull.SailM Unit :=
  if unknown then do
    let v ← ArmFull.Functions.__UNKNOWN_bits size.bits
    let w ← ArmFull.Functions.__UNKNOWN_bits size.bits
    m v w
  else m left right

theorem pairUnknown_run (size : VTS) (unknown : Bool) (left right : BitVec size.bits)
    (m : BitVec size.bits → BitVec size.bits → ArmFull.SailM Unit)
    (k : BitVec size.bits → BitVec size.bits → Prog)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs)
    (after : ∀ v w t, ReadyBtiStep.ExecutionConfig t.regs → m v w t = (k v w).run t) :
    pairUnknownModel size unknown left right m s =
      (IsaWitness.Forms.Impl.LdstKit.pairUnknown size unknown left right k).run s := by
  cases unknown
  · exact after left right s ready
  · have cfg : ReadyBtiStep.ExecutionConfig (bumpState 6 (bumpState 6 s)).regs := ready
    simp only [IsaWitness.Forms.Impl.LdstKit.pairUnknown, pairUnknownModel, Bool.true_eq,
      ↓reduceIte, unknownBits_model, bind_assoc, Undef.run, hRun1.run_choose, Bind.bind,
      EStateM.bind, occLabel_run,
      Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at,
      Sail.ConcurrencyInterfaceV1.PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, Pure.pure, EStateM.pure]
    exact after _ _ _ cfg

def writeVectorPairModel (rt rt2 : Fin 32) {bits : Nat} (v w : BitVec bits)
    (m : ArmFull.SailM Unit) : ArmFull.SailM Unit := do
  ArmFull.Functions.V_set rt.val bits v
  ArmFull.Functions.V_set rt2.val bits w
  m

theorem writeVectorPair_run (rt rt2 : Fin 32) {bits : Nat} (valid : SimdReg.Width bits)
    (v w : BitVec bits) (m : ArmFull.SailM Unit) (k : Prog)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs)
    (after : ∀ t, ReadyBtiStep.ExecutionConfig t.regs → m t = k.run t) :
    writeVectorPairModel rt rt2 v w m s =
      (IsaWitness.Forms.Impl.LdstKit.writeVectorPair rt rt2 v w k).run s := by
  rw [IsaWitness.Forms.Impl.LdstKit.writeVectorPair]
  have htp1 : (IsaWitness.Forms.Impl.Prog.thenProg
      (IsaWitness.Forms.Impl.SimdReg.writeV rt fun _ => v)
      (IsaWitness.Forms.Impl.Prog.thenProg
        (IsaWitness.Forms.Impl.SimdReg.writeV rt2 fun _ => w) k)).run s =
      (Prog.thenProg (SimdReg.writeV rt fun _ => v)
        (Prog.thenProg (SimdReg.writeV rt2 fun _ => w) k)).run s := rfl
  rw [htp1, hSeq.thenProg_run]
  unfold writeVectorPairModel
  simp only [Bind.bind, EStateM.bind]
  rw [← hSVS.writeV_run rt valid (fun _ => v) s ready]
  cases first : ArmFull.Functions.V_set rt.val bits v s with
  | error e t => simp only [Bind.bind, EStateM.bind, first]
  | ok a t =>
    cases a
    simp only [Bind.bind, EStateM.bind, first, hSeq.thenProg_run]
    have tReady := vectorSet_ok_execConfig rt valid v s t first ready
    rw [← hSVS.writeV_run rt2 valid (fun _ => w) t tReady]
    cases second : ArmFull.Functions.V_set rt2.val bits w t with
    | error e out => simp only [second]
    | ok value out =>
      cases value
      simp only [second]
      exact after out (vectorSet_ok_execConfig rt2 valid w t out second tReady)

def ldrVectorPairModel (mode : VPA) (size : VPS) (rn : BitVec 5) (rt rt2 : Fin 32)
    (offset : BitVec 64) (unknown : Bool) : ArmFull.SailM Unit :=
  pairPrefixModel mode size .MemOp_LOAD rn (fun acc base =>
    readVectorPairModel size.transfer (mode.accessAddress base offset) acc (fun left right =>
      pairUnknownModel size.transfer unknown left right (fun v w =>
        writeVectorPairModel rt rt2 v w (vectorPairExitModel mode rn (base + offset)))))

theorem ldrVectorPair_lower (mode : VPA) (size : VPS) (rn : BitVec 5) (rt rt2 : Fin 32)
    (offset : BitVec 64) (unknown : Bool) (s : State) (ready : MemReady s) :
    ldrVectorPairModel mode size rn rt rt2 offset unknown s =
      (IsaWitness.Forms.Impl.LdstKit.ldrVectorPairProg mode size rn rt rt2 offset unknown).run s := by
  have cfg := execCfg_of_memReady ready
  unfold ldrVectorPairModel IsaWitness.Forms.Impl.LdstKit.ldrVectorPairProg
  refine pairPrefix_run mode size .MemOp_LOAD rn _ _ s ready (fun acc base t agree => ?_)
  refine readVectorPair_run _ _ acc _ _ t (agree.symm ▸ cfg) (fun left right out ready' => ?_)
  refine pairUnknown_run _ _ left right _ _ out ready' (fun v w mid midReady => ?_)
  refine writeVectorPair_run rt rt2 (vts_width size.transfer) v w _ _ mid midReady
    (fun final finalReady => ?_)
  exact vectorPairExit_run mode rn (base + offset) final (fun _ => finalReady.el0)

def frozenVectorPair (mode : VPA) (size : VPS) (op : Model.MemOp) (rn : BitVec 5)
    (rt rt2 : Fin 32) (offset : BitVec 64) (unknown : Bool) : ArmFull.SailM Unit :=
  match mode with
  | .nonTemporal =>
      ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_no_alloc size.transfer.bits op
        rn.toNat true offset false unknown rt.val rt2.val (rn.toNat != 31) false
  | _ =>
      ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_post_idx size.transfer.bits op
        rn.toNat false offset mode.postIndex unknown rt.val rt2.val
        (mode.writeback || rn.toNat != 31) mode.writeback

private theorem strVectorPair_exact (mode : VPA) (size : VPS) (rn : BitVec 5) (rt rt2 : Fin 32)
    (offset : BitVec 64) :
    frozenVectorPair mode size .MemOp_STORE rn rt rt2 offset false =
      strVectorPairModel mode size rn rt rt2 offset := by
  cases mode <;> cases size <;>
    simp (config := {decide := true}) only [frozenVectorPair, strVectorPairModel, pairPrefixModel,
      vectorPairExitModel, storeVectorPairModel, vectorBaseModel, discardVectorDraws, pairDraws,
      ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_no_alloc,
      ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_post_idx,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.nonTemp,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.postIndex,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.writeback,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.accessAddress,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.sites,
      IsaWitness.Forms.Impl.LdstKit.VectorPairSize.transfer,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      List.zip, List.zipWith, Nat.reducePow, Nat.reduceMul, beq_iff_eq, map_eq_pure_bind,
      bind_assoc, pure_bind, ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert,
      Sail.BitVec.castWidth_eq, Bool.not_false, Bool.false_eq_true, Bool.true_eq, Bool.true_or,
      Bool.false_or, ↓reduceIte] <;> rfl

private theorem ldrVectorPairKnown_exact (mode : VPA) (size : VPS) (rn : BitVec 5)
    (rt rt2 : Fin 32) (offset : BitVec 64) :
    frozenVectorPair mode size .MemOp_LOAD rn rt rt2 offset false =
      ldrVectorPairModel mode size rn rt rt2 offset false := by
  cases mode <;> cases size <;>
    simp (config := {decide := true}) only [frozenVectorPair, ldrVectorPairModel, pairPrefixModel,
      vectorPairExitModel, readVectorPairModel, pairUnknownModel, writeVectorPairModel,
      vectorBaseModel, discardVectorDraws, pairDraws,
      ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_no_alloc,
      ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_post_idx,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.nonTemp,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.postIndex,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.writeback,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.accessAddress,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.sites,
      IsaWitness.Forms.Impl.LdstKit.VectorPairSize.transfer,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      List.zip, List.zipWith, Nat.reducePow, Nat.reduceMul, beq_iff_eq, map_eq_pure_bind,
      bind_assoc, pure_bind, ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert,
      Sail.BitVec.castWidth_eq, Bool.not_false, Bool.false_eq_true, Bool.true_eq, Bool.true_or,
      Bool.false_or, ↓reduceIte] <;> rfl

private theorem ldrVectorPairUnknown_exact (mode : VPA) (size : VPS) (rn : BitVec 5)
    (rt rt2 : Fin 32) (offset : BitVec 64) :
    frozenVectorPair mode size .MemOp_LOAD rn rt rt2 offset true =
      ldrVectorPairModel mode size rn rt rt2 offset true := by
  cases mode <;> cases size <;>
    simp (config := {decide := true}) only [frozenVectorPair, ldrVectorPairModel, pairPrefixModel,
      vectorPairExitModel, readVectorPairModel, pairUnknownModel, writeVectorPairModel,
      vectorBaseModel, discardVectorDraws, pairDraws,
      ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_no_alloc,
      ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_post_idx,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.nonTemp,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.postIndex,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.writeback,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.accessAddress,
      IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.sites,
      IsaWitness.Forms.Impl.LdstKit.VectorPairSize.transfer,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bytes,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.scale,
      IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.bits,
      List.zip, List.zipWith, Nat.reducePow, Nat.reduceMul, beq_iff_eq, map_eq_pure_bind,
      bind_assoc, pure_bind, ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert,
      Sail.BitVec.castWidth_eq, Bool.not_false, Bool.false_eq_true, Bool.true_eq, Bool.true_or,
      Bool.false_or, ↓reduceIte] <;> rfl

theorem strVectorPair_run (mode : VPA) (size : VPS) (rn : BitVec 5) (rt rt2 : Fin 32)
    (offset : BitVec 64) (s : State) (ready : MemReady s) :
    frozenVectorPair mode size .MemOp_STORE rn rt rt2 offset false s =
      (IsaWitness.Forms.Impl.LdstKit.strVectorPairProg mode size rn rt rt2 offset).run s := by
  rw [strVectorPair_exact]
  exact strVectorPair_lower mode size rn rt rt2 offset s ready

theorem ldrVectorPair_run (mode : VPA) (size : VPS) (rn : BitVec 5) (rt rt2 : Fin 32)
    (offset : BitVec 64) (unknown : Bool) (s : State) (ready : MemReady s) :
    frozenVectorPair mode size .MemOp_LOAD rn rt rt2 offset unknown s =
      (IsaWitness.Forms.Impl.LdstKit.ldrVectorPairProg mode size rn rt rt2 offset unknown).run s := by
  have eq : frozenVectorPair mode size .MemOp_LOAD rn rt rt2 offset unknown =
      ldrVectorPairModel mode size rn rt rt2 offset unknown := by
    cases unknown
    · exact ldrVectorPairKnown_exact mode size rn rt rt2 offset
    · exact ldrVectorPairUnknown_exact mode size rn rt rt2 offset
  rw [eq]
  exact ldrVectorPair_lower mode size rn rt rt2 offset unknown s ready

end IsaWitness.ModelIface.Decode.FormsStep.SimdFpPairKernel
