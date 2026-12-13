/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Kit.LoadStore.RegOffset.Defs
import IsaWitness.ModelIface.Step.Kit.LoadStore.RegOffset.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.Regime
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Reads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Reads.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Effects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! # LOAD/STORE kit: register offset

`execute_aarch64_instrs_memory_single_general_register` is `ExtendReg m ext shift 64` followed by
    the shared body
(`reg_eq`) at draw sites 4546/4547. `ExtendReg` reads `X[m]` (XZR for 31) and draws its two
    overwritten sites
(`AddSubExtend.extendReg_run`); the rest is `loadProg`/`storeProg` with no writeback. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.Forms.AddSubExtend (regValue extendSites extendReg_run)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit
noncomputable section

theorem xm_read (Rm : BitVec 5) (s : State) : X_read (Rm.toNat : Int) 64 s = .ok (rd64 Rm s.regs) s
    :=
  by
  rw [IsaWitness.Std.Regs.x_read64_total_spec _ _ Rm.isLt]
  rfl

theorem regLoad_run (dsz regsize : Nat) (signed : Bool)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤ regsize) (Rn Rt Rm : BitVec 5)
        (ext : ExtendType) (sh : Nat)
    (hsh : sh ≤ 4) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_register dsz ext Rm.toNat .MemOp_LOAD Rn.toNat
        false false regsize
      false sh signed Rt.toNat true false false s =
      (regLoadProg dsz regsize signed Rn Rt Rm ext sh).run s := by
  rw [reg_eq, regLoadProg, Prog.run_peek, run_bumps]
  refine (bind_okS (extendReg_run 64 ext sh Rm (rd64 Rm s.regs) s (by omega) hsh (xm_read Rm s))).trans ?_
  exact loadB_run _ _ _ _ dsz regsize signed hd hr hfit Rn Rt _ false false false true _
    (memReady_regs (bumpsState_regs _ _) hm)

theorem regStore_run (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (regsize : Nat)
    (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat) (hsh : sh ≤ 4) (s : State) (hm : MemReady s)
        :
    execute_aarch64_instrs_memory_single_general_register dsz ext Rm.toNat .MemOp_STORE Rn.toNat
        false false regsize
      false sh false Rt.toNat true false false s =
      (regStoreProg dsz Rn Rt Rm ext sh).run s := by
  rw [reg_eq, regStoreProg, Prog.run_peek, run_bumps]
  refine (bind_okS (extendReg_run 64 ext sh Rm (rd64 Rm s.regs) s (by omega) hsh (xm_read Rm s))).trans ?_
  exact storeB_run _ _ _ _ dsz hd regsize Rn Rt _ false false false false true _
    (memReady_regs (bumpsState_regs _ _) hm)

theorem bit3_cases (b : BitVec 3) :
    b = 0#3 ∨ b = 1#3 ∨ b = 2#3 ∨ b = 3#3 ∨ b = 4#3 ∨ b = 5#3 ∨ b = 6#3 ∨ b = 7#3 := by
  revert b; decide

/-! ## Reads and effects -/

theorem regLoadProg_reads (dsz regsize : Nat) (signed : Bool) (Rn Rt Rm : BitVec 5)
    (ext : ExtendType) (sh : Nat) :
    (regLoadProg dsz regsize signed Rn Rt Rm ext sh).Reads ldstReads :=
  .peek (fun _ _ h => IsaWitness.Std.Forms.AddSubShift.rd64_agree Rm (toReadsList h)) fun _ =>
    bumps_reads _ _ (loadProg_reads _ _ _ _ _ _ _ _ _ _ _ _)

theorem regStoreProg_reads (dsz : Nat) (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat) :
    (regStoreProg dsz Rn Rt Rm ext sh).Reads ldstReads :=
  .peek (fun _ _ h => IsaWitness.Std.Forms.AddSubShift.rd64_agree Rm (toReadsList h)) fun _ =>
    bumps_reads _ _ (storeProg_reads _ _ _ _ _ _ _ _ _ _ _)

theorem bumps_fx (ks : List Nat) {p : Prog} (h : Fx p) : Fx (bumps ks p) :=
  ⟨bumps_writes ks h.w, bumps_calls ks h.c, bumps_choices ks h.k⟩

theorem regLoadProg_fx (dsz regsize : Nat) (signed : Bool) (Rn Rt Rm : BitVec 5) (ext : ExtendType)
    (sh : Nat) :
    Fx (regLoadProg dsz regsize signed Rn Rt Rm ext sh) :=
  peek_fx fun _ => bumps_fx _ (loadProg_fx _ _ _ _ _ _ _ _ _ _ _ _)

theorem regStoreProg_fx (dsz : Nat) (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat) :
    Fx (regStoreProg dsz Rn Rt Rm ext sh) :=
  peek_fx fun _ => bumps_fx _ (storeProg_fx _ _ _ _ _ _ _ _ _ _ _)

theorem regDecode_run (ok b : Bool) (ks : List Nat) (k : Prog) (m : SailM Unit) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = b) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
        (hm : ∀ u : State, u.regs = s.regs → m u = k.run u) :
    (if ok then regOkM m (bumpsState ks s) else regUndefM s) = (regDecode ok b ks k).run s := by
  have hr := bumpsState_regs ks s
  cases ok
  · simp only [regDecode, Bool.false_eq_true, ↓reduceIte]
    exact EodCases.eod_bind b _ undefProg s hb nrw aa64 rfl
  · simp only [regDecode, ↓reduceIte, run_bumps]
    exact EodCases.eod_bind b m k _ (by rw [hr]; exact hb) (by rw [hr]; exact nrw)
        (by rw [hr]; exact aa64)
      (hm _ hr)

theorem regDecode_reads (ok b : Bool) (ks : List Nat) {k : Prog} (hk : k.Reads ldstReads) :
    (regDecode ok b ks k).Reads ldstReads := by
  unfold regDecode
  split
  · exact bumps_reads _ _ (EodCases.eodW_reads ldstReads_bti b hk)
  · exact EodCases.eodW_reads ldstReads_bti b (.raise fun _ _ _ => rfl)

theorem regDecode_fx (ok b : Bool) (ks : List Nat) {k : Prog} (hk : Fx k) : Fx
    (regDecode ok b ks k) := by
  unfold regDecode
  split
  · exact bumps_fx _ (eodW_fx b hk)
  · exact eodW_fx b (raise_fx _)

end

end IsaWitness.Std.LdstKit

