/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3Fetch
public import IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.Outcome
public import IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Proof.S3Fetch
public import IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Cycle.Proof.S4Fetch
public import IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
public import IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.Cycle.Proof.S3PartsSat
public import IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEncoding
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEncoding
public import IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
public import IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
public import IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.LoadStore.BigEndian
public import IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
import all IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
public import IsaWitness.Std.Arch.Memory.Internal.StorePair
import all IsaWitness.Std.Arch.Memory.Internal.StorePair

/-!
# S3 Part (d) Gap 2 closure: `ReachExec` → `ExecInv sX sX ∧ DataMemoryBacked sX`

Closes Gap 2 (`reachExecInv`) of `S3PartTaken`: from `S3Hyp inv s c acc` and
`ReachExec s sF sX drawn w`, the decode-start state `sX` satisfies:
- `ExecInv sX sX` (`CycleExecReady sX`, `ExecFrame sX.regs`, `KernelMaintainedCfg sX.regs`,
  `Register.ShouldAdvanceIT.get sX.regs = false`),
- `DataMemoryBacked sX` (via `S4Fetch.s4_fetchInstr_mapped`, `TakenMemSteps.takenInv_update`,
  `TakenMemSteps.takenInv_translate`, `Mem.Store.applyUpdate_isSome`, and `SetupStable`), and
- `sX.regs.PSTATE.nRW = 0#1`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-! ## `userMid` memory preservation -/

private theorem userMid_mem_eq (s : IsaWitness.Std.State) (enc : __InstrEnc) (w : BitVec 32)
    (step : StepReady s) {t : IsaWitness.Std.State} (actual : userMid enc w s = .ok () t) :
    t.mem = s.mem := by
  have emulator : __CheckForEmulatorTermination enc w s = .ok () s := by
    have off : (readReg Register.__emulator_termination_opcode : SailM (Option (BitVec 32))) s = .ok none s := by
      change EStateM.Result.ok (Register.__emulator_termination_opcode.get s.regs) s = _
      rw [show Register.__emulator_termination_opcode.get s.regs = none from step.cycle.emulatorOff]
    simp only [__CheckForEmulatorTermination, bind, EStateM.bind, off, pure, EStateM.pure]
  obtain ⟨a, pmu, ha⟩ := pmu_ready s step PMU_EVENT_INST_SPEC
  obtain ⟨a', pmu', hMemA, _, _, _, _⟩ := Debug.Off.pmu_quiet s step.off step.user PMU_EVENT_INST_SPEC
  rw [pmu] at pmu'
  cases pmu'
  obtain ⟨c, hCond⟩ := defaultCondition (midFlags a) enc
  let b := bumpState 7631 (midFlags a)
  have hBMem : b.mem = a.mem := rfl
  have hStepB : StepReady b := stepReady_of_same (s := midFlags a) ⟨rfl, rfl, rfl, rfl⟩ (midFlags_ready a ha)
  unfold userMid at actual
  simp only [bind, EStateM.bind, emulator, pmu] at actual
  change (((__DefaultCond enc) >>= fun cc =>
    __SetThisInstrDetails enc w cc >>= fun _ => SPEPreExecution ()) (midFlags a)) = _ at actual
  simp only [bind, EStateM.bind, hCond] at actual
  have details : __SetThisInstrDetails enc w c b = .ok () (recordInstr b enc w c) := rfl
  change (match __SetThisInstrDetails enc w c b with
    | .ok _ s' => SPEPreExecution () s'
    | .error e s' => .error e s') = .ok () t at actual
  rw [details] at actual
  dsimp only at actual
  have hRecReady : StepReady (recordInstr b enc w c) := recordInstr_ready b enc w c hStepB
  obtain ⟨t', spe', hMemT, _, _, _, _⟩ := Debug.Off.spePre_quiet (recordInstr b enc w c) hRecReady.off
  rw [actual] at spe'
  cases spe'
  have hRecMem : (recordInstr b enc w c).mem = b.mem := rfl
  exact hMemT.trans (hRecMem.trans (hBMem.trans hMemA))

/-! ## `SetupStable` register observations -/

private theorem copy_eq_self_of_eq {l : Loc} {a b : Regs} (h : l.copy a b = l.copy b b) : l.copy a b = b :=
  h.trans (UserView.LocAlg.copy_self l b)

theorem setupStable_b64 (k : Bank_BitVec_64)
    (h1 : k ≠ .PMCCNTR_EL0) (h2 : k ≠ .PMOVSCLR_EL0) (h3 : k ≠ .PMOVSSET_EL0)
    (h4 : k ≠ .PMICNTR_EL0) (h5 : k ≠ .SPESampleEvents) :
    SetupStable (fun r : Regs => r.bank_BitVec_64 k) where
  quiet := fun r old => by
    dsimp only [bookkeepingReg]
    rw [RegMap.set_ne _ _ h1, RegMap.set_ne _ _ h2, RegMap.set_ne _ _ h3,
      RegMap.set_ne _ _ h4, RegMap.set_ne _ _ h5]
  flags := fun _ => rfl
  record := fun _ _ _ _ => rfl
  fetch := fun _ _ => rfl

private theorem setupStable_b128 (k : Bank_BitVec_128) :
    SetupStable (fun r : Regs => r.bank_BitVec_128 k) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

private theorem setupStable_b2 (k : Bank_BitVec_2) (hne : k ≠ .SPESampleClass) :
    SetupStable (fun r : Regs => r.bank_BitVec_2 k) where
  quiet := fun _ _ => by dsimp only [bookkeepingReg]; exact RegMap.set_ne _ _ hne
  flags := fun _ => rfl
  record := fun _ _ _ _ => rfl
  fetch := fun _ _ => rfl

private theorem setupStable_bBool (k : Bank_Bool)
    (h1 : k ≠ .InGuardedPage) (h2 : k ≠ .__InstructionStep) (h3 : k ≠ .__ExclusiveMonitorSet)
    (h4 : k ≠ .SPESamplePreviousBranchAddressValid) (h5 : k ≠ .SPESampleSubclassValid)
    (h6 : k ≠ .__last_branch_valid) :
    SetupStable (fun r : Regs => r.bank_Bool k) where
  quiet := fun _ _ => by
    dsimp only [bookkeepingReg]
    rw [RegMap.set_ne _ _ h1, RegMap.set_ne _ _ h2, RegMap.set_ne _ _ h3,
      RegMap.set_ne _ _ h4, RegMap.set_ne _ _ h5, RegMap.set_ne _ _ h6]
  flags := fun _ => by dsimp only [midFlags]; exact RegMap.set_ne _ _ h3
  record := fun _ _ _ _ => rfl
  fetch := fun _ _ => by dsimp only [fetchRegs, Register.InGuardedPage, Register.__InstructionStep, Register.BTypeCompatible, Regs.ref_Bool]; rw [RegMap.set_ne _ _ h1, RegMap.set_ne _ _ h2]

private theorem setupStable_variant : SetupStable (fun r : Regs => r.VariantImplemented) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem setupStable_b32 (k : Bank_BitVec_32) (hne : k ≠ .__ThisInstr) :
    SetupStable (fun r : Regs => r.bank_BitVec_32 k) where
  quiet := fun r old => by
    change (old.bank_BitVec_32.set .__ThisInstr (r.bank_BitVec_32 .__ThisInstr)) k = old.bank_BitVec_32 k
    exact RegMap.set_ne old.bank_BitVec_32 (r.bank_BitVec_32 .__ThisInstr) hne
  flags := fun _ => rfl
  record := fun s _ w _ => by
    change (s.regs.bank_BitVec_32.set .__ThisInstr w) k = s.regs.bank_BitVec_32 k
    exact RegMap.set_ne s.regs.bank_BitVec_32 w hne
  fetch := fun _ _ => rfl

private theorem setupStable_bInt (k : Bank_Int) :
    SetupStable (fun r : Regs => r.bank_Int k) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem setupStable_featureImpl : SetupStable (fun r : Regs => r.FeatureImpl) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

private theorem setupStable_shouldAdvanceIT : SetupStable (fun r : Regs => r.ShouldAdvanceIT) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem setupStable_pstate : SetupStable (fun r : Regs => r.PSTATE) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem setupStable_scrEl3 : SetupStable (fun r : Regs => Register.SCR_EL3.get r) :=
  setupStable_b64 .SCR_EL3 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem setupStable_speInFlight : SetupStable (fun r : Regs => r.bank_Bool .SPESampleInFlight) where
  quiet := fun _ old => by
    simp [bookkeepingReg]
  flags := fun _ => rfl
  record := fun _ _ _ _ => rfl
  fetch := fun _ _ => rfl

private theorem kmc_stable (sF sX : IsaWitness.Std.State) (w : BitVec 32)
    (hStepF : StepReady sF) (hMid : userMid .__A64 w sF = .ok () sX)
    (hKmcF : KernelMaintainedCfg sF.regs) : KernelMaintainedCfg sX.regs := by
  have e32 : ∀ k ∈ ([._EDSCR, .EDESR, ._EDECCR, .EDECR, .SCR] : List Bank_BitVec_32),
      sX.regs.bank_BitVec_32 k = sF.regs.bank_BitVec_32 k := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      exact userMid_stable (setupStable_b32 _ (by decide)) sF .__A64 w hStepF hMid
  have e64 : ∀ k ∈ ([.OSECCR_EL1, .MDSCR_EL1, .PMBLIMITR_EL1, .PMSCR_EL1, .PMSCR_EL2,
      .BRBCR_EL1, .BRBCR_EL2, .MAIR_EL1, .MAIR_EL2, .MAIR_EL3, .SCR_EL3, .HCR_EL2, .TCR_EL1, .TCR_EL2] : List Bank_BitVec_64),
      sX.regs.bank_BitVec_64 k = sF.regs.bank_BitVec_64 k := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact userMid_stable (setupStable_b64 _ (by decide) (by decide) (by decide) (by decide) (by decide)) sF .__A64 w hStepF hMid
  have eSpe : sX.regs.bank_Bool .SPESampleInFlight = sF.regs.bank_Bool .SPESampleInFlight :=
    userMid_stable setupStable_speInFlight sF .__A64 w hStepF hMid
  have eFI : sX.regs.FeatureImpl = sF.regs.FeatureImpl :=
    userMid_stable setupStable_featureImpl sF .__A64 w hStepF hMid
  refine kmc_of_agree (r := sF.regs) (r' := sX.regs) ?_ hKmcF
  intro l hl
  simp only [kmcLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e32 ._EDSCR (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e32 .EDESR (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e32 ._EDECCR (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e64 .OSECCR_EL1 (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e32 .EDECR (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e64 .MDSCR_EL1 (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e64 .PMBLIMITR_EL1 (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e64 .PMSCR_EL1 (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e64 .PMSCR_EL2 (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, eSpe])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e64 .BRBCR_EL1 (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e64 .BRBCR_EL2 (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e64 .MAIR_EL1 (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e64 .MAIR_EL2 (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e64 .MAIR_EL3 (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, eFI])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e64 .SCR_EL3 (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e64 .HCR_EL2 (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e64 .TCR_EL1 (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e64 .TCR_EL2 (by simp)])
  · exact copy_eq_self_of_eq (by simp only [Loc.copy, e32 .SCR (by simp)])

private def isTransCtlLocShape : Loc → Bool
  | .bBitVec_64 k => k != .PMCCNTR_EL0 && k != .PMOVSCLR_EL0 && k != .PMOVSSET_EL0 &&
      k != .PMICNTR_EL0 && k != .SPESampleEvents
  | .bBitVec_128 _ => true
  | .bBitVec_32 k => k != .__ThisInstr
  | .bBitVec_2 k => k != .SPESampleClass
  | .bInt _ => true
  | .bBool k => k != .InGuardedPage && k != .__InstructionStep && k != .__ExclusiveMonitorSet &&
      k != .SPESamplePreviousBranchAddressValid && k != .SPESampleSubclassValid && k != .__last_branch_valid
  | .pstate _ => true
  | .field .FeatureImpl => true
  | .field .VariantImplemented => true
  | _ => false

set_option maxRecDepth 20000 in
private theorem transCtl_shape : ∀ l ∈ ArchFacts.translationControlLocs, isTransCtlLocShape l = true :=
  List.all_eq_true.mp (by decide)

theorem agree_transCtl_userMid (sF sX : IsaWitness.Std.State) (w : BitVec 32)
    (hStepF : StepReady sF) (hMid : userMid .__A64 w sF = .ok () sX) :
    Agree ArchFacts.translationControlLocs sF.regs sX.regs := by
  have hPS : sX.regs.PSTATE = sF.regs.PSTATE :=
    userMid_stable setupStable_pstate sF .__A64 w hStepF hMid
  have hFI : sX.regs.FeatureImpl = sF.regs.FeatureImpl :=
    userMid_stable setupStable_featureImpl sF .__A64 w hStepF hMid
  have hVI : sX.regs.VariantImplemented = sF.regs.VariantImplemented :=
    userMid_stable setupStable_variant sF .__A64 w hStepF hMid
  intro l hl
  have hSh := transCtl_shape l hl
  cases l with
  | bBitVec_64 k =>
    simp only [isTransCtlLocShape, Bool.and_eq_true, bne_iff_ne] at hSh
    have heq := userMid_stable (setupStable_b64 k hSh.1.1.1.1 hSh.1.1.1.2 hSh.1.1.2 hSh.1.2 hSh.2)
      sF .__A64 w hStepF hMid
    exact copy_eq_self_of_eq (by simp only [Loc.copy, heq])
  | bBitVec_128 k =>
    have heq := userMid_stable (setupStable_b128 k) sF .__A64 w hStepF hMid
    exact copy_eq_self_of_eq (by simp only [Loc.copy, heq])
  | bBitVec_32 k =>
    simp only [isTransCtlLocShape, bne_iff_ne] at hSh
    have heq := userMid_stable (setupStable_b32 k hSh) sF .__A64 w hStepF hMid
    exact copy_eq_self_of_eq (by simp only [Loc.copy, heq])
  | bBitVec_2 k =>
    simp only [isTransCtlLocShape, bne_iff_ne] at hSh
    have heq := userMid_stable (setupStable_b2 k hSh) sF .__A64 w hStepF hMid
    exact copy_eq_self_of_eq (by simp only [Loc.copy, heq])
  | bInt k =>
    have heq := userMid_stable (setupStable_bInt k) sF .__A64 w hStepF hMid
    exact copy_eq_self_of_eq (by simp only [Loc.copy, heq])
  | bBool k =>
    simp only [isTransCtlLocShape, Bool.and_eq_true, bne_iff_ne] at hSh
    have heq := userMid_stable
      (setupStable_bBool k hSh.1.1.1.1.1 hSh.1.1.1.1.2 hSh.1.1.1.2 hSh.1.1.2 hSh.1.2 hSh.2)
      sF .__A64 w hStepF hMid
    exact copy_eq_self_of_eq (by simp only [Loc.copy, heq])
  | pstate f =>
    exact copy_eq_self_of_eq (by simp only [Loc.copy, hPS])
  | field f =>
    cases f with
    | FeatureImpl => exact copy_eq_self_of_eq (by simp only [Loc.copy, hFI])
    | VariantImplemented => exact copy_eq_self_of_eq (by simp only [Loc.copy, hVI])
    | _ => simp [isTransCtlLocShape] at hSh
  | _ => simp [isTransCtlLocShape] at hSh

theorem agree_transCtl_fetchRegs (s4 : IsaWitness.Std.State) :
    Agree ArchFacts.translationControlLocs s4.regs (fetchRegs s4 s4.regs._PC) := by
  intro l hl
  have hSh := transCtl_shape l hl
  cases l with
  | bBitVec_64 _ => exact copy_eq_self_of_eq rfl
  | bBitVec_128 _ => exact copy_eq_self_of_eq rfl
  | bBitVec_32 _ => exact copy_eq_self_of_eq rfl
  | bBitVec_2 _ => exact copy_eq_self_of_eq rfl
  | bInt _ => exact copy_eq_self_of_eq rfl
  | bBool k =>
    simp only [isTransCtlLocShape, Bool.and_eq_true, bne_iff_ne] at hSh
    have heq : (fetchRegs s4 s4.regs._PC).bank_Bool k = s4.regs.bank_Bool k := by
      dsimp only [fetchRegs, Register.InGuardedPage, Register.__InstructionStep, Register.BTypeCompatible, Regs.ref_Bool]; rw [RegMap.set_ne _ _ hSh.1.1.1.1.1, RegMap.set_ne _ _ hSh.1.1.1.1.2]
    exact copy_eq_self_of_eq (by simp only [Loc.copy, heq])
  | pstate _ => exact copy_eq_self_of_eq rfl
  | field f =>
    cases f with
    | FeatureImpl => exact copy_eq_self_of_eq rfl
    | VariantImplemented => exact copy_eq_self_of_eq rfl
    | _ => simp [isTransCtlLocShape] at hSh
  | _ => simp [isTransCtlLocShape] at hSh

private theorem bigEndian_run_noNV2 (acctype : AccessType) (s : IsaWitness.Std.State)
    (hEl0 : s.regs.PSTATE.EL = EL0) (hNRW : s.regs.PSTATE.nRW = 0#1)
    (hAA64 : featureAt s.regs .FEAT_AA64EL0 = true) (hNo32 : Regime.noAArch32Above s.regs)
    (hNoNV2 : featureAt s.regs .FEAT_NV2 = false) :
    BigEndian acctype s = .ok (LdstKit.BigEnd.bigEnd0 s.regs) (LdstKit.BigEnd.bigEndState s) := by
  unfold BigEndian
  refine (IsaWitness.Std.Regime.bind_okS (s' := bumpState 739 s)
    (a := oracleChoiceSource.chooseAt .bool (nextLabel 739 s) s.choiceState) ?_).trans ?_
  · simp only [bind, EStateM.bind, occLabel_run, undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get]
    rfl
  have hnv2 : (do pure ((← HaveNV2Ext ()) && (acctype == AccessType.AccessType_NV2))) (bumpState 739 s) =
      .ok false (bumpState 739 s) := by
    unfold HaveNV2Ext
    refine (IsaWitness.Std.Regime.bind_okS (feature_run .FEAT_NV2 (bumpState 739 s))).trans ?_
    have hf : featureAt (bumpState 739 s).regs .FEAT_NV2 = false := hNoNV2
    simp [hf, pure, EStateM.pure]
  refine (IsaWitness.Std.Regime.bind_okS hnv2).trans ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (IsaWitness.Std.Regime.bind_okS (IsaWitness.Std.usingAArch32_run (bumpState 739 s) hNRW hAA64)).trans ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (IsaWitness.Std.Regime.bind_okS (x := readReg Register.PSTATE) (a := (bumpState 739 s).regs.PSTATE)
    (s' := bumpState 739 s) rfl).trans ?_
  have hel : ((bumpState 739 s).regs.PSTATE.EL == EL0) = true := by change (s.regs.PSTATE.EL == EL0) = true; rw [hEl0]; rfl
  simp only [hel, ↓reduceIte]
  refine (IsaWitness.Std.Regime.bind_okS
    (LdstKit.sctlr1_run (bumpState 739 s) hEl0 hNo32 hAA64)).trans ?_
  rfl

/-! ## Core Gap 2 theorems -/

private theorem s4_b64_eq {inv : InventoryWitnesses} {s s4 : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc) {drawn : __InstrEnc × BitVec 32}
    (hRF : ReachFetch s s4 drawn) (k : Bank_BitVec_64) :
    s4.regs.bank_BitVec_64 k = s.regs.bank_BitVec_64 k := by
  obtain ⟨req, s0, s1, s2, s3, hdraws, hpend, hreset, hpref, haddr⟩ := hRF
  have hs0 : s0 = s := cycleDraws_state hdraws
  subst hs0
  have hStep0 : StepReady s0 := userReadyCycle_to_stepReady H.ready H.hnoReset
  have hSame1 := takePending_false_same hStep0.user.aarch64 hpend
  have hStep1 : StepReady s1 := takePending_false_stepReady hStep0 hpend
  have hs2 : s2 = s1 := by
    rw [resetCheck_notReset s1 hStep1.btt] at hreset
    exact (EStateM.Result.ok.inj hreset).2.symm
  subst hs2
  have hsPrefEq : s3 = { s2 with regs := CyclePrefix.pipeRegister.set () s2.regs } :=
    CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hpref
  have hStepPref : StepReady s3 := by rw [hsPrefEq]; exact CyclePrefix.stepReady_Pipe s2 hStep1
  have hAddrRun := userFetchAddr_run s3 hStepPref.user.aarch64
  have hs4 : s4 = { s3 with regs := { s3.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } } :=
    (EStateM.Result.ok.inj (haddr.symm.trans hAddrRun)).2
  have h42 : s4.regs.bank_BitVec_64 k = s2.regs.bank_BitVec_64 k := by
    rw [hs4, hsPrefEq]; rfl
  exact h42.trans (congrArg (fun r : Regs => r.bank_BitVec_64 k) hSame1.1)

/-- From `S3HypBase` and `ReachExec`, the decode-start state `sX` satisfies `ExecInv sX sX` and
`sX.regs.PSTATE.nRW = 0#1`. -/
theorem reachExec_execInv_base {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc)
    {sF sX : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) :
    ExecInv sX sX ∧ sX.regs.PSTATE.nRW = 0#1 ∧ sX.regs.FeatureImpl = s.regs.FeatureImpl := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨hU4, _, _, _, hFI4, _, _, _, _, hSCR4, hIT4⟩ :=
    s4_chain inv s c acc H H.hnoReset s4 drawn hRF
  obtain ⟨w', hEqW, hRegsF, hStepF, _, _, _, _, _, _, _, _⟩ :=
    fetchInstr_ok_facts inv s c acc H H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  have hwEq : w = w' := (Prod.mk.inj hEqW).2
  subst hwEq
  obtain ⟨tX, hMid', hStepX, _⟩ := CycleExecuteFrames.userMid_ready_config sF .__A64 w hStepF
  have htEq : tX = sX := (EStateM.Result.ok.inj (hMid'.symm.trans hMid)).2
  subst tX
  have hA64X : ThisInstrA64 sX.regs := userMid_a64_of_ok w hMid
  have hFIX : sX.regs.FeatureImpl = s.regs.FeatureImpl := by
    have h1 := userMid_stable setupStable_featureImpl sF .__A64 w hStepF hMid
    rw [hRegsF] at h1
    exact h1.trans hFI4
  have hSCRX : Register.SCR_EL3.get sX.regs = Register.SCR_EL3.get s.regs := by
    have h1 := userMid_stable setupStable_scrEl3 sF .__A64 w hStepF hMid
    rw [hRegsF] at h1
    exact h1.trans hSCR4
  have hITX : Register.ShouldAdvanceIT.get sX.regs = false := by
    have h1 := userMid_stable setupStable_shouldAdvanceIT sF .__A64 w hStepF hMid
    rw [hRegsF] at h1
    exact h1.trans hIT4
  have hSveLen : Register.__max_implemented_sveveclen.get sX.regs =
      Register.__max_implemented_sveveclen.get s4.regs := by
    have h1 := userMid_stable (setupStable_bInt .__max_implemented_sveveclen) sF .__A64 w hStepF hMid
    rw [hRegsF] at h1
    exact h1
  have hSmeLen : Register.__max_implemented_smeveclen.get sX.regs =
      Register.__max_implemented_smeveclen.get s4.regs := by
    have h1 := userMid_stable (setupStable_bInt .__max_implemented_smeveclen) sF .__A64 w hStepF hMid
    rw [hRegsF] at h1
    exact h1
  have hfeat : ∀ f, featureAt sX.regs f = featureAt s.regs f := fun f => by simp [featureAt, hFIX]
  have hfeat4 : ∀ f, featureAt sX.regs f = featureAt s4.regs f := fun f => by
    simp [featureAt, hFIX, hFI4]
  have hNonSecX : UserView.NonSecureCycle sX.regs := by
    unfold UserView.NonSecureCycle
    exact ⟨by rw [hfeat]; exact H.nonSecure.1,
      by simpa only [Regime.haveEL, hfeat] using H.nonSecure.2.1,
      by rw [hSCRX]; exact H.nonSecure.2.2⟩
  have hImplX : ImplementationParametersWellFormed sX.regs := by
    unfold ImplementationParametersWellFormed maximumNonStreamingVectorLength
    rw [hSveLen, hSmeLen, hfeat4 .FEAT_SME_FA64, hfeat4 .FEAT_SME]
    exact hU4.implementationParameters
  have hSyncX : CycleSynchronousEntryConfig sX.regs := by
    have hl := H.syncCfg.1
    exact ⟨⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
      ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1, by rw [hfeat]; exact hl.2.2.1.2.2⟩,
      by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
      hImplX⟩,
      by rw [hfeat]; exact H.syncCfg.2.1,
      by rw [hfeat]; exact H.syncCfg.2.2⟩
  have hKmcF : KernelMaintainedCfg sF.regs := by
    rw [hRegsF]
    refine kmc_of_agree (r := s4.regs) (r' := fetchRegs s4 s4.regs._PC) ?_ hU4.cfg.software
    intro l hl
    simp only [kmcLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
    have hSpeF : (fetchRegs s4 s4.regs._PC).bank_Bool .SPESampleInFlight = s4.regs.bank_Bool .SPESampleInFlight := by
      simp [fetchRegs, RegMap.set_ne]
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp only [Loc.copy, hSpeF])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
    · exact copy_eq_self_of_eq (by simp [Loc.copy, fetchRegs, RegMap.set_ne])
  have hKmcX : KernelMaintainedCfg sX.regs := kmc_stable sF sX w hStepF hMid hKmcF
  exact ⟨execInv_start sX ⟨hStepX, hNonSecX⟩ ⟨hSyncX, hA64X⟩ hKmcX hITX, hStepX.user.aarch64, hFIX⟩

/-- **Gap 2 closure (`reachExecInv`)**: from `S3Hyp` and `ReachExec`, the decode-start state `sX`
satisfies `ExecInv sX sX`, `DataMemoryBacked sX`, and `sX.regs.PSTATE.nRW = 0#1`. -/
theorem reachExec_execInv {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3Hyp inv s c acc)
    {sF sX : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) :
    ExecInv sX sX ∧ DataMemoryBacked sX ∧ sX.regs.PSTATE.nRW = 0#1 ∧ sX.regs.FeatureImpl = s.regs.FeatureImpl := by
  obtain ⟨hExecX, ha64X, hFIX_base⟩ := reachExec_execInv_base H.toS3HypBase hReach
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hReach
  obtain ⟨hU4, _, hPC4, _, hFI4, hMem4, hCfg4, hFW4, hScopeT, hSCR4, hIT4⟩ :=
    s4_chain inv s c acc H.toS3HypBase H.hnoReset s4 drawn hRF
  obtain ⟨w', hEqW, hRegsF, hStepF, alt, haltMem, pa, a, g, p, haltOk, _⟩ :=
    fetchInstr_ok_facts inv s c acc H.toS3HypBase H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure
      s4 drawn hRF (.__A64, w) sF hFetch
  have hwEq : w = w' := (Prod.mk.inj hEqW).2
  subst hwEq
  have hMemX_F : sX.mem = sF.mem := userMid_mem_eq sF .__A64 w hStepF hMid
  have hCfgX : ∀ va, Translate.cfgAt sX va = Translate.cfgAt s va := by
    intro va
    have h1 : Translate.cfgAt sX va = Translate.cfgAt sF va :=
      ArchFacts.cfgAtControlLocal sF sX va (agree_transCtl_userMid sF sX w hStepF hMid)
    have h2 : Translate.cfgAt sF va = Translate.cfgAt s4 va :=
      ArchFacts.cfgAtControlLocal s4 sF va (by rw [hRegsF]; exact agree_transCtl_fetchRegs s4)
    exact h1.trans (h2.trans (hCfg4 va))
  have hIn : Translate.InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  have hMemF_upd : ∃ uo : Option Translate.LeafUpdate,
      sF.mem = Translate.applyUpdate c.ee s.mem uo ∧
      (∀ u, uo = some u → ∃ alt' ∈ (Translate.translate c (Translate.memOf s)
        (Translate.accessOf acc true) s.regs._PC).alts, alt'.update = some u) := by
    by_cases hal : s.regs._PC.toNat % 4 = 0
    · have scope0 : FetchScope s :=
        ⟨⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.noStep⟩, H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
      have scope4 := hScopeT scope0
      obtain ⟨a', _, _, ha', _, hfa, _, _⟩ := ifetchAcc_run H.hacc
      subst ha'
      have hlen := Translate.singleAlt c (Translate.memOf s) (Translate.accessOf a' true) s.regs._PC H.noResidual
      have haltEq : (Translate.translate c (Translate.memOf s) (Translate.accessOf a' true) s.regs._PC).alts = [alt] := by
        cases hx : (Translate.translate c (Translate.memOf s) (Translate.accessOf a' true) s.regs._PC).alts with
        | nil => rw [hx] at haltMem; cases haltMem
        | cons x l =>
          cases l with
          | nil =>
            rw [hx] at haltMem
            simp only [List.mem_singleton] at haltMem
            subst haltMem; rfl
          | cons y l => rw [hx] at hlen; simp at hlen
      have hokRes : Translate.okResult (Translate.translate c (Translate.memOf s) fetchAccess s.regs._PC) =
          some (pa, alt.update) := by
        rw [← hfa]; unfold Translate.okResult; rw [haltEq]
        rcases alt with ⟨o, u⟩
        simp only at haltOk
        subst haltOk; rfl
      cases H.tr with
      | mapped _ _ allOk =>
        obtain ⟨pa2, a2, g2, p2, hok2, hmmio, _, hbacked⟩ := allOk alt haltMem
        rw [haltOk] at hok2
        injection hok2 with hpa _ _ _
        subst hpa
        have hw : fetchWord? s s.regs._PC = some (altWord s c alt pa) :=
          fetchWord_readWordLE s _ c pa alt.update hIn.cfg hal hokRes hmmio hbacked
        have hw4 : fetchWord? s4 s4.regs._PC = some (altWord s c alt pa) := by rw [hFW4, hPC4]; exact hw
        obtain ⟨tF, c4, pa4, u4, hrun4, hcfg4', hok4', _, hmem4', _⟩ := s4_fetchInstr_mapped s4 scope4 _ hw4
        rw [hPC4] at hrun4
        have hEqF : tF = sF := (EStateM.Result.ok.inj (hrun4.symm.trans hFetch)).2
        subst hEqF
        have hc4 : c4 = c := by
          have h1 : Translate.cfgAt s4 s4.regs._PC = some c := by rw [hCfg4, hPC4]; exact hIn.cfg
          rw [h1] at hcfg4'; exact Option.some.inj hcfg4'.symm
        subst c4
        have hokEq : Translate.okResult (Translate.translate c (Translate.memOf s4) fetchAccess s4.regs._PC) =
            some (pa, alt.update) := by
          have hm4 : Translate.memOf s4 = Translate.memOf s := by unfold Translate.memOf; rw [hMem4]
          rw [hm4, hPC4]; exact hokRes
        rw [hokEq] at hok4'
        have huEq : u4 = alt.update := (Prod.mk.inj (Option.some.inj hok4')).2.symm
        subst huEq
        rw [hMem4] at hmem4'
        exact ⟨alt.update, hmem4', fun u hu => ⟨alt, haltMem, hu⟩⟩
      | fault _ _ _ _ allFault =>
        have hf := allFault alt haltMem
        rw [haltOk] at hf; cases hf
    · have hsec4 : UserView.NonSecureCycle s4.regs := by
        have hfeat : ∀ f, featureAt s4.regs f = featureAt s.regs f := fun f => by simp [featureAt, hFI4]
        unfold UserView.NonSecureCycle
        exact ⟨by rw [hfeat]; exact H.nonSecure.1, by simpa only [Regime.haveEL, hfeat] using H.nonSecure.2.1,
          by rw [hSCR4]; exact H.nonSecure.2.2⟩
      have hsync4 : CycleSynchronousEntryConfig s4.regs := by
        have hfeat : ∀ f, featureAt s4.regs f = featureAt s.regs f := fun f => by simp [featureAt, hFI4]
        have hl := H.syncCfg.1
        exact ⟨⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
          ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1, by rw [hfeat]; exact hl.2.2.1.2.2⟩,
          by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
          by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
          by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
          hU4.implementationParameters⟩,
          by rw [hfeat]; exact H.syncCfg.2.1, by rw [hfeat]; exact H.syncCfg.2.2⟩
      obtain ⟨_, hErr, _⟩ := fetchAlign_entry s4 hU4 (by rw [hPC4]; exact hal) hsync4 hsec4 hIT4
      rw [hPC4, hFetch] at hErr; cases hErr
  obtain ⟨uo, hMemF_eq, hUo⟩ := hMemF_upd
  have hMemX_eq : sX.mem = Translate.applyUpdate c.ee s.mem uo := hMemX_F.trans hMemF_eq
  let sM : IsaWitness.Std.State := { s with mem := sX.mem }
  have hTI : TakenInv s sM := by
    cases uo with
    | none =>
      have hm : sM.mem = s.mem := hMemX_eq
      exact takenInv_congr hm rfl (takenInv_refl s)
    | some u =>
      obtain ⟨alt', halt', hu'⟩ := hUo u rfl
      exact takenInv_update (takenInv_refl s) hIn.cfg rfl halt' hu' rfl hMemX_eq
  have hMemOfEq : Translate.memOf sX = Translate.memOf sM := rfl
  have hBackedRam : ∀ a, BackedRam s a → BackedRam sX a := fun a ha =>
    ⟨by rw [hMemX_eq]; exact Mem.Store.applyUpdate_isSome c.ee s.mem uo a ha.1, ha.2⟩
  have hLittleX : ∀ k : AccessType, Translate.runVal (BigEndian k) sX = some false := by
    intro k
    have hStepX := (execW_iff.1 (execInv_iff.1 hExecX).1).1.1
    have hSyncX := (execW_iff.1 (execInv_iff.1 hExecX).1).2.1.1
    have hRunS := bigEndian_run_noNV2 k s H.ready.el0 H.ready.aarch64 H.ready.aa64el0 H.ready.noAArch32Above H.syncCfg.2.2
    have hRunX := bigEndian_run_noNV2 k sX hStepX.user.el0 hStepX.user.aarch64 hStepX.user.aa64el0 hStepX.user.noAArch32Above hSyncX.2.2
    have hValS : Translate.runVal (BigEndian k) s = some (LdstKit.BigEnd.bigEnd0 s.regs) := by
      unfold Translate.runVal; rw [hRunS]
    have hValX : Translate.runVal (BigEndian k) sX = some (LdstKit.BigEnd.bigEnd0 sX.regs) := by
      unfold Translate.runVal; rw [hRunX]
    have hEndS : LdstKit.BigEnd.bigEnd0 s.regs = false :=
      Option.some.inj (hValS.symm.trans (H.hdataBacked.littleEndian k))
    have hB64X : ∀ bk : Bank_BitVec_64,
        bk ∈ ([.HCR_EL2, .SCR_EL3, .SCTLR_EL1, .SCTLR_EL2] : List Bank_BitVec_64) →
        sX.regs.bank_BitVec_64 bk = s.regs.bank_BitVec_64 bk := by
      intro bk hbk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbk
      have hMidEq : sX.regs.bank_BitVec_64 bk = sF.regs.bank_BitVec_64 bk := by
        rcases hbk with rfl | rfl | rfl | rfl <;>
          exact userMid_stable (setupStable_b64 _ (by decide) (by decide) (by decide) (by decide) (by decide)) sF .__A64 w hStepF hMid
      have hFetchEq : sF.regs.bank_BitVec_64 bk = s4.regs.bank_BitVec_64 bk := by
        rw [hRegsF]; rfl
      exact hMidEq.trans (hFetchEq.trans (s4_b64_eq H.toS3HypBase hRF bk))
    have hFIX : sX.regs.FeatureImpl = s.regs.FeatureImpl := by
      have h1 := userMid_stable setupStable_featureImpl sF .__A64 w hStepF hMid
      rw [hRegsF] at h1
      exact h1.trans hFI4
    have hEndEq : LdstKit.BigEnd.bigEnd0 sX.regs = LdstKit.BigEnd.bigEnd0 s.regs := by
      unfold LdstKit.BigEnd.bigEnd0 LdstKit.sctlr0 SimdAccess.hostAt SimdAccess.el2At SimdAccess.hostBits SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure SimdAccess.secureEL2 SimdAccess.secureEL2Allowed
      have h1 := hB64X .HCR_EL2 (by simp)
      have h2 := hB64X .SCR_EL3 (by simp)
      have h3 := hB64X .SCTLR_EL1 (by simp)
      have h4 := hB64X .SCTLR_EL2 (by simp)
      simp only [Register.HCR_EL2, Register.SCR_EL3, Register.SCTLR_EL1, Register.SCTLR_EL2,
        Regs.ref_BitVec_64, featureAt, hFIX, h1, h2, h3, h4]; rfl
    rw [hValX, hEndEq, hEndS]
  refine ⟨hExecX, ?_, ha64X, hFIX_base⟩
  exact
    { cfg := fun va => by rw [hCfgX]; exact H.hdataBacked.cfg va
      walkBacked := fun va c' hc' a' ha' d hd i hi => by
        rw [hCfgX] at hc'
        rw [hMemOfEq] at hd
        have ⟨hReads, _⟩ := takenInv_translate hTI hc' a'
        rw [hReads] at hd
        exact hBackedRam _ (H.hdataBacked.walkBacked va c' hc' a' ha' d hd i hi)
      pageBacked := fun va c' hc' a' ha' alt' halt' pa' attrs' nG' gp' hok' => by
        rw [hCfgX] at hc'
        rw [hMemOfEq] at halt'
        have ⟨_, hAlts⟩ := takenInv_translate hTI hc' a'
        obtain ⟨alt0, halt0, hok0⟩ := hAlts alt' halt' pa' attrs' nG' gp' hok'
        obtain ⟨hBound, hPage⟩ := H.hdataBacked.pageBacked va c' hc' a' ha' alt0 halt0 pa' attrs' nG' gp' hok0
        exact ⟨hBound, fun i hi => hBackedRam _ (hPage i hi)⟩
      tablesProtected := fun va c' hc' a' ha' hw' alt' halt' pa' attrs' nG' gp' hok' va2 c2 hc2 a2 d hd => by
        rw [hCfgX] at hc' hc2
        rw [hMemOfEq] at halt' hd
        have ⟨_, hAlts⟩ := takenInv_translate hTI hc' a'
        obtain ⟨alt0, halt0, hok0⟩ := hAlts alt' halt' pa' attrs' nG' gp' hok'
        have ⟨hReads2, _⟩ := takenInv_translate hTI hc2 a2
        rw [hReads2] at hd
        exact H.hdataBacked.tablesProtected va c' hc' a' ha' hw' alt0 halt0 pa' attrs' nG' gp' hok0 va2 c2 hc2 a2 d hd
      littleEndian := hLittleX }

/-- Non-vacuous witness exercising `reachExec_execInv_base` on `S3PartsSat.s3_reachExec_sat`. -/
theorem s3_reachExecInv_sat :
    ∃ inv s c acc sF sX drawn w,
      S3HypBase inv s c acc ∧ ReachExec s sF sX drawn w ∧
      ExecInv sX sX ∧ sX.regs.PSTATE.nRW = 0#1 := by
  obtain ⟨inv, s, c, acc, sF, sX, drawn, w, _, hHyp, hReach, _⟩ := s3_reachExec_sat
  obtain ⟨hExec, ha64, _⟩ := reachExec_execInv_base hHyp hReach
  exact ⟨inv, s, c, acc, sF, sX, drawn, w, hHyp, hReach, hExec, ha64⟩


end

end IsaWitness.Std.Cycle.Proof
