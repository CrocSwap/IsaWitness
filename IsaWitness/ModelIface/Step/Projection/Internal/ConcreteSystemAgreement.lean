/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemGprAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteMemoryCallReceipt
public import IsaWitness.ModelIface.Step.Projection.Internal.ScopedSystemTables
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionAdapterAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemAgreement
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.RegisterAgreement
    IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
@[expose] public section

def reads (direct : List Loc) : List Loc :=
  ConcreteMemoryDataScope.reads ++ ExceptionAdapterAgreement.enableReads ++ regimeReads ++ direct

def Agreement (direct : List Loc) {α : Type} (p : SailM α) := ActionRequires (reads direct) p

theorem fromRequires {direct : List Loc} {α : Type} {p : SailM α}
    (h : ActionRequires (reads direct) p) : Agreement direct p := h

theorem toRequires {direct : List Loc} {α : Type} {p : SailM α}
    (h : Agreement direct p) : ActionRequires (reads direct) p := h

theorem closed (direct : List Loc) : ClosedRL (Agree (reads direct)) (@Agreement direct) :=
  actionRequires_closed (reads direct)

theorem dataIn {direct : List Loc} (l : Loc)
    (h : l ∈ ConcreteMemoryDataScope.reads) : l ∈ reads direct :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem trapIn {direct : List Loc} (l : Loc) (h : l ∈ ExceptionAdapterAgreement.enableReads) :
    l ∈ reads direct :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem currentCondIn {direct : List Loc} : Loc.bBitVec_4 .__currentCond ∈ reads direct :=
  trapIn _ (List.mem_append_left _ (List.mem_append_right _ (by decide)))

theorem shareabilityIn {direct : List Loc} : Loc.bBool .__apply_effective_shareability ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem regimeIn {direct : List Loc} (l : Loc) (h : l ∈ regimeReads) : l ∈ reads direct :=
  List.mem_append_left _ (List.mem_append_right _ h)

theorem directIn {direct : List Loc} {l : Loc} (h : l ∈ direct) : l ∈ reads direct :=
  List.mem_append_right _ h

theorem pstateIn {direct : List Loc} (l : Loc) (h : l ∈ Mem.CallFootprintCore.allPStateLocs) :
    l ∈ reads direct := dataIn l (ConcreteMemoryCallGlue.pstateIn l h)

theorem gprIn {direct : List Loc} (i : Fin 31) : Loc.gpr i ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.gprIn i)

theorem promoteMemory {direct : List Loc} {α : Type} {p : SailM α}
    (h : ConcreteMemoryCallGlue.Agreement p) : Agreement direct p := by
  apply fromRequires
  unfold ActionRequires
  intro V mem
  exact actionRequires_run (ConcreteMemoryCallGlue.toRequires h) (fun l hl => mem l (dataIn l hl))

theorem promoteTranslation {direct : List Loc} {α : Type} {p : SailM α}
    (h : ConcreteTranslationAgreement.Agreement p) : Agreement direct p :=
  promoteMemory (ConcreteMemoryCallGlue.useTranslation h)

theorem Leaf.ArmFull.Functions.read_gpr {direct : List Loc} (n : Nat) :
    Agreement direct (read_gpr n) := ConcreteSystemGprAgreement.gprRead gprIn n

theorem Leaf.ArmFull.Functions.write_gpr {direct : List Loc} (n : Nat) (v : BitVec 64) :
    Agreement direct (_root_.ArmFull.Functions.write_gpr n v) := by
  apply fromRequires
  unfold ActionRequires
  intro V _
  exact ExceptionVectorAgreement.gprWrite (V := V) n v

theorem Leaf.ArmFull.Functions.write_gpr_bits {direct : List Loc} (n hi lo : Nat)
    (v : BitVec (hi - lo + 1)) :
    Agreement direct (_root_.ArmFull.Functions.write_gpr_bits n hi lo v) := by
  apply fromRequires
  unfold ActionRequires
  intro V mem
  exact ExceptionVectorAgreement.gprWriteBits (V := V) (fun i => mem _ (gprIn i)) n hi lo v

theorem Leaf.ArmFull.Functions.X_read {direct : List Loc} (n : Int) (w : Nat) : Agreement direct
    (X_read n w) :=
  ConcreteSystemGprAgreement.xRead gprIn n w

theorem Leaf.ArmFull.Functions.X_set {direct : List Loc} (n : Int) (w : Nat) (v : BitVec w) :
    Agreement direct (X_set n w v) := ConcreteSystemGprAgreement.xWrite n w v

theorem Leaf.ArmFull.Functions.EL2Enabled {direct : List Loc} (u : Unit) : Agreement direct
    (EL2Enabled u) := by
  cases u
  apply fromRequires
  unfold ActionRequires
  intro V mem
  exact el2Enabled_agreement (fun l h => mem l (regimeIn l h))

theorem Leaf.ArmFull.Functions.IsFeatureImplemented {direct : List Loc} (f : Feature) :
    Agreement direct (IsFeatureImplemented f) := by
  apply fromRequires
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (regimeIn _ (by decide))) f

theorem Leaf.ArmFull.Functions.AArch64_SystemAccessTrap {direct : List Loc} (el : BitVec 2)
    (ec : Int) :
    Agreement direct (AArch64_SystemAccessTrap el ec) := by
  apply fromRequires
  unfold ActionRequires
  intro V mem
  exact ExceptionAdapterAgreement.systemTrap (fun l h => mem l (trapIn l h)) el ec

theorem Leaf.ArmFull.Functions.AArch64_TranslateAddress {direct : List Loc}
    (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int) :
    Agreement direct (AArch64_TranslateAddress va acc aligned size) :=
  promoteTranslation
      (ConcreteTranslationAgreement.Leaf.ArmFull.Functions.AArch64_TranslateAddress va acc aligned
       size)

private theorem vectorIn {direct : List Loc} (l : Loc)
    (h : l ∈ ExceptionVectorAgreement.vectorReads) : l ∈ reads direct :=
  trapIn l (List.mem_append_right _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ h))))

private theorem zIn {direct : List Loc} (i : Fin 32) : Loc.z i ∈ reads direct :=
  vectorIn _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))

private theorem pIn {direct : List Loc} (i : Fin 16) : Loc.p i ∈ reads direct :=
  vectorIn _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))

theorem readZ {direct : List Loc} : Agreement direct
    (readReg Register._Z : SailM (Vector (BitVec 2048) 32)) := by
  refine (closed direct).readReg _ (fun a b h => ?_)
  apply Vector.ext
  intro n hn
  exact SimdReg.agree_Z h ⟨n, hn⟩ (zIn ⟨n, hn⟩)

theorem readP {direct : List Loc} : Agreement direct
    (readReg Register._P : SailM (Vector (BitVec 256) 16)) := by
  refine (closed direct).readReg _ (fun a b h => ?_)
  apply Vector.ext
  intro n hn
  have he := congrArg (fun (r : Regs) => r._P[n]) (h _ (pIn ⟨n, hn⟩))
  simpa [Loc.copy] using he

theorem writeZ {direct : List Loc} (z : Vector (BitVec 2048) 32) : Agreement direct
    (writeReg Register._Z z : SailM PUnit) := by
  apply fromRequires
  unfold ActionRequires
  intro V _ s t agree hm
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  intro l hl
  have he := congrArg (fun r : Regs => {r with _Z := z}) (agree l hl)
  cases l <;> try (first | exact he | rfl)
  case z i => exact copy_self (.z i) {t.regs with _Z := z}
  case vlow i => exact copy_self (.vlow i) {t.regs with _Z := z}
  case field f => cases f <;> exact he

theorem writeP {direct : List Loc} (p : Vector (BitVec 256) 16) : Agreement direct
    (writeReg Register._P p : SailM PUnit) := by
  apply fromRequires
  unfold ActionRequires
  intro V _ s t agree hm
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  intro l hl
  have he := congrArg (fun r : Regs => {r with _P := p}) (agree l hl)
  cases l <;> try (first | exact he | rfl)
  case p i => exact copy_self (.p i) {t.regs with _P := p}
  case field f => cases f <;> exact he

theorem readFFR {direct : List Loc} : Agreement direct
    (ArmFull.readReg Register._FFR : SailM (BitVec 256)) :=
  fromRequires (RegisterAgreement.wholeRead (.field .«_FFR») Register._FFR
    (vectorIn _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (by decide)))))) (fun _ _ => rfl))

open Lean Elab Tactic Meta in
elab "reset_vector_reg" : tactic => withMainContext do
  let target ← instantiateMVars (← (← getMainGoal).getType)
  let (_, action, isRun) ← goalProgram target
  if isRun then throwError "lifted raw vector action"
  let head := action.getAppFn
  let args := action.getAppArgs
  if head.isConstOf ``ArmFull.readReg || head.isConstOf ``PreSail.readReg then
    let reg := args.back!.getAppFn
    if reg.isConstOf ``Register._Z then evalTactic (← `(tactic| exact readZ))
    else if reg.isConstOf ``Register._P then evalTactic (← `(tactic| exact readP))
    else if reg.isConstOf ``Register._FFR then evalTactic (← `(tactic| exact readFFR))
    else throwError "not a raw vector read"
  else if head.isConstOf ``ArmFull.writeReg || head.isConstOf ``PreSail.writeReg then
    let reg := args[args.size-2]!.getAppFn
    if reg.isConstOf ``Register._Z then evalTactic (← `(tactic| exact writeZ _))
    else if reg.isConstOf ``Register._P then evalTactic (← `(tactic| exact writeP _))
    else throwError "not a raw vector write"
  else
    throwError "not a raw register action"

open Lean Elab Tactic Meta in
elab "use_system_callee" : tactic => withMainContext do
  let target ← instantiateMVars (← (← getMainGoal).getType)
  let (_, action, _) ← goalProgram target
  let some head := action.getAppFn.constName? | throwError "no model head"
  if (← getEnv).contains (`IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf ++ head) then
    evalTactic
        (← `(tactic|
          apply promoteMemory;
          ev_known_i IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf))
  else if (← getEnv).contains (`IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf ++ head)
      then
    evalTactic
        (← `(tactic|
          apply promoteTranslation;
          ev_known_i IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf))
  else
    throwError "no checked system callee for {head}"

theorem TranslationRead.TTBR1_EL2 {direct : List Loc} : Loc.bBitVec_128 .TTBR1_EL2 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead._TTBR0_EL1 {direct : List Loc} : Loc.bBitVec_128 ._TTBR0_EL1 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead._TTBR0_EL2 {direct : List Loc} : Loc.bBitVec_128 ._TTBR0_EL2 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead._TTBR1_EL1 {direct : List Loc} : Loc.bBitVec_128 ._TTBR1_EL1 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead._VTTBR_EL2 {direct : List Loc} : Loc.bBitVec_128 ._VTTBR_EL2 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.__impdef_TG0 {direct : List Loc} : Loc.bBitVec_2 .__impdef_TG0 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.__impdef_TG1 {direct : List Loc} : Loc.bBitVec_2 .__impdef_TG1 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead._DBGOSDLR {direct : List Loc} : Loc.bBitVec_32 ._DBGOSDLR ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead._DBGPRCR {direct : List Loc} : Loc.bBitVec_32 ._DBGPRCR ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead._EDSCR {direct : List Loc} : Loc.bBitVec_32 ._EDSCR ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead._EDSCR2 {direct : List Loc} : Loc.bBitVec_32 ._EDSCR2 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.CONTEXTIDR_EL1 {direct : List Loc} : Loc.bBitVec_64 .CONTEXTIDR_EL1 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.CONTEXTIDR_EL2 {direct : List Loc} : Loc.bBitVec_64 .CONTEXTIDR_EL2 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.DBGPRCR_EL1 {direct : List Loc} : Loc.bBitVec_64 .DBGPRCR_EL1 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.GPCCR_EL3 {direct : List Loc} : Loc.bBitVec_64 .GPCCR_EL3 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.GPTBR_EL3 {direct : List Loc} : Loc.bBitVec_64 .GPTBR_EL3 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.HCRX_EL2 {direct : List Loc} : Loc.bBitVec_64 .HCRX_EL2 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.HTTBR {direct : List Loc} : Loc.bBitVec_64 .HTTBR ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.MAIR2_EL1 {direct : List Loc} : Loc.bBitVec_64 .MAIR2_EL1 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.MAIR2_EL2 {direct : List Loc} : Loc.bBitVec_64 .MAIR2_EL2 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.MAIR2_EL3 {direct : List Loc} : Loc.bBitVec_64 .MAIR2_EL3 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.MAIR_EL1 {direct : List Loc} : Loc.bBitVec_64 .MAIR_EL1 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.MAIR_EL2 {direct : List Loc} : Loc.bBitVec_64 .MAIR_EL2 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.MAIR_EL3 {direct : List Loc} : Loc.bBitVec_64 .MAIR_EL3 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.MDCCSR_EL0 {direct : List Loc} : Loc.bBitVec_64 .MDCCSR_EL0 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.MDCR_EL2 {direct : List Loc} : Loc.bBitVec_64 .MDCR_EL2 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.MDCR_EL3 {direct : List Loc} : Loc.bBitVec_64 .MDCR_EL3 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.MDSCR_EL1 {direct : List Loc} : Loc.bBitVec_64 .MDSCR_EL1 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.MECID_A0_EL2 {direct : List Loc} : Loc.bBitVec_64 .MECID_A0_EL2 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.MECID_A1_EL2 {direct : List Loc} : Loc.bBitVec_64 .MECID_A1_EL2 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.MECID_P0_EL2 {direct : List Loc} : Loc.bBitVec_64 .MECID_P0_EL2 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.MECID_P1_EL2 {direct : List Loc} : Loc.bBitVec_64 .MECID_P1_EL2 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.MECID_RL_A_EL3 {direct : List Loc} : Loc.bBitVec_64 .MECID_RL_A_EL3 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.OSDLR_EL1 {direct : List Loc} : Loc.bBitVec_64 .OSDLR_EL1 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.OSLSR_EL1 {direct : List Loc} : Loc.bBitVec_64 .OSLSR_EL1 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.PIRE0_EL1 {direct : List Loc} : Loc.bBitVec_64 .PIRE0_EL1 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.PIRE0_EL2 {direct : List Loc} : Loc.bBitVec_64 .PIRE0_EL2 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.PIR_EL1 {direct : List Loc} : Loc.bBitVec_64 .PIR_EL1 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.PIR_EL2 {direct : List Loc} : Loc.bBitVec_64 .PIR_EL2 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.PIR_EL3 {direct : List Loc} : Loc.bBitVec_64 .PIR_EL3 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.POR_EL0 {direct : List Loc} : Loc.bBitVec_64 .POR_EL0 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.POR_EL1 {direct : List Loc} : Loc.bBitVec_64 .POR_EL1 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.POR_EL2 {direct : List Loc} : Loc.bBitVec_64 .POR_EL2 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.POR_EL3 {direct : List Loc} : Loc.bBitVec_64 .POR_EL3 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.S2PIR_EL2 {direct : List Loc} : Loc.bBitVec_64 .S2PIR_EL2 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.S2POR_EL1 {direct : List Loc} : Loc.bBitVec_64 .S2POR_EL1 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.SCTLR2_EL2 {direct : List Loc} : Loc.bBitVec_64 .SCTLR2_EL2 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.SCTLR2_EL3 {direct : List Loc} : Loc.bBitVec_64 .SCTLR2_EL3 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.SCTLR_EL1 {direct : List Loc} : Loc.bBitVec_64 .SCTLR_EL1 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.SCTLR_EL2 {direct : List Loc} : Loc.bBitVec_64 .SCTLR_EL2 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.SCTLR_EL3 {direct : List Loc} : Loc.bBitVec_64 .SCTLR_EL3 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.SDER32_EL2 {direct : List Loc} : Loc.bBitVec_64 .SDER32_EL2 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.TCR2_EL1 {direct : List Loc} : Loc.bBitVec_64 .TCR2_EL1 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.TCR2_EL2 {direct : List Loc} : Loc.bBitVec_64 .TCR2_EL2 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.TCR_EL1 {direct : List Loc} : Loc.bBitVec_64 .TCR_EL1 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.TCR_EL2 {direct : List Loc} : Loc.bBitVec_64 .TCR_EL2 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.TCR_EL3 {direct : List Loc} : Loc.bBitVec_64 .TCR_EL3 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.TTBR0_EL3 {direct : List Loc} : Loc.bBitVec_64 .TTBR0_EL3 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.TTBR0_NS {direct : List Loc} : Loc.bBitVec_64 .TTBR0_NS ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.TTBR0_S {direct : List Loc} : Loc.bBitVec_64 .TTBR0_S ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.TTBR1_NS {direct : List Loc} : Loc.bBitVec_64 .TTBR1_NS ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.TTBR1_S {direct : List Loc} : Loc.bBitVec_64 .TTBR1_S ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.VMECID_A_EL2 {direct : List Loc} : Loc.bBitVec_64 .VMECID_A_EL2 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.VMECID_P_EL2 {direct : List Loc} : Loc.bBitVec_64 .VMECID_P_EL2 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.VSTCR_EL2 {direct : List Loc} : Loc.bBitVec_64 .VSTCR_EL2 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.VSTTBR_EL2 {direct : List Loc} : Loc.bBitVec_64 .VSTTBR_EL2 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.VTCR_EL2 {direct : List Loc} : Loc.bBitVec_64 .VTCR_EL2 ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.VTTBR {direct : List Loc} : Loc.bBitVec_64 .VTTBR ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead._SDER32_EL3 {direct : List Loc} : Loc.bBitVec_64 ._SDER32_EL3 ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.SPESampleInFlight {direct : List Loc} : Loc.bBool .SPESampleInFlight ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.__apply_effective_shareability {direct : List Loc} : Loc.bBool
    .__apply_effective_shareability ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.__tlb_enabled {direct : List Loc} : Loc.bBool .__tlb_enabled ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.NUM_BREAKPOINTS {direct : List Loc} : Loc.bInt .NUM_BREAKPOINTS ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.NUM_WATCHPOINTS {direct : List Loc} : Loc.bInt .NUM_WATCHPOINTS ∈ reads
    direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.__block_bbm_implemented {direct : List Loc} : Loc.bInt
    .__block_bbm_implemented ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.__num_ctx_breakpoints {direct : List Loc} : Loc.bInt .__num_ctx_breakpoints
    ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.__supported_pa_size {direct : List Loc} : Loc.bInt .__supported_pa_size ∈
    reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.DBGEN {direct : List Loc} : Loc.bSignal .DBGEN ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.RLPIDEN {direct : List Loc} : Loc.bSignal .RLPIDEN ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.RTPIDEN {direct : List Loc} : Loc.bSignal .RTPIDEN ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.SPIDEN {direct : List Loc} : Loc.bSignal .SPIDEN ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.DBGBCR_EL1 {direct : List Loc} : Loc.bVector_BitVec_64_64 .DBGBCR_EL1 ∈
    reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.DBGBVR_EL1 {direct : List Loc} : Loc.bVector_BitVec_64_64 .DBGBVR_EL1 ∈
    reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.DBGWCR_EL1 {direct : List Loc} : Loc.bVector_BitVec_64_64 .DBGWCR_EL1 ∈
    reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.DBGWVR_EL1 {direct : List Loc} : Loc.bVector_BitVec_64_64 .DBGWVR_EL1 ∈
    reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.SPESampleCounterPending {direct : List Loc} : Loc.bVector_Bool_32
    .SPESampleCounterPending ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead.SPESampleCounterValid {direct : List Loc} : Loc.bVector_Bool_32
    .SPESampleCounterValid ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

theorem TranslationRead._PC {direct : List Loc} : Loc.field ._PC ∈ reads direct :=
  dataIn _ (ConcreteMemoryCallGlue.translationIn _ (List.mem_append_right _ (by decide)))

open Lean Elab Tactic Meta in
elab "system_translation_member" : tactic => withMainContext do
  let goal ← getMainGoal
  let expr ← instantiateMVars (← goal.getType)
  let some loc := expr.getAppArgs.find? (fun a =>
    a.getAppNumArgs == 1 && a.getAppFn.constName?.any (fun n => (`IsaWitness.Std.Loc).isPrefixOf
                                                       n)) |
    throwError "no literal typed translation location"
  let some key := loc.getAppArgs.back?.bind Expr.constName? | throwError "no register key"
  let lemma := Name.str `IsaWitness.Std.UserView.ConcreteSystemAgreement.TranslationRead
      key.getString!
  unless (← getEnv).contains lemma do throwError "register has no direct translation read: {key}"
  evalTactic (← `(tactic| exact $(mkIdent lemma)))

open Lean Elab Tactic Meta in
/-- Supply the explicit read scope to a checked callee before its model arguments. -/
elab "ev_system_known " ns:ident " using " direct:term:max : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let (_, action, _) ← goalProgram target
  let head := action.getAppFn
  let some name := head.constName? | throwError "missing model head"
  let lemma := ns.getId.eraseMacroScopes ++ name
  unless (← getEnv).contains lemma do throwError "no scoped callee for {name}"
  let scope ← Term.elabTerm direct (some (mkApp (mkConst ``List [.zero]) (mkConst ``Loc)))
  let proof ← mkAppOptM lemma (#[none, some scope] ++ action.getAppArgs.map some)
  unless ← isDefEq (← inferType proof) target do throwError "scoped callee type mismatch for {name}"
  goal.assign proof
  replaceMainGoal []

theorem impdefBool_el3_sdd :
    __IMPDEF_boolean "EL3 trap priority when SDD == '1'" = pure false := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]

theorem impdefBool_tdosa_el3 :
    __IMPDEF_boolean "Trapped by MDCR_EL3.TDOSA" = pure true := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]

theorem impdefBool_tdosa_el2 :
    __IMPDEF_boolean "Trapped by MDCR_EL2.TDOSA" = pure true := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]

theorem impdefBool_amevcntr1_el0 :
    __IMPDEF_boolean "AMEVCNTR1_EL0[m] is fixed" = pure false := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]

theorem impdefBool_amevcntr1 :
    __IMPDEF_boolean "AMEVCNTR1[m] is fixed" = pure false := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]

theorem impdefBool_gicd_ds0 :
    __IMPDEF_boolean "GICD_CTLR.DS==0, Secure access" = pure false := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]

theorem impdefBool_itd :
    __IMPDEF_boolean "IMPLEMENTED_ITD" = pure true := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]

theorem impdefBool_cp15ben :
    __IMPDEF_boolean "IMPLEMENTED_CP15BEN" = pure true := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]

theorem impdefBool_fp_io :
    __IMPDEF_boolean "IMPLEMENTED_trapping of Invalid Operation floating-point exceptions" =
      pure false := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]

theorem impdefBool_fp_dz :
    __IMPDEF_boolean "IMPLEMENTED_trapping of Divide by Zero floating-point exceptions" =
      pure false := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]

theorem impdefBool_fp_of :
    __IMPDEF_boolean "IMPLEMENTED_trapping of Overflow floating-point exceptions" =
      pure false := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]

theorem impdefBool_fp_uf :
    __IMPDEF_boolean "IMPLEMENTED_trapping of Underflow floating-point exceptions" =
      pure false := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]

theorem impdefBool_fp_ix :
    __IMPDEF_boolean "IMPLEMENTED_trapping of Inexact floating-point exceptions" =
      pure false := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]

theorem impdefBool_fp_id :
    __IMPDEF_boolean "IMPLEMENTED_trapping of Input Denormal floating-point exceptions" =
      pure false := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]

theorem impdefBool_fpscr_len :
    __IMPDEF_boolean "IMPLEMENTED_FPSCR.LEN,STRIDE as RAZ" = pure false := by
  unfold __IMPDEF_boolean ImpDefBool
  simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]

open Lean Meta Elab Tactic in
private meta def impdefBoolLemma? : String → Option Name
  | "EL3 trap priority when SDD == '1'" => some ``impdefBool_el3_sdd
  | "Trapped by MDCR_EL3.TDOSA" => some ``impdefBool_tdosa_el3
  | "Trapped by MDCR_EL2.TDOSA" => some ``impdefBool_tdosa_el2
  | "AMEVCNTR1_EL0[m] is fixed" => some ``impdefBool_amevcntr1_el0
  | "AMEVCNTR1[m] is fixed" => some ``impdefBool_amevcntr1
  | "GICD_CTLR.DS==0, Secure access" => some ``impdefBool_gicd_ds0
  | "IMPLEMENTED_ITD" => some ``impdefBool_itd
  | "IMPLEMENTED_CP15BEN" => some ``impdefBool_cp15ben
  | "IMPLEMENTED_trapping of Invalid Operation floating-point exceptions" => some ``impdefBool_fp_io
  | "IMPLEMENTED_trapping of Divide by Zero floating-point exceptions" => some ``impdefBool_fp_dz
  | "IMPLEMENTED_trapping of Overflow floating-point exceptions" => some ``impdefBool_fp_of
  | "IMPLEMENTED_trapping of Underflow floating-point exceptions" => some ``impdefBool_fp_uf
  | "IMPLEMENTED_trapping of Inexact floating-point exceptions" => some ``impdefBool_fp_ix
  | "IMPLEMENTED_trapping of Input Denormal floating-point exceptions" => some ``impdefBool_fp_id
  | "IMPLEMENTED_FPSCR.LEN,STRIDE as RAZ" => some ``impdefBool_fpscr_len
  | _ => none

open Lean Meta Elab Tactic in
elab "fast_impdef_bool" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p0, _) ← goalProgram t
  let p := p0.consumeMData
  unless p.getAppFn.constName? == some ``ArmFull.Functions.__IMPDEF_boolean do failure
  if let some (Expr.lit (Literal.strVal s)) := p.getAppArgs[0]? then
    if let some thm := impdefBoolLemma? s then
      let id := mkIdent thm
      evalTactic (← `(tactic| rw [$id:ident]))
      return
  evalTactic (← `(tactic| unfold __IMPDEF_boolean ImpDefBool;
    simp only [↓reduceIte, String.reduceBEq, Bool.false_eq_true]))

open Lean Meta Elab Tactic in
private meta def sysFastApply (rule : Expr) (g : MVarId) (goals : List (Nat × Nat)) :
    MetaM (Option (List MVarId)) :=
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let (xs, bis, concl) ← forallMetaTelescope (← inferType rule)
    unless ← isDefEq concl t do return none
    let goalIdx := goals.map (fun (i, _) => xs.size - 1 - i)
    for j in [0:xs.size] do
      if goalIdx.contains j then continue
      let m := xs[j]!.mvarId!
      if ← m.isAssigned then continue
      unless bis[j]! == .instImplicit do return none
      let some inst ← synthInstance? (← instantiateMVars (← m.getType)) | return none
      unless ← isDefEq xs[j]! inst do return none
    let mut out := []
    for (i, n) in goals do
      let x := xs[xs.size - 1 - i]!
      let ty ← instantiateMVars (← inferType x)
      let ty ← if n == 0 then pure ty else
        forallBoundedTelescope ty (some n) fun ys b => do mkForallFVars ys b.headBeta
      let gx ← mkFreshExprSyntheticOpaqueMVar ty
      x.mvarId!.assign gx
      let (_, g') ← gx.mvarId!.introN n
      out := out ++ [g']
    g.assign (← instantiateMVars (mkAppN rule xs))
    return some out

open Lean Meta Elab Tactic IsaWitness.Std.Kit.Closure.RL in
elab "system_fast_step " direct:term:max : tactic => withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let (_, p0, isRun) ← goalProgram target
  let p := p0.consumeMData
  let some h := p.getAppFn.constName? | failure
  let args := p.getAppArgs
  let scope ← Term.elabTerm direct (some (mkApp (mkConst ``List [.zero]) (mkConst ``Loc)))
  let cl ← mkAppM ``closed #[scope]
  let res : Option (List MVarId) ←
    if !isRun then
      if h == ``Bind.bind then
        sysFastApply (← mkAppM ``ClosedRL.bind #[cl]) g [(1, 0), (0, 1)]
      else if h == ``ite then
        if args.size >= 2 && !args[1]!.hasFVar then pure none
        else sysFastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.iteG #[cl]) g [(1, 0), (0, 0)]
      else if h == ``dite then
        sysFastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.diteG #[cl]) g [(1, 1), (0, 1)]
      else if h == ``Functor.map then
        sysFastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.mapG #[cl]) g [(0, 0)]
      else if h == ``Pure.pure then
        sysFastApply (← mkAppM ``ClosedRL.pure #[cl]) g []
      else if h == ``Sail.ConcurrencyInterfaceV1.PreSail.occLabel then
        sysFastApply (← mkAppM ``ClosedRL.occLabel #[cl]) g []
      else if h == ``Sail.ConcurrencyInterfaceV1.PreSail.choose then
        sysFastApply (← mkAppM ``ClosedRL.choose #[cl]) g []
      else if h == ``Sail.ConcurrencyInterfaceV1.PreSail.chooseAt then
        sysFastApply (← mkAppM ``ClosedRL.chooseAt #[cl]) g []
      else if h == ``Sail.ConcurrencyInterfaceV1.PreSail.logEvent then
        sysFastApply (← mkAppM ``ClosedRL.logEvent #[cl]) g []
      else if h == ``EStateM.throw then
        sysFastApply (← mkAppM ``ClosedRL.throw #[cl]) g []
      else if h == ``ArmFull.assert then
        sysFastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.assertG #[cl]) g []
      else if h == ``Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run then
        sysFastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.runME #[cl]) g [(0, 0)]
      else if h == ``ArmFull.SailME.run then
        sysFastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.runSME #[cl]) g [(0, 0)]
      else pure none
    else
      if h == ``Bind.bind then
        sysFastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.bindE #[cl]) g [(1, 0), (0, 1)]
      else if h == ``ite then
        if args.size >= 2 && !args[1]!.hasFVar then pure none
        else sysFastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.iteE #[cl]) g [(1, 0), (0, 0)]
      else if h == ``dite then
        sysFastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.diteE #[cl]) g [(1, 1), (0, 1)]
      else if h == ``Pure.pure then
        sysFastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.pureE #[cl]) g []
      else if h == ``MonadExcept.throw || h == ``MonadExceptOf.throw then
        sysFastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.throwE #[cl]) g []
      else if h == ``ExceptT.lift then
        sysFastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.liftE #[cl]) g [(0, 0)]
      else if h == ``MonadLiftT.monadLift || h == ``MonadLift.monadLift || h == ``liftM then
        sysFastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.monadLiftE #[cl]) g [(0, 0)]
      else if h == ``Functor.map then
        sysFastApply (← mkAppM ``IsaWitness.Std.Kit.Closure.RL.mapE #[cl]) g [(0, 0)]
      else pure none
  let some gs := res | failure
  replaceMainGoal gs

macro "scoped_system_step" direct:term:max " leaf " specific:ident " member " named:tacticSeq :
    tactic =>
  `(tactic| first
  | system_fast_step $direct
  | reset_vector_reg
  | fast_impdef_bool
  | (ev_head __IMPDEF_integer; unfold __IMPDEF_integer ImpDefInt;
      simp (config := {decide := true}) only [↓reduceIte])
  | (ev_head __IMPDEF_bits; unfold __IMPDEF_bits ImpDefBits;
      simp (config := {decide := true}) only [↓reduceIte])
  | ((first | ev_head ArmFull.readReg | ev_head ArmFull.writeReg
                  | ev_head PreSail.readReg | ev_head PreSail.writeReg);
      apply fromRequires;
      raw_register_with pstate_subset pstateIn resolving
        (first | $named
               | exact currentCondIn
               | system_translation_member
               | exact shareabilityIn
               | exact gprIn _
               | exact regimeIn _ (by decide)
               | exact dataIn _ (List.mem_append_right _ (by decide))
               | exact trapIn _ (List.mem_append_right _ (by decide))))
  | rl_heads (closed $direct) resolving (intro _ _ _; rfl)
  | ev_known_i $specific
  | ev_system_known IsaWitness.Std.UserView.ConcreteSystemAgreement.Leaf using $direct
  | use_system_callee
  | ev_unfold_head
  | rl_prims (closed $direct) resolving (intro _ _ _; rfl)
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

end
end IsaWitness.Std.UserView.ConcreteSystemAgreement
