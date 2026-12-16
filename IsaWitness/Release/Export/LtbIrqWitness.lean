/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.LtbWitnessStart
public import IsaWitness.ModelIface.Step.Export.C2
import IsaWitness.Release.Export.SveV1.Step
/-!
# [X] The lessThanBit entry state with an IRQ pending (`stP`) (lane W, export, part 1)

`stP`: surge's `LtbWitness.stC` with a physical GIC interrupt pending (`__GIC_Pending = some
CNTV`, the virtual timer's PPI). Every other register and the memory are `stC`'s. Since
`__GIC_Pending` is no translation-control location, `stP` has `stC`'s EL0 configuration at every
VA (`cfgAt_stP`), hence `stC`'s EL0 views. The card's entry facts at `stP` are `stC`'s,
re-decided on `stP.regs` where they read registers. `irqCycle`: from `stP` the Sail top-level cycle
takes the IRQ (`TGE = 1`, so the interrupt goes to EL2 and is not masked by `PSTATE.I` at EL0)
and lands at EL2 in the IRQ vector slot, with the saved user context `stC`'s user registers and
`stC`'s EL0 configuration and memory.
-/
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open IsaWitness.Release.L6.L3A IsaWitness.ModelIface.Arch.L3A.Chain
open IsaWitness.Release.Export.LtbWitness (stC)
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.LtbIrqWitness
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier

/-- The entry state with an IRQ pending: `stC` with `__GIC_Pending = some CNTV`. -/
noncomputable def stP : State :=
  { stC with regs := Register.__GIC_Pending.set (some .InterruptID_CNTV) stC.regs }

theorem mem_stP : stP.mem = stC.mem := by simp only [stP]
theorem memOf_stP : memOf stP = memOf stC := by unfold memOf; rw [mem_stP]

/-- `__GIC_Pending` is not a translation-control location: `stP` has `stC`'s EL0 configuration. -/
theorem cfgAt_stP (x : BitVec 64) : cfgAt stP x = cfgAt stC x := by
  refine IsaWitness.Export.C2.cfgAtControlLocal stC stP x ?_
  intro l hl
  have hall : IsaWitness.Std.ArchFacts.translationControlLocs.all
      (fun l => !(Loc.bOption_InterruptID .__GIC_Pending).overlaps l) = true := by
    decide +kernel
  have hno : (Loc.bOption_InterruptID .__GIC_Pending).overlaps l = false := by
    simpa using List.all_eq_true.1 hall l hl
  have h := Shim.IsaWitness.Std.Loc.copy_frame (.bOption_InterruptID .__GIC_Pending) l hno
    stP.regs stC.regs
  have e : (Loc.bOption_InterruptID .__GIC_Pending).copy stP.regs stC.regs = stP.regs := by
    simp [Loc.copy, stP, Register.__GIC_Pending]
  rw [e] at h
  exact h l (by simp)

theorem el0ReadByte_stP (x : BitVec 64) : el0ReadByte? stP x = el0ReadByte? stC x := by
  simp only [el0ReadByte?, cfgAt_stP, memOf_stP, mem_stP]
theorem el0FetchPA_stP (x : BitVec 64) : el0FetchPA? stP x = el0FetchPA? stC x := by
  simp only [el0FetchPA?, cfgAt_stP, memOf_stP]
theorem el0ReadPA_stP (x : BitVec 64) : el0ReadPA? stP x = el0ReadPA? stC x := by
  simp only [el0ReadPA?, cfgAt_stP, memOf_stP]
theorem el0Write_stP (x : BitVec 64) : el0Write? stP x = el0Write? stC x := by
  simp only [el0Write?, cfgAt_stP, memOf_stP]

theorem pending : Register.__GIC_Pending.get stP.regs = some .InterruptID_CNTV := by
  simp [stP, Register.__GIC_Pending]

/-! ## The card's entry facts at `stP` -/

section Regs
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped

theorem pc : stP.regs._PC = 0x80#64 := by decide +kernel
theorem el : stP.regs.PSTATE.EL = 0#2 := by decide +kernel
theorem nRW : stP.regs.PSTATE.nRW = 0#1 := by decide +kernel
theorem btype : stP.regs.PSTATE.BTYPE = 0#2 := by decide +kernel
theorem il : stP.regs.PSTATE.IL = 0#1 := by decide +kernel
theorem btypeNext : Register.BTypeNext.get stP.regs = 0#2 := by decide +kernel
theorem ssbs : stP.regs.PSTATE.SSBS = 1#1 := by decide +kernel
theorem dit : stP.regs.PSTATE.DIT = 0#1 := by decide +kernel

/-- `stP` is already a cycle start (`SEE = -1`). -/
theorem seeReset_stP : seeReset stP = stP := by
  have h : stP.regs.bank_Int .SEE = -1 := by decide +kernel
  have e : Register.SEE.set (-1) stP.regs = stP.regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, IsaWitness.Std.UserView.LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

private theorem bttB : (match stP.regs.Branchtypetaken with
    | .BranchType_RESET => false | _ => true) = true := by decide +kernel

theorem bttNotReset : IsaWitness.Std.UserView.BttNotReset stP.regs := by
  unfold IsaWitness.Std.UserView.BttNotReset
  have h := bttB
  intro e
  rw [e] at h
  cases h

theorem entryRun : IsaWitness.Release.Export.S3RebuildStart.EntryRun stP :=
  ⟨el, by decide +kernel, by decide +kernel, by decide +kernel, bttNotReset, il⟩

theorem userP : IsaWitness.Release.Export.CycleKeepsUserOk.userP stP := by
  unfold IsaWitness.Release.Export.CycleKeepsUserOk.userP; decide +kernel

theorem emu : ModelEmulatorOff stP := by unfold ModelEmulatorOff; decide +kernel

private theorem regimeB : (match runVal (TranslationRegime EL0) stP with
    | some .Regime_EL20 => true | _ => false) = true := by decide +kernel

theorem regime : runVal (TranslationRegime EL0) stP = some .Regime_EL20 := by
  have h := regimeB
  cases hr : runVal (TranslationRegime EL0) stP with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; cases r <;> first | rfl | cases h
theorem tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get stP.regs) = 1#1 := by decide +kernel
theorem irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get stP.regs) = 0#1 := by decide +kernel

theorem mair : MairEncodingsWellFormed stP.regs := by
  have h : ∀ i : Fin 8, MairByteOk stP.regs (IsaWitness.Std.mairByte (Register.MAIR_EL1.get
      stP.regs) i.val) ∧
      MairByteOk stP.regs (IsaWitness.Std.mairByte (Register.MAIR_EL2.get stP.regs) i.val) ∧
      MairByteOk stP.regs (IsaWitness.Std.mairByte (Register.MAIR_EL3.get stP.regs) i.val) := by
    unfold MairByteOk
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem census : CensusReady stP.regs := by
  have h : DebugResourcesWellFormed stP.regs ∧ PmuCountersWellFormed stP.regs ∧
      PAMaxWellFormed stP.regs ∧ ZeroBlockWellFormed stP.regs ∧ BrbeRecordsWellFormed stP.regs ∧
      RmeDependencies stP.regs ∧ Res0WalkWellFormed stP.regs ∧ GptConfigWellFormed stP.regs ∧
      RealmEL2 stP.regs := by
    unfold DebugResourcesWellFormed DebugCountOk ZeroBlockWellFormed BrbeRecordsWellFormed
      RmeDependencies Res0WalkWellFormed GptConfigWellFormed RealmEL2
    decide +kernel
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,mair,i,j⟩

theorem chip : ChipPremises stP := by
  have h : ImplementationParametersWellFormed stP.regs ∧ SecurityEncodingValid stP.regs ∧
    CycleInterruptEntryConfig stP.regs ∧ NonSecureCycle stP.regs ∧
    ( featureAt stP.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get stP.regs) = 0#1) ∧
    ( featureAt stP.regs .FEAT_LS64_V = true ∨ featureAt stP.regs .FEAT_LS64_ACCDATA = true →
    featureAt stP.regs .FEAT_LS64 = true) ∧
    ( featureAt stP.regs .FEAT_MTE_STORE_ONLY = false) ∧
    ( featureAt stP.regs .FEAT_MTE4 = true → featureAt stP.regs .FEAT_PAuth2 = true) ∧
    (
    (featureAt stP.regs .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get stP.regs) = 0#1) ∧
    (featureAt stP.regs .FEAT_S1PIE = false → featureAt stP.regs .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get stP.regs) = 0#1)) := by
    unfold CycleInterruptEntryConfig Exception.EntryLivenessConfig noAArch32Above
      ImplementationParametersWellFormed ValidImplementedVectorLength SecurityEncodingValid
      NonSecureCycle
    decide +kernel
  obtain ⟨imp, sec, interrupt, ns, g, l, m, p, tr⟩ := h
  exact ⟨interrupt.1.1, interrupt.1.2.2.1, imp, sec, census, interrupt, ns, g, l, m, p, tr⟩

theorem software : KernelMaintainedCfg stP.regs := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds stP.regs = true := by decide +kernel
  refine ⟨atoms, .inr ?_, mair, ?_⟩
  · decide +kernel
  · unfold EL0E0pd1 EL0E0pd1Of; decide +kernel

theorem user : Debug.UserCtx stP :=
  ⟨el, nRW, chip.noAArch32Above, chip.securityEncoding, chip.aa64el0, census.pmuCounters⟩

theorem off : Debug.Off stP := by
  haveI := SveV1.stepSupplier
  refine ⟨?_, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, ?_⟩,
    speOff_of_regs user chip.nonSecure software, rfl,
    brbeOff_of_regs user chip.nonSecure software⟩
  · decide +kernel
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDSCR.get t.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get t.regs) 29 2)) t = _
    rw [h.1]
    congr 1
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
    rw [h.1]
    congr 1
  · decide +kernel

theorem memOk : Mem.Store.MemPremises stP := ⟨rfl, rfl, rfl⟩

theorem cfgScope : CfgScope stP := by unfold CfgScope; decide +kernel

theorem dataBacked : DataMemoryBacked stP := by
  have h := IsaWitness.Release.Export.LtbWitness.dataBacked
  obtain ⟨c1, c2, c3, c4, c5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simpa only [cfgAt_stP, memOf_stP, BackedRam, mem_stP]

theorem maintained : OsMaintainedPremises stP := by
  refine ⟨software, off, ?_, ⟨?_, ?_⟩, ⟨chip.intCfg.1, chip.intCfg.2.2.1, ?_⟩,
    memOk, ?_, rfl, dataBacked⟩
  all_goals first | rfl | decide +kernel

end Regs


/-! ## The translation-side entry facts at `stP` (by `cfgAt_stP`, `memOf_stP`, `mem_stP`) -/

section T
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
open IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped

theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) : BackedRam stP x := by
  have hb := IsaWitness.Release.Export.LtbWitness.backed x h
  unfold BackedRam at hb ⊢
  rw [mem_stP]; exact hb

/-- Every walk read of every VA hits backed RAM (the table pages). -/
theorem readsBacked (va : BitVec 64) (c : Cfg) (hc : cfgAt stP va = some c) (acc : Access) :
    ∀ a ∈ (translate c (memOf stP) acc va).reads, ∀ i < 8,
      (stP.mem.get? (a + i)).isSome ∧ isMMIO (a + i) = false := by
  rw [cfgAt_stP] at hc
  rw [memOf_stP, mem_stP]
  exact IsaWitness.Release.Export.LtbWitness.readsBacked va c hc acc

/-- **D-READDESCDISJ at `stP`.** -/
theorem readDescDisjoint : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint stP := by
  intro x y c pa hc hp
  rw [cfgAt_stP] at hc
  rw [el0ReadPA_stP] at hp
  rw [memOf_stP]
  exact IsaWitness.Release.Export.LtbWitness.readDescDisjoint x y c pa hc hp

/-- **D-NORMALLEAF on the card range at `stP`.** -/
theorem normalLeaf (i : Nat) (hi : i < 0x180) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf stP (BitVec.ofNat 64 i) := by
  intro c hc
  rw [cfgAt_stP] at hc
  rw [memOf_stP]
  exact IsaWitness.Release.Export.LtbWitness.normalLeaf i hi c hc

theorem readByte (i : Nat) (hi : i < 0x180) :
    el0ReadByte? stP (BitVec.ofNat 64 i) =
      some (IsaWitness.Release.Export.LtbWitness.pageByte i) ∧
      (el0FetchPA? stP (BitVec.ofNat 64 i)).isSome := by
  rw [el0ReadByte_stP, el0FetchPA_stP]
  exact IsaWitness.Release.Export.LtbWitness.readByte i hi

private def goodAlt (alt : Translate.Alt) : Bool :=
  alt.update.isNone && match alt.outcome with
    | .ok pa _ _ _ => pa == 0x20080
    | _ => false

private def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false

private theorem eq_of_isSomeNS {o : Option SecurityState} (h : isSomeNS o = true) :
    o = some .SS_NonSecure := by
  rcases o with _ | ss
  · cases h
  · cases ss <;> first | rfl | cases h

private def isIFetch : AccessType → Bool
  | .AccessType_IFETCH => true
  | _ => false

private abbrev Conj (cc : Translate.Cfg) (aa : AccessDescriptor) : Prop :=
  ((translate cc IsaWitness.Release.Export.LtbWitness.byteC (accessOf aa true) 0x80#64).alts.all
      goodAlt = true) ∧
  ((translate cc IsaWitness.Release.Export.LtbWitness.byteC (accessOf aa true)
      0x80#64).residuals.isEmpty = true) ∧
  (isIFetch aa.acctype = true) ∧
  (runVal (AlignmentEnforced ()) stP = some false) ∧
  (runVal (AArch64_S1Enabled cc.regime aa.acctype) stP = some true) ∧
  (isSomeNS (some aa.ss) = true) ∧
  (isSomeNS (runVal (CurrentSecurityState ()) stP) = true) ∧
  (runVal (AArch64_GenerateDebugExceptions ()) stP = some true ∨ runVal
      (AArch64_GenerateDebugExceptions ()) stP = some false) ∧
  (runVal (HaltOnBreakpointOrWatchpoint ()) stP = some false) ∧
  (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get stP.regs) = 0#1) ∧
  (aa.el = EL0) ∧
  (aa.transactional = false ∧ aa.nonfault = false ∧ aa.firstfault = false ∧ aa.ls64 = false ∧
      aa.tagaccess = false ∧ aa.a32lsmd = false) ∧
  Register.SEE.get stP.regs < 0 ∧ featureAt stP.regs .FEAT_LS64 = false

private def check : Option Translate.Cfg → Option AccessDescriptor → Bool
  | some cc, some aa => decide (Conj cc aa)
  | _, _ => false

private theorem checked : check (cfgAt stP 0x80#64) (ifetchAcc stP) = true := by decide +kernel

private theorem fetchScope {c : Translate.Cfg} {acc : AccessDescriptor}
    (hc : cfgAt stP 0x80#64 = some c) (h : Conj c acc) :
    InScope stP 0x80#64 acc c := by
  obtain ⟨_, _, kind, _, onS1, ss, ns, gen, halt, mde, el, plain, _⟩ := h
  have secure : acc.ss = .SS_NonSecure := Option.some.inj (eq_of_isSomeNS ss)
  have hcC : cfgAt stC 0x80#64 = some c := by rw [← cfgAt_stP]; exact hc
  refine ⟨hc, el, secure, .inr (.inl ?_), plain, onS1, rfl, rfl, chip.aa64el0,
    chip.noAArch32Above, ?_, rfl, ⟨?_, halt⟩, ?_⟩
  · cases e : acc.acctype <;> rw [e] at kind <;> first | rfl | cases kind
  · rw [secure]; exact eq_of_isSomeNS ns
  · rcases gen with g | g
    · exact ⟨true, g, .inr mde⟩
    · exact ⟨false, g, .inr mde⟩
  · intro a ha i hi
    rw [memOf_stP] at ha
    obtain ⟨l, hl, _, bound, _⟩ :=
      chain_reads (IsaWitness.Release.Export.LtbWitness.layout _ c hcC) _ _ a ha
    unfold W11.tbM at bound
    obtain ⟨present, mmio⟩ := backed (a + i) (by omega)
    simpa only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

/-- The entry's fetch configuration at `stP`: in scope at the PC, output size below 56 bits. -/
theorem cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc stP = some acc ∧
    Translate.InScope stP stP.regs._PC acc c ∧ c.oaBits < 56 := by
  have h := checked
  cases hc : cfgAt stP 0x80#64 <;> rw [hc] at h
  · cases h
  rename_i c
  cases ha : ifetchAcc stP <;> rw [ha] at h
  · cases h
  rename_i acc
  have facts : Conj c acc := of_decide_eq_true h
  have h0 : IsaWitness.Release.Export.LtbWitness.chkC 0x80 (cfgAt stC 0#64) = true :=
    List.all_eq_true.mp IsaWitness.Release.Export.LtbWitness.chkAll 0x80
      (List.mem_range.mpr (by decide))
  rw [← IsaWitness.Release.Export.LtbWitness.cfgAt_low 0x80 (by decide)] at h0
  change IsaWitness.Release.Export.LtbWitness.chkC 0x80 (cfgAt stC 0x80#64) = true at h0
  rw [← cfgAt_stP, hc] at h0
  simp only [IsaWitness.Release.Export.LtbWitness.chkC, Bool.and_eq_true, decide_eq_true_eq] at h0
  exact ⟨c, acc, rfl, by rw [pc]; exact fetchScope hc facts, h0.2⟩

end T

end IsaWitness.Release.Export.LtbIrqWitness
end
