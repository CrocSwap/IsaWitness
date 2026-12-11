/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.Readiness.Pac
public import IsaWitness.Chip.GB10.Discharge
public import IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Arch.Debug.Internal.ProfilingConfig

@[expose] public section

/-!
An evidence-backed VHE non-vacuity witness for one GB10 PE. Host words combine the
checked deployment masks with explicit model-witness completions. See chip/EVIDENCE.md.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxRecDepth 20000

def witnessPe : Fin gb10.peCount := ⟨0, by decide⟩

/-- The CPU 0 cohort entry, containing the Cortex-A725 r0p1 measurement. -/
def witnessCore : CoreProfile := gb10.core witnessPe

/-- A value chosen to inhabit a witness where the profile allows a range or
does not specify a value. These values do not extend the chip evidence. -/
structure ModelWitnessChoice (α : Type) where
  value : α

/-- Complete a masked physical or programmed word with the supplied witness bits. -/
def completeWord (known : RegisterBits 64) (completion : BitVec 64) : BitVec 64 :=
  (known.value &&& known.mask) ||| (completion &&& ~~~known.mask)

def vheTcrMask : RegisterBits 64 := ⟨0x18a803a70000ffbf#64, 0x000001a200003510#64⟩
def vheSctlrMask : RegisterBits 64 := ⟨0x000000c0030d501f#64, 0x000000000004501d#64⟩

/-- KERNEL-DOC addition to the VHE host TCR evidence. The exact Linux
boot recipe writes T1SZ = 64 - VA_BITS_MIN = 16. The signed TCR mask
above does not include this slice. See chip/EVIDENCE.md. -/
def vheKernelTcrT1sz : RegisterBits 64 := ⟨0x003f0000#64, 0x00100000#64⟩

theorem vheTcr_txsz {tcr : BitVec 64}
    (signedBits : vheTcrMask.holds tcr) (t1szBits : vheKernelTcrT1sz.holds tcr) :
    tcr.extractLsb' 0 6 = 16#6 ∧ tcr.extractLsb' 16 6 = 16#6 := by
  have lo := congrArg (fun w : BitVec 64 => w.extractLsb' 0 6) signedBits
  have hi := congrArg (fun w : BitVec 64 => w.extractLsb' 16 6) t1szBits
  simp only [BitVec.extractLsb'_and] at lo hi
  change tcr.extractLsb' 0 6 &&& 63#6 = 16#6 at lo
  change tcr.extractLsb' 16 6 &&& 63#6 = 16#6 at hi
  have allBits : (63#6) = BitVec.allOnes 6 := rfl
  rw [allBits, BitVec.and_allOnes] at lo hi
  exact ⟨lo, hi⟩

def vheHcr : BitVec 64 := 0x0000000488000038#64
def vheMair : BitVec 64 := 0x000000040044ffff#64

/-- MDCR_EL3.SBRBE is RES0 on both GB10 cohorts, which lack FEAT_BRBE. -/
def mdcrEl3BrbeMask : RegisterBits 64 := ⟨0x0000000300000000#64, 0#64⟩

def scrMask : RegisterBits 64 := firmware.scrEl3.getD ⟨0#64, 0#64⟩

structure VheWitnessChoices where
  pmuCounterCount : ModelWitnessChoice Nat
  tcrUnmeasured : ModelWitnessChoice (BitVec 64)
  sctlrUnmeasured : ModelWitnessChoice (BitVec 64)
  scrUnmeasured : ModelWitnessChoice (BitVec 64)
  inactiveControlWord : ModelWitnessChoice (BitVec 64)
  edscrWord : ModelWitnessChoice (BitVec 32)
  cptrWord : ModelWitnessChoice (BitVec 64)
  idUnmeasured : ModelWitnessChoice (BitVec 64)
  unmeasuredFeature : ModelWitnessChoice Bool

def vheWitnessChoices : VheWitnessChoices where
  pmuCounterCount := ⟨6⟩
  tcrUnmeasured := ⟨0x015001f2b5503510#64 &&& ~~~vheTcrMask.mask⟩
  sctlrUnmeasured :=
    let bootWithPanAndBti := (0x0200002034f4d91d#64 &&& ~~~(1#64 <<< 23)) ||| (3#64 <<< 35)
    ⟨bootWithPanAndBti &&& ~~~vheSctlrMask.mask⟩
  scrUnmeasured := ⟨0x30501#64 &&& ~~~scrMask.mask⟩
  inactiveControlWord := ⟨0#64⟩
  edscrWord := ⟨2#32⟩
  cptrWord := ⟨(3#64 <<< 20) ||| (3#64 <<< 16)⟩
  idUnmeasured := ⟨0#64⟩
  unmeasuredFeature := ⟨false⟩

def witnessFeatures : Vector Bool 259 :=
  Vector.ofFn fun i => (witnessCore.implemented (Feature_of_num i.val)).getD
    vheWitnessChoices.unmeasuredFeature.value

def vheTcr : BitVec 64 := completeWord vheTcrMask vheWitnessChoices.tcrUnmeasured.value
def vheSctlr : BitVec 64 := completeWord vheSctlrMask vheWitnessChoices.sctlrUnmeasured.value

def inactiveControlRegisters : List (String × Bank_BitVec_64) :=
  [("SCTLR_EL1", .SCTLR_EL1), ("TCR_EL1", .TCR_EL1), ("TCR_EL3", .TCR_EL3),
   ("VTCR_EL2", .VTCR_EL2), ("TCR2_EL1", .TCR2_EL1), ("TCR2_EL2", .TCR2_EL2),
   ("MAIR_EL1", .MAIR_EL1), ("MAIR_EL3", .MAIR_EL3), ("GPCCR_EL3", .GPCCR_EL3),
   ("BRBIDR0_EL1", .BRBIDR0_EL1)]

/-- Premise-report entries for the non-vacuity witness, emitted from the same
typed values that initialize the model state. -/
def vheWitnessPremiseReport : List String :=
  let c := vheWitnessChoices
  let row (label value : String) := s!"MODEL-WITNESS-CHOICE | {label} | {value}"
  let word (v : ModelWitnessChoice (BitVec 64)) := s!"0x{v.value.toHex}"
  erratumResidualPremiseReport ++
  [row "PMU event counter count" (toString c.pmuCounterCount.value),
   row "TCR_EL2 bits outside the deployment mask" (word c.tcrUnmeasured),
   row "SCTLR_EL2 bits outside the deployment mask" (word c.sctlrUnmeasured),
   row "SCR_EL3 bits outside the firmware mask" (word c.scrUnmeasured),
   row (String.intercalate ", " (inactiveControlRegisters.map Prod.fst)) (word c.inactiveControlWord),
   s!"ARCH-RES0 | MDCR_EL3.SBRBE | 0x{(mdcrEl3BrbeMask.value.extractLsb' 32 2).toHex}",
   row "MDCR_EL3 bits outside SBRBE" (word c.inactiveControlWord),
   row "EDSCR (non-debug status)" s!"0x{c.edscrWord.value.toHex}",
   row "CPTR_EL2" (word c.cptrWord),
   row "Unmeasured bits of profiled ID registers" (word c.idUnmeasured)] ++
  (List.range 259).filterMap fun i =>
    let feature := Feature_of_num i
    if (witnessCore.implemented feature).isNone then
      some (row (reprStr feature) (toString c.unmeasuredFeature.value))
    else none

/-- The physical ID registers present in the frozen model. The chip profile also
retains ID coordinates which the model does not name. -/
def modelIdRegisters : List (IdRegister × Bank_BitVec_64) :=
  [(.midr, .MIDR_EL1), (.revidr, .REVIDR_EL1), (.aidr, .AIDR_EL1),
   (.mpidr, .MPIDR_EL1), (.ctr, .CTR_EL0), (.dczid, .DCZID_EL0),
   (.aa64dfr0, .ID_AA64DFR0_EL1), (.aa64dfr1, .ID_AA64DFR1_EL1),
   (.aa64isar0, .ID_AA64ISAR0_EL1), (.aa64isar1, .ID_AA64ISAR1_EL1),
   (.aa64isar2, .ID_AA64ISAR2_EL1), (.aa64mmfr0, .ID_AA64MMFR0_EL1),
   (.aa64mmfr1, .ID_AA64MMFR1_EL1), (.aa64mmfr2, .ID_AA64MMFR2_EL1),
   (.aa64mmfr3, .ID_AA64MMFR3_EL1), (.aa64mmfr4, .ID_AA64MMFR4_EL1),
   (.aa64pfr0, .ID_AA64PFR0_EL1), (.aa64pfr1, .ID_AA64PFR1_EL1),
   (.aa64pfr2, .ID_AA64PFR2_EL1), (.aa64smfr0, .ID_AA64SMFR0_EL1),
   (.aa64zfr0, .ID_AA64ZFR0_EL1), (.aa64afr0, .ID_AA64AFR0_EL1),
   (.aa64afr1, .ID_AA64AFR1_EL1)]

def completeIds (c : CoreProfile) (bank : RegMap Bank_BitVec_64 (BitVec 64)) :
    RegMap Bank_BitVec_64 (BitVec 64) :=
  modelIdRegisters.foldl (fun b (id, reg) =>
    match c.idRegister id with
    | none => b
    | some bits => b.set reg (completeWord bits vheWitnessChoices.idUnmeasured.value)) bank

def witnessControlWords : List (Bank_BitVec_64 × BitVec 64) :=
  [(.HCR_EL2, vheHcr), (.TCR_EL2, vheTcr), (.SCTLR_EL2, vheSctlr), (.MAIR_EL2, vheMair),
   (.SCR_EL3, completeWord scrMask vheWitnessChoices.scrUnmeasured.value),
   (.CPTR_EL2, vheWitnessChoices.cptrWord.value)] ++
  inactiveControlRegisters.map (fun (_, reg) => (reg, vheWitnessChoices.inactiveControlWord.value))

noncomputable def vheWitness (see : Int) : State :=
  let d : State := default
  let p : Regs := d.regs
  let micro := witnessCore.microarchitecture
  let dbg := micro.debugResources.getD ⟨0, 0, 0⟩
  let intRows : List (Bank_Int × Int) :=
    [(.SEE, see), (.__max_implemented_sveveclen, micro.maxSveVectorBits.getD 0),
     (.__max_implemented_smeveclen, micro.maxSmeVectorBits.getD 0),
     (.__supported_pa_size, micro.physicalAddressBits.getD 0),
     (.NUM_BREAKPOINTS, dbg.breakpoints), (.NUM_WATCHPOINTS, dbg.watchpoints),
     (.__num_ctx_breakpoints, dbg.contextAwareBreakpoints), (.NUM_PMU_COUNTERS, vheWitnessChoices.pmuCounterCount.value)]
  { d with regs :=
    { p with
      PSTATE := { p.PSTATE with EL := 0#2, nRW := 0#1, SP := 0#1 }
      FeatureImpl := witnessFeatures
      bank_BitVec_32 := p.bank_BitVec_32.set ._EDSCR vheWitnessChoices.edscrWord.value
      bank_BitVec_64 := (witnessControlWords.foldl (fun b (reg, v) => b.set reg v)
        (completeIds witnessCore p.bank_BitVec_64)).set .MDCR_EL3
          (completeWord mdcrEl3BrbeMask vheWitnessChoices.inactiveControlWord.value)
      bank_Int := intRows.foldl (fun b (reg, v) => b.set reg v) p.bank_Int } }

theorem vheWitness_edscr_status (see : Int) :
    _get_EDSCR_Type_STATUS (Register._EDSCR.get (vheWitness see).regs) = 2#6 := rfl

theorem vheWitness_mdcrEl3_sbrbe (see : Int) :
    _get_MDCR_EL3_Type_SBRBE (Register.MDCR_EL3.get (vheWitness see).regs) = 0#2 := by
  change _get_MDCR_EL3_Type_SBRBE (completeWord mdcrEl3BrbeMask vheWitnessChoices.inactiveControlWord.value) = _
  decide

theorem witnessFeature (see : Int) (f : Feature) :
    featureAt (vheWitness see).regs f = (witnessCore.implemented f).getD vheWitnessChoices.unmeasuredFeature.value := by
  have hBound : Sail.Int.toNatChecked (num_of_Feature f) < 259 := by cases f <;> decide
  have hDecode : Feature_of_num (Sail.Int.toNatChecked (num_of_Feature f)) = f := by cases f <;> rfl
  change witnessFeatures[Sail.Int.toNatChecked (num_of_Feature f)]! = _
  rw [getElem!_pos witnessFeatures _ hBound]
  simp only [witnessFeatures, Vector.getElem_ofFn, hDecode]

theorem vheWitnessMatches (see : Int) : MatchesChipCensus gb10 (vheWitness see).regs := by
  refine ⟨witnessPe, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro bits h
    have eq : some ⟨0xffffffffffffffff#64, 0x410fd871#64⟩ = some bits := h
    cases eq
    change (⟨0xffffffffffffffff#64, 0x410fd871#64⟩ : RegisterBits 64).holds 0x410fd871#64
    decide
  · intro bits h
    have eq : some ⟨0xffffffffffffffff#64, 1#64⟩ = some bits := h
    cases eq
    change (⟨0xffffffffffffffff#64, 1#64⟩ : RegisterBits 64).holds 1#64
    decide
  · intro f v h
    change witnessCore.implemented f = some v at h
    rw [witnessFeature, h]
    rfl
  · intro n h
    have eq : some 128 = some n := h
    cases eq
    rfl
  · intro n h
    have : (none : Option Nat) = some n := h
    cases this
  · intro n h
    have eq : some 40 = some n := h
    cases eq
    rfl
  · intro counts h
    have eq : some [6, 20] = some counts := h
    cases eq
    exact ⟨6, by simp, rfl⟩
  · intro counts h
    have eq : some ⟨6, 4, 2⟩ = some counts := h
    cases eq
    exact ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
  · intro bs h
    have eq : some 4#4 = some bs := h
    cases eq
    rfl

theorem vheWitnessMairReady (see : Int) : MairEncodingsWellFormed (vheWitness see).regs := by
  intro i hi
  have el1 : Register.MAIR_EL1.get (vheWitness see).regs = 0#64 := rfl
  have el2 : Register.MAIR_EL2.get (vheWitness see).regs = vheMair := rfl
  have el3 : Register.MAIR_EL3.get (vheWitness see).regs = 0#64 := rfl
  rw [el1, el2, el3]
  iterate 8 (rcases i with _ | i; · simp (config := {decide := true}) [MairByteOk])
  omega

/-- The witnessed GB10 hardware and the ratified slice of the VHE host controls. -/
structure VheWitnessShape (s : State) : Prop where
  hardware : MatchesChipCensus gb10 s.regs
  hcr : Register.HCR_EL2.get s.regs = vheHcr
  tcr : vheTcrMask.holds (Register.TCR_EL2.get s.regs)
  sctlr : vheSctlrMask.holds (Register.SCTLR_EL2.get s.regs)
  mair : Register.MAIR_EL2.get s.regs = vheMair
  scr : ∀ bits, firmware.scrEl3 = some bits → bits.holds (Register.SCR_EL3.get s.regs)

theorem vheWitnessShape (see : Int) : VheWitnessShape (vheWitness see) where
  hardware := vheWitnessMatches see
  hcr := rfl
  tcr := by
    change vheTcrMask.holds vheTcr
    decide
  sctlr := by
    change vheSctlrMask.holds vheSctlr
    decide
  mair := rfl
  scr := by
    intro bits given
    have eq : some ⟨0x4000000000040403#64, 0x401#64⟩ = some bits := given
    cases eq
    change (⟨0x4000000000040403#64, 0x401#64⟩ : RegisterBits 64).holds 0x30501#64
    decide

/-- Firmware's SCR_EL3 mask fixes NS for the witnessed host. -/
theorem VheWitnessShape.nonSecure {s : State} (shape : VheWitnessShape s) :
    _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1 := by
  have scr := congrArg (fun w : BitVec 64 => w.extractLsb' 0 1) (shape.scr scrMask rfl)
  simp only [BitVec.extractLsb'_and] at scr
  change (Register.SCR_EL3.get s.regs).extractLsb' 0 1 &&& 1#1 = 1#1 at scr
  have allBits : (1#1) = BitVec.allOnes 1 := rfl
  rw [allBits, BitVec.and_allOnes] at scr
  exact scr.trans allBits.symm

/-- The witnessed feature and control values select the VHE host bank. -/
theorem vheHostAt {s : State} (shape : VheWitnessShape s) :
    SimdAccess.hostAt s.regs = true := by
  have matched := matchesChip_of_full shape.hardware.full
  have el2 := featureAt_of_commonFeature matched
    (show gb10.commonFeature .FEAT_AA64EL2 = some true by decide)
  have vhe := featureAt_of_commonFeature matched
    (show gb10.commonFeature .FEAT_VHE = some true by decide)
  have ns : SimdAccess.nonSecure s.regs = true :=
    beq_iff_eq.mpr shape.nonSecure
  simp only [SimdAccess.hostAt, SimdAccess.el2At, SimdAccess.hasEL2,
    SimdAccess.hostBits, vhe, el2, ns, shape.hcr, Bool.true_and, Bool.or_true, Bool.true_or]
  decide

/-- The GB10 VHE shape supplies the model's SPE routing context at AArch64 EL0. -/
theorem vheHostProfilingContext {s : State} (shape : VheWitnessShape s)
    (el0 : s.regs.PSTATE.EL = 0#2) (aarch64 : s.regs.PSTATE.nRW = 0#1) :
    Debug.HostProfilingContext s.regs := by
  obtain ⟨aa64el0, _, el2, el3, _, no32el1, no32el2, no32el3, _⟩ :=
    gb10_core_l1_features shape.hardware.full
  have noRme := featureAt_of_commonFeature (matchesChip_of_full shape.hardware.full)
    (show gb10.commonFeature .FEAT_RME = some false by decide)
  refine ⟨el0, aarch64, aa64el0, ⟨no32el1, no32el2, no32el3⟩, noRme, ?_, ?_, shape.nonSecure, ?_⟩
  · simp [Regime.haveEL, EL0, EL1, EL2, EL3, el3]
  · simp [Regime.haveEL, EL0, EL1, EL2, el2]
  · change _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1
    rw [shape.hcr]
    decide

/-- The active host TCR meets both address-size slices used by pointer authentication. -/
theorem vheHostTxsz {s : State} (shape : VheWitnessShape s)
    (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs)) :
    SimdAccess.hostAt s.regs = true ∧
      (Register.TCR_EL2.get s.regs).extractLsb' 0 6 = 16#6 ∧
      (Register.TCR_EL2.get s.regs).extractLsb' 16 6 = 16#6 :=
  ⟨vheHostAt shape, vheTcr_txsz shape.tcr t1sz⟩

/-- GB10's source-backed active VHE TCR supplies the PAC address-size premise. -/
theorem vheHostPacTxSZ {s : State} (shape : VheWitnessShape s)
    (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs)) :
    IsaWitness.Std.PacTxSZWellFormed s.regs := by
  obtain ⟨host, t0, t1⟩ := vheHostTxsz shape t1sz
  exact IsaWitness.Std.pacTxSZ_of_host host t0 t1

/-- The concrete VHE witness also satisfies the source-derived T1SZ slice. -/
theorem vheWitnessTcrT1sz (see : Int) :
    vheKernelTcrT1sz.holds (Register.TCR_EL2.get (vheWitness see).regs) := by
  change vheKernelTcrT1sz.holds vheTcr
  decide

/-- The real VHE host controls are compatible with every v2.4 readiness atom.
Instantiate the SEE latch within the selected form's generated bounds. -/
theorem gb10_vhe_userReady (f : Form) (see : Int)
    (seeLt : see < f.seeIndex) (seeGe : ∀ k, f.seeFloor = some k → k ≤ see) :
    ∃ s, UserReady f s ∧ VheWitnessShape s := by
  let s := vheWitness see
  have cfg := gb10_discharges_L1 (vheWitnessMatches see) (vheWitnessMairReady see)
  exact ⟨s, cfg.userReady f rfl rfl seeLt seeGe, vheWitnessShape see⟩

theorem gb10_vhe_userReady_b :
    ∃ s, UserReady .«b_uncond_aarch64_instrs_branch_unconditional_immediate» s ∧ VheWitnessShape s :=
  gb10_vhe_userReady _ (-1) (by decide) (by intro _ floor; cases floor)


end IsaWitness.Chip.GB10
