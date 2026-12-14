/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.GB10
public import IsaWitness.Cycle.Interface.L6MemFetch
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.L3A.NoDataV3

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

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
     (.__num_ctx_breakpoints, dbg.contextAwareBreakpoints),
     (.NUM_PMU_COUNTERS, vheWitnessChoices.pmuCounterCount.value)]
  { d with regs :=
    { p with
      PSTATE := { p.PSTATE with EL := 0#2, nRW := 0#1, SP := 0#1 }
      FeatureImpl := witnessFeatures
      bank_BitVec_32 := p.bank_BitVec_32.set ._EDSCR vheWitnessChoices.edscrWord.value
      bank_BitVec_64 := (witnessControlWords.foldl (fun b (reg, v) => b.set reg v)
        (completeIds witnessCore p.bank_BitVec_64)).set .MDCR_EL3
          (completeWord mdcrEl3BrbeMask vheWitnessChoices.inactiveControlWord.value)
      bank_Int := intRows.foldl (fun b (reg, v) => b.set reg v) p.bank_Int } }


end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
