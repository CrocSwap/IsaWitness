/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.Interface.GB10Data
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section

/-! Signed text (vocabulary.lean.txt,
    section IsaWitness.Chip.GB10); body verbatim (D593). Re-rooted per NAMEMAP (D591/D592). -/

namespace IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Model

def mmfr1Ets : RegisterBits 64 := ⟨0xf#64 <<< 36, 1#64 <<< 36⟩

def debugResources : DebugResources := ⟨6, 4, 2⟩

def dfr0Resources : RegisterBits 64 :=
  let field := fun (n shift : Nat) => BitVec.ofNat 64 (n - 1) <<< shift
  ⟨0xf0f0f000#64, field debugResources.breakpoints 12 |||
    field debugResources.watchpoints 20 ||| field debugResources.contextAwareBreakpoints 28⟩

/-- Masked physical ID rows. See `chip/EVIDENCE.md` for the evidence for each field. -/
def idRegister (pe : Nat) (r : IdRegister) : Option (RegisterBits 64) :=
  match r with
  | .aa64dfr0 => some dfr0Resources
  | .dczid => some ⟨0xf#64, 4#64⟩
  | .aa64pfr0 => some ⟨0xf#64 <<< 52, 0#64⟩
  | .aa64pfr1 => some ⟨(0xf#64 <<< 44) ||| (0xf#64 <<< 24), 0#64⟩
  | .aa64isar0 => some ⟨0xf#64 <<< 20, 2#64 <<< 20⟩
  | .aa64isar1 => some ⟨0xf#64 <<< 20, 2#64 <<< 20⟩
  | .aa64isar2 => some ⟨0xf#64 <<< 52, 0#64⟩
  | .aa64mmfr1 => some mmfr1Ets
  | .ctr => some ⟨0xff#64 <<< 16, 0x44#64 <<< 16⟩
  | _ => (idRows.find? fun x => x.1 == pe && x.2.1 == r).map fun x => x.2.2

/-- Cortex-X925: erratum 4193781 (a TLBI may complete before affected accesses; the kernel
    follows it with a second one, `VALE1IS` with operand zero) is
DECIDED. Speculative-AT and break-before-make classes: UNDECIDED (no complete errata notice in the
    corpus). -/
def x925ErratumClass : ErratumClass → Option Bool
  | .repeatTlbi => some true
  | .speculativeAt => none
  | .breakBeforeMake => none

/-- Cortex-A725: the complete errata list for the part has no erratum of any of these classes (all
    revisions). -/
def a725ErratumClass : ErratumClass → Option Bool
  | _ => some false

/-- Cortex-A725 r0p1 with REVIDR[0] = 1 (GB10): 3114823 (LDP across a 64-byte boundary) is fixed in
    this part;
3711914 (DSB ST might not order younger loads; present in r0p0 and r0p1) applies. Otherwise as
    `a725Errata`. -/
def a725ErratumApplies (e : Erratum) : Option Bool :=
  if e = ⟨"Arm", "3114823"⟩ then some false
  else if e = ⟨"Arm", "3711914"⟩ then some true
  else a725Errata e

/-- The Sail feature enum represents ETS2. Original ETS is recorded by MMFR1.ETS = 1. -/
def withEts (features : Feature → Option Bool) : Feature → Option Bool
  | .FEAT_ETS2 => some (2 ≤ (mmfr1Ets.value.extractLsb' 36 4).toNat)
  | f => features f

def core (i : Fin 20) : CoreProfile :=
  if x925ByPe[i] then ⟨withEts implementedX925, idRegister i.val,
    { x925Micro with debugResources := some debugResources, pmuEventCounterCounts := some [6,
        31] }, x925Errata, x925ErratumClass⟩
  else ⟨withEts implementedA725, idRegister i.val,
    { a725Micro with debugResources := some debugResources, pmuEventCounterCounts := some [6,
        20] }, a725ErratumApplies, a725ErratumClass⟩

/-- SCR_EL3 boot controls for this deployment: NS and RW are set and IRQ, EEL2 and NSE are clear.
See `chip/EVIDENCE.md` for the provenance of the mask. -/
def firmware : FirmwareState := ⟨some ⟨0x4000000000040403#64, 0x401#64⟩⟩

/-- The two physical clusters reported by PPTT and Linux topology. -/
def clusters : ClusterTopology 20 where
  clusterCount := 2
  clusterOf i := if i.val < 10 then 0 else 1

def gb10 : ChipProfile where
  peCount := 20
  core := core
  cache := cache
  memoryMap := memoryMap
  firmware := firmware
  clusters := some clusters


end IsaWitness.Chip.GB10
