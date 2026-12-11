/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.Data

@[expose] public section

/-! # IsaWitness.Chip.GB10: the GB10 instance of the chip schema

20 PEs, two core types (Cortex-A725, MIDR part D87; Cortex-X925, part D85). The per-core rows come from `Data`
(generated, values only).

Model vs chip: GB10's interrupt distributor is at PA 0x0680_0000 (redistributors 0x0688_0000, 5 MiB; ITS
0x0684_0000) and its serial console at PA 0x16A0_0000. The frozen model's device windows are PA[55:16] = 0x2C00 and
0x3C00 (0x2C00_0000 and 0x3C00_0000), so they are NOT GB10's devices. To the model, GB10's real device addresses are
plain memory (`devices_outside_model_windows`). Both facts are stated separately: `ramAvoidsDevices` (real map) and
`ramAvoidsModelWindows` (model constants). -/
open ArmFull ArmFull.Functions
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000

/-! ## The profile -/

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

/-- Cortex-X925: erratum 4193781 (a TLBI may complete before affected accesses; the kernel repeats the TLBI) is
DECIDED. Speculative-AT and break-before-make classes: UNDECIDED (no complete errata notice in the corpus). -/
def x925ErratumClass : ErratumClass → Option Bool
  | .repeatTlbi => some true
  | .speculativeAt => none
  | .breakBeforeMake => none

/-- Cortex-A725: the complete errata list for the part has no erratum of any of these classes (all revisions). -/
def a725ErratumClass : ErratumClass → Option Bool
  | _ => some false

/-- Cortex-A725 r0p1 with REVIDR[0] = 1 (GB10): 3114823 (LDP across a 64-byte boundary) is fixed in this part;
3711914 (DSB ST might not order younger loads; present in r0p0 and r0p1) applies. Otherwise as `a725Errata`. -/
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
    { x925Micro with debugResources := some debugResources, pmuEventCounterCounts := some [6, 31] }, x925Errata, x925ErratumClass⟩
  else ⟨withEts implementedA725, idRegister i.val,
    { a725Micro with debugResources := some debugResources, pmuEventCounterCounts := some [6, 20] }, a725ErratumApplies, a725ErratumClass⟩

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

/-- Both core types report a 64-byte maximum ERG and a 64-byte minimum data line. -/
theorem cacheAndExclusiveGranules (i : Fin gb10.peCount) :
    (gb10.core i).maxExclusiveReservationBytes = some 64 ∧
    (gb10.core i).minDataCacheLineBytes = some 64 := by
  simp only [gb10, core]
  split <;> exact ⟨rfl, rfl⟩

/-! ## Per-core features: homogeneous on decided rows -/

def agreeB (f : Feature) : Bool :=
  match withEts implementedX925 f, withEts implementedA725 f with
  | some a, some b => a == b
  | _, _ => true

theorem agreeB_all (f : Feature) : agreeB f = true := by cases f <;> rfl

/-- The two core types never disagree on a feature both decide (FEAT_RPRFM is decided on X925 only). -/
theorem coreTypes_agree (f : Feature) (a b : Bool) (ha : withEts implementedX925 f = some a)
    (hb : withEts implementedA725 f = some b) : a = b := by
  have h := agreeB_all f
  simp only [agreeB, ha, hb, beq_iff_eq] at h
  exact h

theorem homogeneous : Homogeneous gb10 := by
  intro i j f a b ha hb
  simp only [gb10, core] at ha hb
  split at ha <;> split at hb <;> simp only at ha hb
  · exact Option.some.inj (ha.symm.trans hb)
  · exact coreTypes_agree f a b ha hb
  · exact (coreTypes_agree f b a hb ha).symm
  · exact Option.some.inj (ha.symm.trans hb)

/-! ## The single-table shape, from the per-core data -/

def subB (f : Feature) : Bool :=
  match decidedTable f with
  | some b => withEts implementedX925 f == some b && withEts implementedA725 f == some b
  | none => true

theorem subB_all (f : Feature) : subB f = true := by cases f <;> rfl

/-- Every row the single table decides, both core types decide the same way. -/
theorem table_sub_cores (f : Feature) (b : Bool) (h : decidedTable f = some b) :
    withEts implementedX925 f = some b ∧ withEts implementedA725 f = some b := by
  have h' := subB_all f
  simp only [subB, h, Bool.and_eq_true, beq_iff_eq] at h'
  exact h'

/-- MIDR and REVIDR of PE `i` are fully known (mask all ones) and are `peIds[i]`. -/
theorem ids_known : ∀ i : Fin 20,
    idRegister i.val .midr = some ⟨0xffffffffffffffff#64, (peIds[i.val]!).1⟩ ∧
    idRegister i.val .revidr = some ⟨0xffffffffffffffff#64, (peIds[i.val]!).2⟩ := by
  decide

theorem peIds_length : peIds.length = 20 := rfl

theorem ones64 : (0xffffffffffffffff#64) = BitVec.allOnes 64 := by decide

/-- Per-core membership implies the single-table shape. (The converse fails: the cores decide 59 rows the table
leaves open.) -/
theorem matchesTable_of_matchesChip (r : Regs) (m : MatchesChip gb10 r) : MatchesTable peIds decidedTable r := by
  obtain ⟨i, hmidr, hrevidr, hfeat⟩ := m
  have hi : (core i).idRegister = idRegister i.val := by unfold core; split <;> rfl
  obtain ⟨km, kr⟩ := ids_known i
  have e1 := hmidr _ (by show (core i).idRegister .midr = _; rw [hi]; exact km)
  have e2 := hrevidr _ (by show (core i).idRegister .revidr = _; rw [hi]; exact kr)
  simp only [RegisterBits.holds, ones64, BitVec.and_allOnes] at e1 e2
  refine ⟨⟨peIds[i.val]!, ?_, e1, e2⟩, fun f b hb => hfeat f b ?_⟩
  · have hlt : i.val < peIds.length := by rw [peIds_length]; exact i.isLt
    rw [getElem!_pos peIds i.val hlt]; exact List.getElem_mem hlt
  · obtain ⟨hx, ha⟩ := table_sub_cores f b hb
    show (core i).implemented f = some b
    unfold core; split <;> assumption

/-! ## Platform map: RAM vs devices vs model windows -/

theorem ramAvoidsModelWindows : RamAvoidsModelWindows gb10 :=
  ramAvoidsModelWindows_of_mapCheck (by decide)

theorem ramAvoidsDevices : RamAvoidsDevices gb10 :=
  ramAvoidsDevices_of_mapCheck (by decide)

/-- The known GB10 device spans and base pages are disjoint from both model windows. -/
theorem devices_outside_model_windows (pa : Nat) (hd : ChipDeviceAt gb10 pa) : ¬ ModelDeviceWindow pa :=
  devices_avoid_model_of_mapCheck (by decide) pa hd

/-- The real device bases, stated explicitly (distributor, redistributors, ITS, serial console). -/
theorem real_devices :
    PhysicalMapEntry.mmioBase .interruptDistributor 0x6800000 ∈ memoryMap ∧
    PhysicalMapEntry.mmioSpan .interruptRedistributor ⟨0x6880000, 0x500000⟩ ∈ memoryMap ∧
    PhysicalMapEntry.mmioSpan .interruptTranslationService ⟨0x6840000, 0x20000⟩ ∈ memoryMap ∧
    PhysicalMapEntry.mmioBase .serialConsole 0x16A00000 ∈ memoryMap := by decide

/-- Every GB10 core lacks FEAT_TCR2 (an L2 fact that other layers read). -/
theorem no_tcr2 : ∀ i : Fin 20, (gb10.core i).implemented .FEAT_TCR2 = some false := by decide

/-- The X925 PEs (5-9, 15-19) need repeated TLBI; the A725 PEs do not. -/
theorem repeatTlbi_rows : ∀ i : Fin 20,
    (gb10.core i).erratumClass .repeatTlbi = some x925ByPe[i] := by decide

/-- An L2 erratum classification carried as a named release residual. -/
structure ErratumResidual where
  name : String
  kind : ErratumClass
  appliesTo : Fin gb10.peCount → Bool
  undecided : ∀ i, appliesTo i = true → (gb10.core i).erratumClass kind = none
  evidenceGap : String
  consumer : String

/-- GB10 v1 retains the unresolved speculative-AT class on the X925 PEs. -/
def x925SpeculativeAtResidual : ErratumResidual where
  name := "x925SpeculativeAt"
  kind := .speculativeAt
  appliesTo := fun i => x925ByPe[i]
  undecided := by decide
  evidenceGap := "The evidence corpus has no complete Cortex-X925 errata notice"
  consumer := "CertiFFI.Contract.OS.Tlb.Linux.GB10"

def erratumResidualPremiseReport : List String :=
  let r := x925SpeculativeAtResidual
  [s!"NAMED-RESIDUAL | {r.name} | {r.evidenceGap} | consumer: {r.consumer}"]

/-- No A725 PE has a speculative-AT or break-before-make erratum. X925: undecided. -/
theorem a725_no_at_bbm_errata : ∀ i : Fin 20, x925ByPe[i] = false →
    (gb10.core i).erratumClass .speculativeAt = some false ∧
    (gb10.core i).erratumClass .breakBeforeMake = some false := by decide

/-- The A725 PEs' REVIDR[0] is set (the bit that marks 3114823 fixed), and 3114823 does not apply. -/
theorem a725_ldp_fixed : ∀ i : Fin 20, x925ByPe[i] = false →
    (peIds[i.val]!).2 &&& 1#64 = 1#64 ∧ (gb10.core i).erratumApplies ⟨"Arm", "3114823"⟩ = some false := by decide

end IsaWitness.Chip.GB10
