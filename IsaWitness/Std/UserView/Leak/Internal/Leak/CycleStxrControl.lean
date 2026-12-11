/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkTranslate
public import IsaWitness.Std.Arch.Translate.Internal.L2.TopAddr

public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleStxrControl`: Before/after control for `STXR`/`STLXR` monitor-fail VA observation

Demonstrates both sides of directive `cd70`:
1. Before (`dataVATraceV2` only): `AArch64_ExclusiveMonitorsPass (s.regs.gpr[0]) 8` from
   `LowEq (fun _ => False) stxrS1 stxrS2` (differing only in `X0`: `0x1000` vs `0x40001000`)
   succeeds with `.ok false t1` and `.ok false t2` (monitor-fail, skipping `Mem_set`), emitting
   empty `dataVATraceV2` (`[] = []`) and public walk reads, yet distinct erased walk events
   (`memAccesses = [(false, 0, 8)] ≠ [(false, 8, 8)]`).
2. After (`exclStoreObservedTrace`): observing `(some ea.toNat, width, true)` on both monitor-pass
   and monitor-fail rejects the differing-`X0` pair (`[(some 0x1000, 8, true)] ≠ [(some 0x40001000, 8, true)]`).
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def stxrDescBytes : List (Nat × BitVec 8) :=
  [(0, 0x41#8), (1, 0x04#8), (2, 0#8), (3, 0#8), (4, 0#8), (5, 0#8), (6, 0#8), (7, 0#8),
   (8, 0x41#8), (9, 0x04#8), (10, 0#8), (11, 0x40#8), (12, 0#8), (13, 0#8), (14, 0#8), (15, 0#8)]

noncomputable def mkStxrControlState (x0 : BitVec 64) : State :=
  let s : State := default
  let r := s.regs
  { s with
    mem := stxrDescBytes.foldl (fun m p => m.insert p.1 p.2) s.mem
    regs := { r with
      gpr := r.gpr.set 0 x0
      PSTATE := { r.PSTATE with EL := 0#2, nRW := 0#1, BTYPE := 0#2 }
      FeatureImpl := Vector.ofFn (fun i =>
        i.val == (num_of_Feature .FEAT_AA64EL0).toNat ||
        i.val == (num_of_Feature .FEAT_AA64EL1).toNat ||
        i.val == (num_of_Feature .FEAT_AA64EL2).toNat ||
        i.val == (num_of_Feature .FEAT_AA64EL3).toNat ||
        i.val == (num_of_Feature .FEAT_VHE).toNat)
      bank_BitVec_64 :=
        RegMap.set (RegMap.set (RegMap.set (RegMap.set (RegMap.set
          r.bank_BitVec_64 .SCTLR_EL2 1#64)
          .TCR_EL2 25#64)
          .SCR_EL3 0x401#64)
          .HCR_EL2 ((1#64 <<< 27) ||| (1#64 <<< 34)))
          .MAIR_EL2 0xffffffffffffffff#64
      bank_Bool := (r.bank_Bool.set .__tlb_enabled false).set .SPESampleInFlight false
      bank_Int := r.bank_Int.set .__supported_pa_size 48 } }

noncomputable def stxrS1 : State := mkStxrControlState 0x1000#64
noncomputable def stxrS2 : State := mkStxrControlState 0x40001000#64

private noncomputable def stxrExAcc : AccessDescriptor :=
  match CreateAccDescExLDST .MemOp_STORE false false stxrS1 with
  | .ok a _ => a
  | .error _ _ => default

private noncomputable def stxrMid1 : State :=
  match CreateAccDescExLDST .MemOp_STORE false false stxrS1 with
  | .ok _ u => u
  | .error _ u => u

private noncomputable def stxrMid2 : State :=
  match CreateAccDescExLDST .MemOp_STORE false false stxrS2 with
  | .ok _ u => u
  | .error _ u => u

private theorem stxrCreate1 :
    CreateAccDescExLDST .MemOp_STORE false false stxrS1 = .ok stxrExAcc stxrMid1 := by
  cases h : CreateAccDescExLDST .MemOp_STORE false false stxrS1 with
  | error e u =>
    have hok : (match CreateAccDescExLDST .MemOp_STORE false false stxrS1 with
      | .ok _ _ => true | .error _ _ => false) = true := by rfl
    rw [h] at hok; cases hok
  | ok a u =>
    have ha : stxrExAcc = a := by unfold stxrExAcc; rw [h]
    have hu : stxrMid1 = u := by unfold stxrMid1; rw [h]
    rw [ha, hu]

private theorem stxrCreate2 :
    CreateAccDescExLDST .MemOp_STORE false false stxrS2 = .ok stxrExAcc stxrMid2 := by
  have hsame : (match CreateAccDescExLDST .MemOp_STORE false false stxrS2 with
      | .ok a _ => a | .error _ _ => default) = stxrExAcc := by rfl
  cases h : CreateAccDescExLDST .MemOp_STORE false false stxrS2 with
  | error e u =>
    have hok : (match CreateAccDescExLDST .MemOp_STORE false false stxrS2 with
      | .ok _ _ => true | .error _ _ => false) = true := by rfl
    rw [h] at hok; cases hok
  | ok a u =>
    rw [h] at hsame
    have ha : a = stxrExAcc := hsame
    have hu : stxrMid2 = u := by unfold stxrMid2; rw [h]
    rw [ha, hu]

private def stxrMemFn : Nat → BitVec 8 :=
  fun a =>
    if a = 0 then 0x41#8 else if a = 1 then 0x04#8
    else if a = 8 then 0x41#8 else if a = 9 then 0x04#8
    else if a = 11 then 0x40#8 else 0#8

private theorem stxrMid1_mem_eq : stxrMid1.mem = stxrS1.mem := by rfl
private theorem stxrMid2_mem_eq : stxrMid2.mem = stxrS1.mem := by rfl
private theorem stxrMid1_ev_eq : stxrMid1.events = stxrS1.events := by rfl
private theorem stxrMid2_ev_eq : stxrMid2.events = stxrS2.events := by rfl

private theorem memOf_stxrS1 : memOf stxrS1 = stxrMemFn := by
  funext a
  show (stxrDescBytes.foldl (fun m p => m.insert p.1 p.2) (default : State).mem).getD a 0#8 = stxrMemFn a
  simp only [stxrDescBytes, List.foldl_cons, List.foldl_nil, Std.ExtHashMap.getD_insert, stxrMemFn]
  by_cases h15 : 15 = a; · subst h15; rfl
  simp only [beq_iff_eq, h15, ↓reduceIte]
  by_cases h14 : 14 = a; · subst h14; rfl
  simp only [h14, ↓reduceIte]
  by_cases h13 : 13 = a; · subst h13; rfl
  simp only [h13, ↓reduceIte]
  by_cases h12 : 12 = a; · subst h12; rfl
  simp only [h12, ↓reduceIte]
  by_cases h11 : 11 = a; · subst h11; rfl
  simp only [h11, ↓reduceIte]
  by_cases h10 : 10 = a; · subst h10; rfl
  simp only [h10, ↓reduceIte]
  by_cases h9 : 9 = a; · subst h9; rfl
  simp only [h9, ↓reduceIte]
  by_cases h8 : 8 = a; · subst h8; rfl
  simp only [h8, ↓reduceIte]
  by_cases h7 : 7 = a; · subst h7; rfl
  simp only [h7, ↓reduceIte]
  by_cases h6 : 6 = a; · subst h6; rfl
  simp only [h6, ↓reduceIte]
  by_cases h5 : 5 = a; · subst h5; rfl
  simp only [h5, ↓reduceIte]
  by_cases h4 : 4 = a; · subst h4; rfl
  simp only [h4, ↓reduceIte]
  by_cases h3 : 3 = a; · subst h3; rfl
  simp only [h3, ↓reduceIte]
  by_cases h2 : 2 = a; · subst h2; rfl
  simp only [h2, ↓reduceIte]
  by_cases h1 : 1 = a; · subst h1; rfl
  simp only [h1, ↓reduceIte]
  by_cases h0 : 0 = a; · subst h0; rfl
  simp only [h0, ↓reduceIte]
  have ha0 : a ≠ 0 := Ne.symm h0
  have ha1 : a ≠ 1 := Ne.symm h1
  have ha8 : a ≠ 8 := Ne.symm h8
  have ha9 : a ≠ 9 := Ne.symm h9
  have ha11 : a ≠ 11 := Ne.symm h11
  simp only [ha0, ha1, ha8, ha9, ha11, ↓reduceIte]
  show (∅ : Std.ExtHashMap Nat (BitVec 8)).getD a 0#8 = 0#8
  simp

private theorem memOf_stxrMid1 : memOf stxrMid1 = stxrMemFn := by
  unfold memOf; rw [stxrMid1_mem_eq]; exact memOf_stxrS1

private theorem memOf_stxrMid2 : memOf stxrMid2 = stxrMemFn := by
  unfold memOf; rw [stxrMid2_mem_eq]; exact memOf_stxrS1

private theorem stxrS1_mem_some (a : Nat) (ha : a < 16) : (stxrS1.mem.get? a).isSome := by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨
         a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stxrS1, mkStxrControlState, stxrDescBytes, Std.ExtHashMap.get?_eq_getElem?]

private theorem someStxrCfg1 : (cfgAt stxrMid1 0x1000#64).isSome = true := by rfl
private theorem someStxrCfg2 : (cfgAt stxrMid2 0x40001000#64).isSome = true := by rfl
private noncomputable def stxrCfg1 : Cfg := (cfgAt stxrMid1 0x1000#64).get someStxrCfg1
private noncomputable def stxrCfg2 : Cfg := (cfgAt stxrMid2 0x40001000#64).get someStxrCfg2

private theorem stxrScope1 : InScope stxrMid1 0x1000#64 stxrExAcc stxrCfg1 where
  cfg := by rfl
  el0 := by rfl
  nonsecure := by rfl
  kind := Or.inl (by rfl)
  plain := ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩
  s1on := by rfl
  execEL0 := by rfl
  aarch64 := by rfl
  aa64el0 := by rfl
  noA32 := ⟨by rfl, by rfl, by rfl⟩
  curSS := by rfl
  noSPE := by rfl
  debugQuiet := ⟨⟨false, by rfl, Or.inl rfl⟩, by rfl⟩
  descMem := by
    rw [memOf_stxrMid1]
    have hreads : (translate stxrCfg1 stxrMemFn (accessOf stxrExAcc true) 0x1000#64).reads = [0] := by rfl
    rw [hreads]
    intro a ha i hi
    rw [List.mem_singleton] at ha; subst ha
    rw [stxrMid1_mem_eq]
    refine ⟨stxrS1_mem_some (0 + i) (by omega), ?_, ?_⟩
    · have : (0 + i) >>> 16 = 0 := by omega
      rw [this]; decide
    · have : (0 + i) >>> 16 = 0 := by omega
      rw [this]; decide

private theorem stxrScope2 : InScope stxrMid2 0x40001000#64 stxrExAcc stxrCfg2 where
  cfg := by rfl
  el0 := by rfl
  nonsecure := by rfl
  kind := Or.inl (by rfl)
  plain := ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩
  s1on := by rfl
  execEL0 := by rfl
  aarch64 := by rfl
  aa64el0 := by rfl
  noA32 := ⟨by rfl, by rfl, by rfl⟩
  curSS := by rfl
  noSPE := by rfl
  debugQuiet := ⟨⟨false, by rfl, Or.inl rfl⟩, by rfl⟩
  descMem := by
    rw [memOf_stxrMid2]
    have hreads : (translate stxrCfg2 stxrMemFn (accessOf stxrExAcc true) 0x40001000#64).reads = [8] := by rfl
    rw [hreads]
    intro a ha i hi
    rw [List.mem_singleton] at ha; subst ha
    rw [stxrMid2_mem_eq]
    refine ⟨stxrS1_mem_some (8 + i) (by omega), ?_, ?_⟩
    · have : (8 + i) >>> 16 = 0 := by omega
      rw [this]; decide
    · have : (8 + i) >>> 16 = 0 := by omega
      rw [this]; decide

private theorem lowEq_stxrS1_stxrS2 : LowEq (fun _ => False) stxrS1 stxrS2 := by
  refine ⟨?_, fun _ _ => rfl, rfl⟩
  have hself := (userContentOf_self stxrS2.regs).symm
  have hsame : userContentOf stxrS1.regs stxrS2.regs = userContentOf stxrS2.regs stxrS2.regs := by
    unfold userContentOf stxrS1 stxrS2 mkStxrControlState
    rfl
  exact hself.trans hsame.symm

private theorem memAccesses_eraseValue_stxr (L : List Event) :
    memAccesses (L.map eraseValue) = memAccesses L := by
  simp only [memAccesses, List.filterMap_map]
  congr 1; funext e; cases e <;> rfl

private theorem memAccesses_read_pa_stxr {L : List Event} {pa n : Nat} {va : Option Nat}
    {ak : Access_kind arm_acc_type} {tag : Bool}
    (hmem : Event.memRead pa n va ak tag ∈ L) :
    (false, pa, n) ∈ memAccesses L := by
  unfold memAccesses
  exact List.mem_filterMap.mpr ⟨_, hmem, rfl⟩

private theorem stxrAlts1_ok :
    (translate stxrCfg1 stxrMemFn (accessOf stxrExAcc true) 0x1000#64).alts.all (fun a =>
      match a.outcome with | .ok pa _ _ _ => pa == 0x1000 && a.update.isNone | _ => false) = true := by rfl

private theorem stxrAlts2_ok :
    (translate stxrCfg2 stxrMemFn (accessOf stxrExAcc true) 0x40001000#64).alts.all (fun a =>
      match a.outcome with | .ok pa _ _ _ => pa == 0x40001000 && a.update.isNone | _ => false) = true := by rfl

private theorem exclPass_monitor_fail_one
    (s0 mid : State) (va : BitVec 64) (cfg : Cfg) (expectedWalkPA : Nat)
    (hCreate : CreateAccDescExLDST .MemOp_STORE false false s0 = .ok stxrExAcc mid)
    (hMidEv : mid.events = s0.events)
    (hMidMem : memOf mid = stxrMemFn)
    (hScope : InScope mid va stxrExAcc cfg)
    (hTlb : Register.__tlb_enabled.get mid.regs = false)
    (hRme : featureAt mid.regs .FEAT_RME = false)
    (hReg : runVal (TranslationRegime EL0) mid = some .Regime_EL20)
    (hMde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get mid.regs) = 0#1)
    (hHde : _get_EDSCR_Type_HDE (Register._EDSCR.get mid.regs) = 0#1)
    (hAlts : (translate cfg stxrMemFn (accessOf stxrExAcc true) va).alts.all (fun a =>
      match a.outcome with | .ok _ _ _ _ => a.update.isNone | _ => false) = true)
    (hAcc : accessesOf (translate cfg stxrMemFn (accessOf stxrExAcc true) va) none = [(false, expectedWalkPA, 8)])
    (hNotGic : expectedWalkPA >>> 16 ≠ GIC_BASE.toNat)
    (hAligned : IsAligned__1 va 8 = true)
    (hCS : mid.choiceState = (default : State).choiceState) :
    ∃ t, AArch64_ExclusiveMonitorsPass va 8 s0 = .ok false t ∧
      dataVATraceV2 (eventDelta s0 t) = [] ∧
      memAccesses (eventDelta s0 t) = [(false, expectedWalkPA, 8)] := by
  have htr := translateAddress_with_fault_fields hScope (Or.inl (by rfl)) true 8
  rcases htr with ⟨ad, u, htr_run, alt, halt, evs, hag, hupd, hacc_eq⟩
  have hupd_none : alt.update = none ∧ ∃ pa a g p, alt.outcome = .ok pa a g p := by
    rw [hMidMem] at halt
    have h1 := List.all_eq_true.mp hAlts alt halt
    cases ho : alt.outcome with
    | fault f => rw [ho] at h1; cases h1
    | ok pa a g p => rw [ho] at h1; exact ⟨Option.isNone_iff_eq_none.mp h1, pa, a, g, p, rfl⟩
  rcases hupd_none with ⟨hnone, pa, a, g, p, hok⟩
  rw [hok] at hag
  have hf : IsFault ad = false := by unfold IsFault; rw [hag.2.1]; rfl
  have hacc_val : memAccesses evs = [(false, expectedWalkPA, 8)] := by
    rw [hacc_eq.1, hMidMem, hnone, hAcc]
  have hne := translateAddress_nonGicNonExplicit va stxrExAcc true 8 (by rfl) mid u ad hTlb hRme hReg hMde hHde htr_run
  have hlb_ev : (leafBase stxrExAcc (translate cfg (memOf mid) (accessOf stxrExAcc true) va) mid).events = mid.events := by
    unfold leafBase; split <;> rfl
  have hupd_ev : u.events.toList = mid.events.toList ++ evs := by
    have h1 := hupd.2.2.1; rw [hlb_ev] at h1; exact h1
  have hev_mid : eventDelta mid u = evs := eventDelta_of_append hupd_ev
  have hdata_nil : dataVATraceV2 (eventDelta mid u) = [] := by
    refine (nonGicNonExplicit_to_dataVATraceV2_nil hne.2 ?_).2.2
    intro e hmem pa' n va' ak tag heq
    subst heq
    have hma := memAccesses_read_pa_stxr hmem
    rw [hev_mid, hacc_val, List.mem_singleton] at hma
    injection hma with _ hpa
    injection hpa with hpa _
    rw [hpa]; exact hNotGic
  -- IsExclusiveLocal draws undefined_bool_at (occLabel 1680) () -> false on default choiceState
  have hlb_cs : (leafBase stxrExAcc (translate cfg (memOf mid) (accessOf stxrExAcc true) va) mid).choiceState = mid.choiceState := by
    unfold leafBase; split <;> rfl
  have hu_cs : u.choiceState = (default : State).choiceState := by
    have h1 := hupd.2.2.2.1; rw [hlb_cs, hCS] at h1; exact h1
  have hloc : ∃ t, IsExclusiveLocal ad.paddress (ProcessorID ()) 8 u = .ok false t ∧ t.events = u.events := by
    unfold IsExclusiveLocal undefined_bool_at PreSail.undefined_bool_at PreSail.chooseAt
    simp only [PreSail.occLabel, Bind.bind, EStateM.bind, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      get, getThe, MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure, hu_cs]
    exact ⟨_, rfl, rfl⟩
  rcases hloc with ⟨t, hloc_run, ht_ev⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · unfold AArch64_ExclusiveMonitorsPass
    simp only [Bind.bind, EStateM.bind, hCreate, hAligned, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Pure.pure, EStateM.pure, AArch64_IsExclusiveVA, htr_run, hf, hloc_run, Bool.false_and]
  · have hdelta : eventDelta s0 t = eventDelta mid u := by
      simp only [eventDelta, ht_ev, hMidEv]
    rw [hdelta]; exact hdata_nil
  · have hdelta : eventDelta s0 t = eventDelta mid u := by
      simp only [eventDelta, ht_ev, hMidEv]
    rw [hdelta, hev_mid, hacc_val]

/-- Concrete before/after control for directive `cd70`:
1. Before (`dataVATraceV2` only): `AArch64_ExclusiveMonitorsPass (s.regs.gpr[0]) 8` from
   `LowEq (fun _ => False) stxrS1 stxrS2` (`X0 = 0x1000` vs `0x40001000`) returns `.ok false`
   (monitor-fail) on both runs with `dataVATraceV2 = [] = []` and public walk reads, yet distinct
   erased walk events (`[(false, 0, 8)] ≠ [(false, 8, 8)]`).
2. After (`exclStoreObservedTrace`): observing `(some ea.toNat, width, true)` rejects the pair. -/
theorem stxr_monitor_fail_control_pair :
    ∃ (t1 t2 : State),
      LowEq (fun _ => False) stxrS1 stxrS2 ∧
      AArch64_ExclusiveMonitorsPass (stxrS1.regs.gpr[0]) 8 stxrS1 = .ok false t1 ∧
      AArch64_ExclusiveMonitorsPass (stxrS2.regs.gpr[0]) 8 stxrS2 = .ok false t2 ∧
      dataVATraceV2 (eventDelta stxrS1 t1) = [] ∧
      dataVATraceV2 (eventDelta stxrS2 t2) = [] ∧
      (eventDelta stxrS1 t1).map eraseValue ≠ (eventDelta stxrS2 t2).map eraseValue ∧
      exclStoreObservedTrace (stxrS1.regs.gpr[0]) 8 ≠ exclStoreObservedTrace (stxrS2.regs.gpr[0]) 8 := by
  have hAlts1 : (translate stxrCfg1 stxrMemFn (accessOf stxrExAcc true) 0x1000#64).alts.all (fun a =>
      match a.outcome with | .ok _ _ _ _ => a.update.isNone | _ => false) = true := by rfl
  have hAlts2 : (translate stxrCfg2 stxrMemFn (accessOf stxrExAcc true) 0x40001000#64).alts.all (fun a =>
      match a.outcome with | .ok _ _ _ _ => a.update.isNone | _ => false) = true := by rfl
  obtain ⟨t1, hr1, hd1, hm1⟩ := exclPass_monitor_fail_one stxrS1 stxrMid1 0x1000#64 stxrCfg1 0
    stxrCreate1 stxrMid1_ev_eq memOf_stxrMid1 stxrScope1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hAlts1 (by rfl)
    (by decide) (by rfl) (by rfl)
  obtain ⟨t2, hr2, hd2, hm2⟩ := exclPass_monitor_fail_one stxrS2 stxrMid2 0x40001000#64 stxrCfg2 8
    stxrCreate2 stxrMid2_ev_eq memOf_stxrMid2 stxrScope2 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hAlts2 (by rfl)
    (by decide) (by rfl) (by rfl)
  refine ⟨t1, t2, lowEq_stxrS1_stxrS2, hr1, hr2, hd1, hd2, ?_, ?_⟩
  · intro heq
    have hm := congrArg memAccesses heq
    rw [memAccesses_eraseValue_stxr, memAccesses_eraseValue_stxr, hm1, hm2] at hm
    cases hm
  · change exclStoreObservedTrace 0x1000#64 8 ≠ exclStoreObservedTrace 0x40001000#64 8
    decide


end IsaWitness.Std.Leak
end
