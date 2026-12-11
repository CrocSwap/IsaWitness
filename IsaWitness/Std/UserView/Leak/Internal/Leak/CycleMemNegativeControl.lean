/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkTranslate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkTranslate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkNoExplicit
import all IsaWitness.Std.UserView.Leak.Internal.Leak
public import IsaWitness.Std.Arch.Translate.Internal.L2.TopAddr

public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemNegativeControl`: Refutation of unguarded `MemCallPairSound`

Proves that the original unguarded `MemCallPairSound` (which required only equal `dataVATrace` on
the call's event delta, without requiring public-parameter agreement `CallPublicEq c1 c2`) is
**false** even given `WalkLeakDetermined Release`:

Two `Mem.Call.setExclusive` calls at distinct 48-bit VAs (`0#64` vs `0x8000000000#64`) run from
the same EL0/AArch64/EL2&0 state `negState` with empty `dataVATrace`s (`[] = []`, because
`AArch64_SetExclusiveMonitors` performs only a stage-1 walk and no explicit memory access), yet
their level-0 walk descriptors lie at distinct PAs (`0` vs `8`), so their erased event deltas
differ (`memAccesses = [(false, 0, 8)] ≠ [(false, 8, 8)]`).
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- Verbatim copy of the original unguarded `MemCallPairSound` (without `CallPublicEq`). -/
def UnguardedMemCallPairSound (Release : State → Prop) : Prop :=
  WalkLeakDetermined Release →
  ∀ {α : Type} (c1 c2 : Mem.Call α) (D : Nat → Prop) (s1 s2 t1 t2 : State) (v1 v2 : α),
    LowEq D s1 s2 →
    c1.run s1 = .ok v1 t1 →
    c2.run s2 = .ok v2 t2 →
    (∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) →
    dataVATrace (eventDelta s1 t1) = dataVATrace (eventDelta s2 t2) →
    EventsPrefix s1 t1 ∧ EventsPrefix s2 t2 ∧
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2

private theorem memAccesses_eraseValue (L : List Event) :
    memAccesses (L.map eraseValue) = memAccesses L := by
  simp only [memAccesses, List.filterMap_map]
  congr 1; funext e; cases e <;> rfl

private theorem memAccesses_read_pa {L : List Event} {pa n : Nat} {va : Option Nat}
    {ak : Access_kind arm_acc_type} {tag : Bool}
    (hmem : Event.memRead pa n va ak tag ∈ L) :
    (false, pa, n) ∈ memAccesses L := by
  unfold memAccesses
  exact List.mem_filterMap.mpr ⟨_, hmem, rfl⟩

private noncomputable def negState : State :=
  let s : State := default
  let r := s.regs
  { s with
    mem := (List.range 16).foldl (fun m a => m.insert a 0#8) s.mem
    regs := { r with
      PSTATE := { r.PSTATE with EL := 0#2, nRW := 0#1 }
      FeatureImpl := Vector.ofFn (fun i =>
        i.val == (num_of_Feature .FEAT_AA64EL0).toNat ||
        i.val == (num_of_Feature .FEAT_AA64EL1).toNat ||
        i.val == (num_of_Feature .FEAT_AA64EL2).toNat ||
        i.val == (num_of_Feature .FEAT_AA64EL3).toNat ||
        i.val == (num_of_Feature .FEAT_VHE).toNat)
      bank_BitVec_64 := RegMap.set (RegMap.set (RegMap.set (RegMap.set
        (RegMap.set r.bank_BitVec_64 .SCTLR_EL2 1#64)
        .TCR_EL2 16#64) .SCR_EL3 0x401#64)
        .HCR_EL2 ((1#64 <<< 27) ||| (1#64 <<< 34)))
        .MAIR_EL2 0xffffffffffffffff#64
      bank_Bool := (r.bank_Bool.set .__tlb_enabled false).set .SPESampleInFlight false
      bank_Int := r.bank_Int.set .__supported_pa_size 48 } }

private noncomputable def negState1 : State :=
  { negState with regs := Register.__ExclusiveMonitorSet.set true negState.regs }

private noncomputable def negExAcc : AccessDescriptor :=
  match CreateAccDescExLDST .MemOp_LOAD false false negState1 with
  | .ok a _ => a
  | .error _ _ => default

private noncomputable def negState2 : State :=
  match CreateAccDescExLDST .MemOp_LOAD false false negState1 with
  | .ok _ u => u
  | .error _ u => u

private theorem negState1_createEx_eq :
    CreateAccDescExLDST .MemOp_LOAD false false negState1 = .ok negExAcc negState2 := by
  cases h : CreateAccDescExLDST .MemOp_LOAD false false negState1 with
  | error e u =>
    have hok : (match CreateAccDescExLDST .MemOp_LOAD false false negState1 with
      | .ok _ _ => true | .error _ _ => false) = true := by rfl
    rw [h] at hok; cases hok
  | ok a u =>
    have ha : negExAcc = a := by unfold negExAcc; rw [h]
    have hu : negState2 = u := by unfold negState2; rw [h]
    rw [ha, hu]

private theorem negState2_ev : negState2.events = negState.events := by rfl
private theorem negState2_mem_eq : negState2.mem = negState.mem := by rfl

private abbrev ins0 (m : Std.ExtHashMap Nat (BitVec 8)) (a : Nat) : Std.ExtHashMap Nat (BitVec 8) :=
  m.insert a 0#8

private theorem fold_getD (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8))
    (hm : ∀ a, m.getD a 0#8 = 0#8) (a : Nat) :
    (l.foldl ins0 m).getD a 0#8 = 0#8 := by
  induction l generalizing m with
  | nil => exact hm a
  | cons x xs ih =>
    refine ih _ fun b => ?_
    simp only [ins0, Std.ExtHashMap.getD_insert]
    split
    · rfl
    · exact hm b

private theorem fold_some (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) (a : Nat)
    (hm : (m[a]?).isSome) : ((l.foldl ins0 m)[a]?).isSome := by
  induction l generalizing m with
  | nil => exact hm
  | cons x xs ih =>
    refine ih _ ?_
    simp only [ins0, Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · exact hm

private theorem fold_mem (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) (a : Nat) (h : a ∈ l) :
    ((l.foldl ins0 m)[a]?).isSome := by
  induction l generalizing m with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · refine fold_some xs _ _ ?_
      simp only [ins0, Std.ExtHashMap.getElem?_insert, beq_self_eq_true, ite_true]; rfl
    · exact ih _ h

private theorem memOf_negState2 : memOf negState2 = fun _ => 0#8 := by
  funext a
  show negState2.mem.getD a 0#8 = 0#8
  rw [negState2_mem_eq]
  change ((List.range 16).foldl ins0 (default : State).mem).getD a 0#8 = 0#8
  refine fold_getD _ _ (fun b => ?_) a
  show (∅ : Std.ExtHashMap Nat (BitVec 8)).getD b 0#8 = 0#8
  simp

private theorem negState2_mem_some (a : Nat) (ha : a < 16) : (negState2.mem.get? a).isSome := by
  rw [negState2_mem_eq]
  show ((List.range 16).foldl ins0 (default : State).mem)[a]?.isSome
  exact fold_mem (List.range 16) _ a (List.mem_range.mpr ha)

private theorem lowEq_refl (s : State) : LowEq (fun _ => False) s s := by
  refine ⟨(userContentOf_self s.regs).symm, fun _ _ => rfl, ?_⟩
  cases s; rfl

private theorem someCfg0 : (cfgAt negState2 0#64).isSome = true := by rfl
private theorem someCfg1 : (cfgAt negState2 0x8000000000#64).isSome = true := by rfl

private noncomputable def negCfg0 : Cfg := (cfgAt negState2 0#64).get someCfg0
private noncomputable def negCfg1 : Cfg := (cfgAt negState2 0x8000000000#64).get someCfg1

private theorem negScope0 : InScope negState2 0#64 negExAcc negCfg0 where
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
    rw [memOf_negState2]
    have hreads : (translate negCfg0 (fun _ => 0#8) (accessOf negExAcc true) 0#64).reads = [0] := by rfl
    rw [hreads]
    intro a ha i hi
    rw [List.mem_singleton] at ha
    subst ha
    refine ⟨negState2_mem_some (0 + i) (by omega), ?_, ?_⟩
    · have h0 : (0 + i) >>> 16 = 0 := by omega
      rw [h0]; decide
    · have h0 : (0 + i) >>> 16 = 0 := by omega
      rw [h0]; decide

private theorem negScope1 : InScope negState2 0x8000000000#64 negExAcc negCfg1 where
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
    rw [memOf_negState2]
    have hreads : (translate negCfg1 (fun _ => 0#8) (accessOf negExAcc true) 0x8000000000#64).reads = [8] := by rfl
    rw [hreads]
    intro a ha i hi
    rw [List.mem_singleton] at ha
    subst ha
    refine ⟨negState2_mem_some (8 + i) (by omega), ?_, ?_⟩
    · have h0 : (8 + i) >>> 16 = 0 := by omega
      rw [h0]; decide
    · have h0 : (8 + i) >>> 16 = 0 := by omega
      rw [h0]; decide

private theorem negAlts0 :
    ∀ alt ∈ (translate negCfg0 (fun _ => 0#8) (accessOf negExAcc true) 0#64).alts,
      accessesOf (translate negCfg0 (fun _ => 0#8) (accessOf negExAcc true) 0#64) alt.update = [(false, 0, 8)] := by
  rintro alt halt
  have h1 : (translate negCfg0 (fun _ => 0#8) (accessOf negExAcc true) 0#64).alts =
      [{ outcome := .fault .translation 0, update := none }] := by rfl
  rw [h1, List.mem_singleton] at halt
  subst halt
  rfl

private theorem negAlts1 :
    ∀ alt ∈ (translate negCfg1 (fun _ => 0#8) (accessOf negExAcc true) 0x8000000000#64).alts,
      accessesOf (translate negCfg1 (fun _ => 0#8) (accessOf negExAcc true) 0x8000000000#64) alt.update = [(false, 8, 8)] := by
  rintro alt halt
  have h1 : (translate negCfg1 (fun _ => 0#8) (accessOf negExAcc true) 0x8000000000#64).alts =
      [{ outcome := .fault .translation 0, update := none }] := by rfl
  rw [h1, List.mem_singleton] at halt
  subst halt
  rfl

private theorem setExclusive_negState (va : BitVec 64) (expectedPA : Nat)
    (haligned : IsAligned__1 va 8 = true)
    (hnotGic : expectedPA >>> 16 ≠ GIC_BASE.toNat)
    (cfg : Cfg) (hInScope : InScope negState2 va negExAcc cfg)
    (hAlts : ∀ alt ∈ (translate cfg (fun _ => 0#8) (accessOf negExAcc true) va).alts,
      accessesOf (translate cfg (fun _ => 0#8) (accessOf negExAcc true) va) alt.update = [(false, expectedPA, 8)]) :
    ∃ u, (Mem.Call.setExclusive va 8).run negState = .ok () u ∧
      memAccesses (eventDelta negState u) = [(false, expectedPA, 8)] ∧
      dataVATrace (eventDelta negState u) = [] := by
  have hruns := Translate.Proof.translateAddress_with_fault_fields hInScope hInScope.kind true 8
  obtain ⟨ad, u, htr, alt, halt, evs, _, hupd, hacc, _⟩ := hruns
  rw [memOf_negState2] at halt hacc
  have hacc_val : memAccesses evs = [(false, expectedPA, 8)] := by
    rw [hacc]; exact hAlts alt halt
  have hne := translateAddress_nonGicNonExplicit va negExAcc true 8 hInScope.el0 negState2 u ad
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) htr
  have hlb_ev : (Proof.leafBase negExAcc (translate cfg (memOf negState2) (accessOf negExAcc true) va) negState2).events = negState2.events := by
    unfold Proof.leafBase; split <;> rfl
  have hupd_ev : u.events.toList = negState2.events.toList ++ evs := by
    have h1 := hupd.2.2.1
    rw [hlb_ev] at h1
    exact h1
  have hev_s2 : eventDelta negState2 u = evs := eventDelta_of_append hupd_ev
  have hdata_nil : dataVATrace (eventDelta negState2 u) = [] := by
    refine (nonGicNonExplicit_to_dataVATrace_nil hne.2 ?_).2
    intro e hmem pa n va' ak tag heq
    subst heq
    have hma := memAccesses_read_pa hmem
    rw [hev_s2, hacc_val, List.mem_singleton] at hma
    injection hma with _ hpa
    injection hpa with hpa _
    rw [hpa]; exact hnotGic
  refine ⟨u, ?_, ?_, ?_⟩
  · show AArch64_SetExclusiveMonitors va 8 negState = .ok () u
    unfold AArch64_SetExclusiveMonitors
    have hwr : (writeReg Register.__ExclusiveMonitorSet true : SailM Unit) negState = .ok () negState1 := rfl
    simp only [Bind.bind, EStateM.bind, hwr, negState1_createEx_eq, haligned, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Pure.pure, EStateM.pure, htr]
  · have hev_eq : eventDelta negState u = evs := by
      have : u.events.toList = negState.events.toList ++ evs := by
        rw [hupd_ev, negState2_ev]
      exact eventDelta_of_append this
    rw [hev_eq]; exact hacc_val
  · have : eventDelta negState u = eventDelta negState2 u := by
      simp [eventDelta, negState2_ev]
    rw [this]; exact hdata_nil

/-- **Negative control**: the unguarded `MemCallPairSound` (without `CallPublicEq`) is **false**
even given `WalkLeakDetermined Release`. -/
theorem unguardedMemCallPairSound_false (Release : State → Prop)
    (hWalk : WalkLeakDetermined Release) :
    ¬ UnguardedMemCallPairSound Release := by
  intro hSound
  obtain ⟨u1, hrun1, hacc1, hdata1⟩ :=
    setExclusive_negState 0#64 0 (by rfl) (by decide) negCfg0 negScope0 negAlts0
  obtain ⟨u2, hrun2, hacc2, hdata2⟩ :=
    setExclusive_negState 0x8000000000#64 8 (by rfl) (by decide) negCfg1 negScope1 negAlts1
  have hpair := hSound hWalk (Mem.Call.setExclusive 0#64 8) (Mem.Call.setExclusive 0x8000000000#64 8)
    (fun _ => False) negState negState u1 u2 () () (lowEq_refl negState)
    hrun1 hrun2 (fun _ _ => False.elim) (hdata1.trans hdata2.symm)
  have hma := congrArg memAccesses hpair.2.2.1
  rw [memAccesses_eraseValue, memAccesses_eraseValue, hacc1, hacc2] at hma
  cases hma


end IsaWitness.Std.Leak
end
