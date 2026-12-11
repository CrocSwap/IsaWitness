/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
public import IsaWitness.Std.Arch.Memory.Internal.StoreProof
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkTranslate

public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleAsimdExplicitControl`: Before/after control for ASIMD `isExplicitV2`

Demonstrates both sides of the layered ASIMD explicit-access correction:
1. Under the legacy `Leak.isExplicit` (matching only `.AK_explicit _`), an 8-byte ASIMD store
   (`AArch64_MemSingle_set__1` with `CreateAccDescASIMD`, as issued by `STR Q0, [X0]` / `STR D0, [X0]`)
   from `LowEq (fun _ => False) s1 s2` differing only in `X0` (`0x1000` vs `0x1010`) succeeds at EL0
   with `TLB off`, `RME off`, equal PC, and `Leak.dataVATrace` drops the ASIMD write, yet emits
   distinct erased event deltas (`memAccesses` writes to `0x1000` vs `0x1010`).
2. Under `isExplicitV2` (including `.AK_arch (.SAcc_ASIMD _)`), `dataVATraceV2` records ASIMD
   reads and writes, rejecting the differing-`X0` pair (`0x1000` vs `0x1010`), and
   `nonDataReadBytesV2` excludes ASIMD explicit reads.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def asimdDescBytes : List (Nat × BitVec 8) :=
  [(0, 0x41#8), (1, 0x04#8), (2, 0#8), (3, 0#8), (4, 0#8), (5, 0#8), (6, 0#8), (7, 0#8)]

noncomputable def mkAsimdControlState (x0 : BitVec 64) : State :=
  let s : State := default
  let r := s.regs
  { s with
    mem := asimdDescBytes.foldl (fun m p => m.insert p.1 p.2) s.mem
    regs := { r with
      gpr := r.gpr.set 0 x0
      PSTATE := { r.PSTATE with EL := 0#2, nRW := 0#1, BTYPE := 0#2 }
      FeatureImpl := Vector.ofFn (fun i =>
        i.val == (num_of_Feature .FEAT_AA64EL0).toNat ||
        i.val == (num_of_Feature .FEAT_AA64EL1).toNat ||
        i.val == (num_of_Feature .FEAT_AA64EL2).toNat ||
        i.val == (num_of_Feature .FEAT_AA64EL3).toNat ||
        i.val == (num_of_Feature .FEAT_VHE).toNat ||
        i.val == (num_of_Feature .FEAT_LSE2).toNat)
      bank_BitVec_64 :=
        RegMap.set (RegMap.set (RegMap.set (RegMap.set (RegMap.set
          r.bank_BitVec_64 .SCTLR_EL2 1#64)
          .TCR_EL2 25#64)
          .SCR_EL3 0x401#64)
          .HCR_EL2 ((1#64 <<< 27) ||| (1#64 <<< 34)))
          .MAIR_EL2 0xffffffffffffffff#64
      bank_Bool := (r.bank_Bool.set .__tlb_enabled false).set .SPESampleInFlight false
      bank_Int := r.bank_Int.set .__supported_pa_size 48 } }

noncomputable def asimdS1 : State := mkAsimdControlState 0x1000#64
noncomputable def asimdS2 : State := mkAsimdControlState 0x1010#64

noncomputable def asimdCtrlAcc : AccessDescriptor :=
  match CreateAccDescASIMD .MemOp_STORE false false asimdS1 with
  | .ok a _ => a
  | .error _ _ => default

private theorem asimdSomeCfg1 : (cfgAt asimdS1 0x1000#64).isSome = true := by rfl
private theorem asimdSomeCfg2 : (cfgAt asimdS2 0x1010#64).isSome = true := by rfl
private noncomputable def asimdCfg1 : Cfg := (cfgAt asimdS1 0x1000#64).get asimdSomeCfg1
private noncomputable def asimdCfg2 : Cfg := (cfgAt asimdS2 0x1010#64).get asimdSomeCfg2

private def asimdMemFn : Nat → BitVec 8 :=
  fun a => if a = 0 then 0x41#8 else if a = 1 then 0x04#8 else 0#8

private theorem memOf_asimdS1 : memOf asimdS1 = asimdMemFn := by
  funext a
  show (asimdDescBytes.foldl (fun m p => m.insert p.1 p.2) (default : State).mem).getD a 0#8 = asimdMemFn a
  simp only [asimdDescBytes, List.foldl_cons, List.foldl_nil, Std.ExtHashMap.getD_insert, asimdMemFn]
  by_cases h7 : 7 = a; · subst h7; rfl
  simp only [beq_iff_eq, h7, ↓reduceIte]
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
  simp only [ha0, ha1, ↓reduceIte]
  show (∅ : Std.ExtHashMap Nat (BitVec 8)).getD a 0#8 = 0#8
  simp

private theorem memOf_asimdS2 : memOf asimdS2 = asimdMemFn := memOf_asimdS1

private theorem asimdS1_mem_some (a : Nat) (ha : a < 8) : (asimdS1.mem.get? a).isSome := by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [asimdS1, mkAsimdControlState, asimdDescBytes, Std.ExtHashMap.get?_eq_getElem?]

private theorem storeAcc_asimdCtrl : StoreAcc asimdCtrlAcc where
  gpr := Or.inr (by rfl)
  write := by rfl
  read := by rfl
  plain := ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

private theorem asimdScope1 : InScope asimdS1 0x1000#64 asimdCtrlAcc asimdCfg1 where
  cfg := by rfl
  el0 := by rfl
  nonsecure := by rfl
  kind := Or.inr (Or.inr (by rfl))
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
    rw [memOf_asimdS1]
    have hreads : (translate asimdCfg1 asimdMemFn (accessOf asimdCtrlAcc true) 0x1000#64).reads = [0] := by rfl
    rw [hreads]
    intro a ha i hi
    rw [List.mem_singleton] at ha; subst ha
    refine ⟨asimdS1_mem_some (0 + i) (by omega), ?_, ?_⟩
    · have : (0 + i) >>> 16 = 0 := by omega
      rw [this]; decide
    · have : (0 + i) >>> 16 = 0 := by omega
      rw [this]; decide

private theorem asimdScope2 : InScope asimdS2 0x1010#64 asimdCtrlAcc asimdCfg2 where
  cfg := by rfl
  el0 := by rfl
  nonsecure := by rfl
  kind := Or.inr (Or.inr (by rfl))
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
    rw [memOf_asimdS2]
    have hreads : (translate asimdCfg2 asimdMemFn (accessOf asimdCtrlAcc true) 0x1010#64).reads = [0] := by rfl
    rw [hreads]
    intro a ha i hi
    rw [List.mem_singleton] at ha; subst ha
    refine ⟨asimdS1_mem_some (0 + i) (by omega), ?_, ?_⟩
    · have : (0 + i) >>> 16 = 0 := by omega
      rw [this]; decide
    · have : (0 + i) >>> 16 = 0 := by omega
      rw [this]; decide

private theorem lowEq_asimdS1_asimdS2 : LowEq (fun _ => False) asimdS1 asimdS2 := by
  refine ⟨?_, fun _ _ => rfl, rfl⟩
  have hself := (userContentOf_self asimdS2.regs).symm
  have hsame : userContentOf asimdS1.regs asimdS2.regs = userContentOf asimdS2.regs asimdS2.regs := by
    unfold userContentOf asimdS1 asimdS2 mkAsimdControlState
    rfl
  exact hself.trans hsame.symm

private theorem asimdAlts1_check :
    (translate asimdCfg1 asimdMemFn (accessOf asimdCtrlAcc true) 0x1000#64).alts.all (fun alt =>
      match alt.outcome with
      | .ok pa _ _ _ => (List.range 8).all (fun i => !isMMIO (pa + i)) && (pa + 8 < 2 ^ 56)
      | _ => false) = true := by rfl

private theorem asimdAlts2_check :
    (translate asimdCfg2 asimdMemFn (accessOf asimdCtrlAcc true) 0x1010#64).alts.all (fun alt =>
      match alt.outcome with
      | .ok pa _ _ _ => (List.range 8).all (fun i => !isMMIO (pa + i)) && (pa + 8 < 2 ^ 56)
      | _ => false) = true := by rfl

private theorem asimdHall_of_all {alts : List Alt}
    (h : alts.all (fun alt =>
      match alt.outcome with
      | .ok pa _ _ _ => (List.range 8).all (fun i => !isMMIO (pa + i)) && (pa + 8 < 2 ^ 56)
      | _ => false) = true) :
    ∀ alt ∈ alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧
      (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 := by
  intro alt halt
  have h1 := List.all_eq_true.mp h alt halt
  cases ho : alt.outcome with
  | fault f => rw [ho] at h1; cases h1
  | ok pa a g p =>
    rw [ho] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h1
    refine ⟨pa, a, g, p, rfl, fun i hi => h1.1 i (List.mem_range.mpr hi), Nat.le_of_lt h1.2⟩

private theorem asimdAlts1_pa :
    (translate asimdCfg1 asimdMemFn (accessOf asimdCtrlAcc true) 0x1000#64).alts.all (fun alt =>
      match alt.outcome with | .ok pa _ _ _ => pa == 0x1000 && alt.update.isNone | _ => false) = true := by rfl

private theorem asimdAlts2_pa :
    (translate asimdCfg2 asimdMemFn (accessOf asimdCtrlAcc true) 0x1010#64).alts.all (fun alt =>
      match alt.outcome with | .ok pa _ _ _ => pa == 0x1010 && alt.update.isNone | _ => false) = true := by rfl

private theorem memAccesses_eraseValue_ctrl (L : List Event) :
    memAccesses (L.map eraseValue) = memAccesses L := by
  simp only [memAccesses, List.filterMap_map]
  congr 1; funext e; cases e <;> rfl

/-- Before V2: legacy `Leak.isExplicit` returns `false` on ASIMD accesses. -/
theorem asimd_legacy_isExplicit_false :
    isExplicit (AccessDescriptor_to_Access_kind asimdCtrlAcc) = false := by
  rfl

/-- Before V2: legacy `Leak.dataVATrace` drops ASIMD writes completely. -/
theorem asimd_legacy_dataVATrace_nil (pa n : Nat) (va : Option Nat)
    (v : Option (BitVec (8 * n))) (tag : Bool) :
    dataVATrace [.memWrite pa n va (AccessDescriptor_to_Access_kind asimdCtrlAcc) v tag] = [] := by
  rfl

/-- After V2: `isExplicitV2` classifies ASIMD accesses as explicit. -/
theorem asimd_isExplicitV2_true :
    isExplicitV2 (AccessDescriptor_to_Access_kind asimdCtrlAcc) = true := by
  rfl

/-- After V2: `dataVATraceV2` records ASIMD writes. -/
theorem asimd_dataVATraceV2_write (pa n : Nat) (va : Option Nat)
    (v : Option (BitVec (8 * n))) (tag : Bool) :
    dataVATraceV2 [.memWrite pa n va (AccessDescriptor_to_Access_kind asimdCtrlAcc) v tag] =
      [(va, n, true)] := by
  rfl

/-- After V2: `dataVATraceV2` records ASIMD reads and `nonDataReadBytesV2` excludes them. -/
theorem asimd_dataVATraceV2_read (pa n : Nat) (va : Option Nat) (tag : Bool) :
    dataVATraceV2 [.memRead pa n va (AccessDescriptor_to_Access_kind asimdCtrlAcc) tag] =
      [(va, n, false)] ∧
    nonDataReadBytesV2 [.memRead pa n va (AccessDescriptor_to_Access_kind asimdCtrlAcc) tag] = [] := by
  exact ⟨rfl, rfl⟩

/-- After V2: differing-VA ASIMD writes produce distinct `dataVATraceV2` entries, rejecting the
differing-`X0` pair (`0x1000` vs `0x1010`) that legacy `Leak.isExplicit` admitted. -/
theorem asimd_dataVATraceV2_rejects_diff_va :
    dataVATraceV2 [.memWrite 0x1000 8 (some 0x1000) (AccessDescriptor_to_Access_kind asimdCtrlAcc) (some 0#64) false] ≠
    dataVATraceV2 [.memWrite 0x1010 8 (some 0x1010) (AccessDescriptor_to_Access_kind asimdCtrlAcc) (some 0#64) false] := by
  decide

/-- Concrete paired-execution control for ASIMD `isExplicitV2`. -/
theorem asimd_store_control_pair :
    ∃ (t1 t2 : State),
      asimdS1.regs.PSTATE.EL = EL0 ∧
      Register.__tlb_enabled.get asimdS1.regs = false ∧
      featureAt asimdS1.regs .FEAT_RME = false ∧
      LowEq (fun _ => False) asimdS1 asimdS2 ∧
      AArch64_MemSingle_set__1 (asimdS1.regs.gpr[0]) 8 asimdCtrlAcc true false 0#64 asimdS1 = .ok () t1 ∧
      AArch64_MemSingle_set__1 (asimdS2.regs.gpr[0]) 8 asimdCtrlAcc true false 0#64 asimdS2 = .ok () t2 ∧
      (∀ pa ∈ nonDataReadBytesV2 (eventDelta asimdS1 t1), ¬ False) ∧
      t1.regs._PC = t2.regs._PC ∧
      (eventDelta asimdS1 t1).map eraseValue ≠ (eventDelta asimdS2 t2).map eraseValue := by
  have hr1 := storeSingle_run (s := asimdS1) (va := 0x1000#64) (acc := asimdCtrlAcc) (c := asimdCfg1) (n := 8)
    true 0#64 asimdScope1 storeAcc_asimdCtrl (by rfl) (by rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (by unfold inQuantity16; rfl) (by rw [memOf_asimdS1]; exact asimdHall_of_all asimdAlts1_check)
  have hr2 := storeSingle_run (s := asimdS2) (va := 0x1010#64) (acc := asimdCtrlAcc) (c := asimdCfg2) (n := 8)
    true 0#64 asimdScope2 storeAcc_asimdCtrl (by rfl) (by rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (by unfold inQuantity16; rfl) (by rw [memOf_asimdS2]; exact asimdHall_of_all asimdAlts2_check)
  rcases hr1 with ⟨⟨⟩, t1, hrun1, hpost1⟩
  rcases hr2 with ⟨⟨⟩, t2, hrun2, hpost2⟩
  refine ⟨t1, t2, rfl, rfl, rfl, lowEq_asimdS1_asimdS2, hrun1, hrun2, fun _ _ => False.elim, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, hregs1, _⟩ := hpost1
    obtain ⟨_, _, _, _, _, _, _, hregs2, _⟩ := hpost2
    rw [hregs1, hregs2]; rfl
  · intro heq
    have hm := congrArg memAccesses heq
    rw [memAccesses_eraseValue_ctrl, memAccesses_eraseValue_ctrl] at hm
    obtain ⟨alt1, halt1, pa1, a1, g1, p1, ho1, _, _, hacc1, _, _, _, _⟩ := hpost1
    obtain ⟨alt2, halt2, pa2, a2, g2, p2, ho2, _, _, hacc2, _, _, _, _⟩ := hpost2
    rw [memOf_asimdS1] at halt1 hacc1
    rw [memOf_asimdS2] at halt2 hacc2
    have hp1 : pa1 = 0x1000 ∧ alt1.update = none := by
      have h := List.all_eq_true.mp asimdAlts1_pa alt1 halt1
      rw [ho1] at h; simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h; exact h
    have hp2 : pa2 = 0x1010 ∧ alt2.update = none := by
      have h := List.all_eq_true.mp asimdAlts2_pa alt2 halt2
      rw [ho2] at h; simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h; exact h
    have hacc_r1 : accessesOf (translate asimdCfg1 asimdMemFn (accessOf asimdCtrlAcc true) 0x1000#64) none = [(false, 0, 8)] := by rfl
    have hacc_r2 : accessesOf (translate asimdCfg2 asimdMemFn (accessOf asimdCtrlAcc true) 0x1010#64) none = [(false, 0, 8)] := by rfl
    have hd1 : eventDelta asimdS1 t1 = t1.events.toList.drop asimdS1.events.size := by
      simp only [eventDelta, Array.toList_extract, List.extract]
      exact List.take_of_length_le (by simp [Array.length_toList])
    have hd2 : eventDelta asimdS2 t2 = t2.events.toList.drop asimdS2.events.size := by
      simp only [eventDelta, Array.toList_extract, List.extract]
      exact List.take_of_length_le (by simp [Array.length_toList])
    rw [hd1, hd2] at hm
    rw [hp1.1, hp1.2, hacc_r1] at hacc1
    rw [hp2.1, hp2.2, hacc_r2] at hacc2
    rcases hacc1 with hacc1 | hacc1 <;> rcases hacc2 with hacc2 | hacc2 <;>
      (rw [hacc1, hacc2] at hm; cases hm)


end IsaWitness.Std.Leak
end
