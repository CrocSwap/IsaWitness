/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.Atomic
import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Ordered

@[expose] public section

/-!
# LOAD/STORE kit: LSE Atomics (`CAS*`, `LDADD*`..`LDUMIN*`, `SWP*`)

Provides:
* `casSingleProg` / `casSingle_run`: single-register compare-and-swap (`CAS`, `CASB`, `CASH`, all
acq/rel variants).
* `atomicLdProg` / `atomicLd_run`: atomic load/store arithmetic & logical (`LDADD*`, `LDCLR*`,
`LDEOR*`, `LDSET*`,
  `LDSMAX*`, `LDSMIN*`, `LDUMAX*`, `LDUMIN*`, plus `ST*` when `Rt = 31`).
* `swpSingleProg` / `swpSingle_run`: atomic swap (`SWP`, `SWPB`, `SWPH`, all acq/rel variants).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

/-- Helper for `let v ← castWidth <$> __UNKNOWN_bits dsz; m v`. -/
theorem unknownBits_run (dsz : Nat) (m : BitVec dsz → SailM Unit) (k : BitVec dsz → Prog) (s :
    State)
    (hk : ∀ (v : BitVec dsz) (s' : State), m v s' = (k v).run s') :
    (((Sail.BitVec.castWidth <$> __UNKNOWN_bits dsz) >>= m) : SailM Unit) s =
      (Prog.choose 6 (.bits dsz) k).run s := by
  simp only [__UNKNOWN_bits, bind_map_left, bind_assoc, Prog.run_choose, Undef.run]
  rw [bind_okS (occLabel_run 6 s)]
  show EStateM.bind _ _ _ = _
  have hnat : Sail.Int.toNatChecked (dsz : Int) = dsz := by simp [Sail.Int.toNatChecked]
  simp only [EStateM.bind, Functor.map, EStateM.map]
  revert hnat; generalize Sail.Int.toNatChecked (dsz : Int) = n; intro hnat; subst hnat
  cases h : undefined_bitvector_at (nextLabel 6 s) n (bumpState 6 s) with
  | ok v s' =>
    simp only [Sail.BitVec.castWidth_eq]
    exact hk v s'
  | error e s' => rfl

/-- Helper for `let v ← castWidth <$> X_read r dsz; m v`. -/
theorem xReadBits_run (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (R : BitVec 5) (m : BitVec dsz → SailM Unit) (k : BitVec dsz → Prog) (s : State)
    (hk : m (storeData dsz R s.regs) s = (k (storeData dsz R s.regs)).run s) :
    (((Sail.BitVec.castWidth <$> X_read R.toNat dsz) >>= m) : SailM Unit) s =
      (Prog.peek (storeData dsz R) k).run s := by
  have hR := R.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> (
    simp only [bind_map_left, Prog.run_peek]
    first
      | refine (bind_okS (IsaWitness.Std.Regs.x_read8_total_spec _ _ hR)).trans ?_
      | refine (bind_okS (IsaWitness.Std.Regs.x_read16_total_spec _ _ hR)).trans ?_
      | refine (bind_okS (IsaWitness.Std.Regs.x_read32_total_spec _ _ hR)).trans ?_
      | refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec _ _ hR)).trans ?_
    simpa (config := { decide := true }) only [storeData, ↓reduceIte, Sail.BitVec.castWidth_eq]
        using hk)

theorem casSingle_run (acquire release : Bool) (dsz regsize : Nat)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤
        regsize)
    (Rn Rs Rt : BitVec 5) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_atomicops_cas_single acquire dsz Rn.toNat regsize release Rs.toNat
        Rt.toNat
      (Rn.toNat != 31) s =
      (casSingleProg acquire release dsz regsize Rn Rs Rt).run s := by
  unfold execute_aarch64_instrs_memory_atomicops_cas_single casSingleProg
  simp only [Prog.run_bump, accAtomicOpProg, accDescProg_run, bind_assoc]
  refine (bind_dead _ _ s (bumpState 4027 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hm1 : MemReady (bumpState 4027 s) := memReady_of_regs_eq (s := s) rfl hm
  refine (bind_okS (createAccDescAtomicOp_run .MemAtomicOp_CAS acquire release (Rn.toNat != 31) _
    hm1.el0 hm1.noAArch32Above hm1.aa64el0 hm1.securityEncoding hm1.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4027 s).regs) (bumpState 769 (bumpState 4027
      s))) :=
    memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm
  refine xReadBits_run dsz hd Rs _ _ _ ?_
  refine xReadBits_run dsz hd Rt _ _ _ ?_
  refine baseProg_run Rn _ _ _ hmt fun addr t' _ => ?_
  have hRs := Rs.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> (try omega) <;> (
    simp only [bind_assoc, Prog.run_call, Call.run, Mem.Call.run]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind]
    split
    · rename_i v s' hres
      simp (config := { decide := true }) only [hres, setX, Prog.run_setRegs, loadVal, ↓reduceIte,
        Bool.false_eq_true, reduceCtorEq]
      refine (bind_okS (s' := s') (a := ()) ?_).trans ?_
      · simp (config := { decide := true }) [ArmFull.assert, PreSail.assert, pure, EStateM.pure]
      show EStateM.bind _ _ _ = _
      simp only [EStateM.bind]
      first
        | rw [IsaWitness.Std.Regs.x_write64_total_spec _ _ _ hRs]
        | rw [IsaWitness.Std.Regs.x_write32_total_spec _ _ _ hRs]
      simp only []
      rw [speExtendedTail_run]
      congr 1
      split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte]
          <;> rfl
    · rename_i e s' hres
      simp only [hres])

theorem atomicLd_run (acquire release isLoad : Bool) (op : MemAtomicOp) (dsz regsize : Nat)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤
        regsize)
    (Rn Rs Rt : BitVec 5) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_atomicops_ld acquire dsz isLoad Rn.toNat op regsize release
        Rs.toNat Rt.toNat
      (Rn.toNat != 31) s =
      (atomicLdProg acquire release isLoad op dsz regsize Rn Rs Rt).run s := by
  unfold execute_aarch64_instrs_memory_atomicops_ld atomicLdProg
  simp only [Prog.run_bump, accAtomicOpProg, accDescProg_run, bind_assoc]
  refine (bind_dead _ _ s (bumpState 4367 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hm1 : MemReady (bumpState 4367 s) := memReady_of_regs_eq (s := s) rfl hm
  refine (bind_okS (createAccDescAtomicOp_run op acquire release (Rn.toNat != 31) _
    hm1.el0 hm1.noAArch32Above hm1.aa64el0 hm1.securityEncoding hm1.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4367 s).regs) (bumpState 769 (bumpState 4367
      s))) :=
    memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm
  refine xReadBits_run dsz hd Rs _ _ _ ?_
  refine baseProg_run Rn _ _ _ hmt fun addr t' _ => ?_
  refine unknownBits_run dsz _ _ t' fun cmpVal t'' => ?_
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> (try omega) <;> (
    simp only [bind_assoc, Prog.run_call, Call.run, Mem.Call.run]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind]
    split
    · rename_i v s' hres
      simp only [hres]
      by_cases h31 : Rt.toNat = 31
      · simp (config := { decide := true }) only [h31, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, pure_bind]
        exact speExtendedTail_run (atomicArBit acquire release) 0#1 1#1 isLoad s'
      · have hne : (Rt.toNat != 31) = true := by simp [h31]
        simp (config := { decide := true }) only [hne, ↓reduceIte, setX, Prog.run_setRegs, loadVal,
          Bool.false_eq_true, reduceCtorEq]
        refine (bind_okS (s' := s') (a := ()) ?_).trans ?_
        · simp (config := { decide := true }) [ArmFull.assert, PreSail.assert, pure, EStateM.pure]
        show EStateM.bind _ _ _ = _
        simp only [EStateM.bind]
        first
          | rw [IsaWitness.Std.Regs.x_write64_total_spec _ _ _ hRt]
          | rw [IsaWitness.Std.Regs.x_write32_total_spec _ _ _ hRt]
        simp only []
        rw [speExtendedTail_run]
        congr 1
        simp (config := { decide := true }) only [writeX64, h31, ↓reduceIte]
    · rename_i e s' hres
      simp only [hres])

theorem swpSingle_run (acquire release : Bool) (dsz regsize : Nat)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤
        regsize)
    (Rn Rs Rt : BitVec 5) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_atomicops_swp acquire dsz Rn.toNat regsize release Rs.toNat
        Rt.toNat
      (Rn.toNat != 31) s =
      (swpSingleProg acquire release dsz regsize Rn Rs Rt).run s := by
  unfold execute_aarch64_instrs_memory_atomicops_swp swpSingleProg
  simp only [Prog.run_bump, accAtomicOpProg, accDescProg_run, bind_assoc]
  refine (bind_dead _ _ s (bumpState 5017 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hm1 : MemReady (bumpState 5017 s) := memReady_of_regs_eq (s := s) rfl hm
  refine (bind_okS (createAccDescAtomicOp_run .MemAtomicOp_SWP acquire release (Rn.toNat != 31) _
    hm1.el0 hm1.noAArch32Above hm1.aa64el0 hm1.securityEncoding hm1.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 5017 s).regs) (bumpState 769 (bumpState 5017
      s))) :=
    memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm
  refine baseProg_run Rn _ _ _ hmt fun addr t' _ => ?_
  refine xReadBits_run dsz hd Rs _ _ t' ?_
  refine unknownBits_run dsz _ _ t' fun cmpVal t'' => ?_
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> (try omega) <;> (
    simp only [bind_assoc, Prog.run_call, Call.run, Mem.Call.run]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind]
    split
    · rename_i v s' hres
      simp (config := { decide := true }) only [hres, setX, Prog.run_setRegs, loadVal, ↓reduceIte,
        Bool.false_eq_true, reduceCtorEq]
      refine (bind_okS (s' := s') (a := ()) ?_).trans ?_
      · simp (config := { decide := true }) [ArmFull.assert, PreSail.assert, pure, EStateM.pure]
      show EStateM.bind _ _ _ = _
      simp only [EStateM.bind]
      first
        | rw [IsaWitness.Std.Regs.x_write64_total_spec _ _ _ hRt]
        | rw [IsaWitness.Std.Regs.x_write32_total_spec _ _ _ hRt]
      simp only []
      rw [speExtendedTail_run]
      congr 1
      split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte]
          <;> rfl
    · rename_i e s' hres
      simp only [hres])


end
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit

end IsaWitness.Std.LdstKit
