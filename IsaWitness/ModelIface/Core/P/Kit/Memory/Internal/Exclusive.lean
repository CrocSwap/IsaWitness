/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.Exclusive
import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.Atomic

@[expose] public section

/-!
# LOAD/STORE kit: Single-register Exclusives (`LDXR*`, `LDAXR*`, `STXR*`, `STLXR*`)

Provides:
* `exclLoadSingleProg` / `exclLoadSingle_run`: covers all 6 single-register exclusive loads (`LDXR`,
`LDXRB`, `LDXRH`, `LDAXR`, `LDAXRB`, `LDAXRH`).
* `exclStoreSingleProg` / `exclStoreSingle_run`: covers all 6 single-register exclusive stores
(`STXR`, `STXRB`, `STXRH`, `STLXR`, `STLXRB`, `STLXRH`),
  including `rn_unknown` / `rt_unknown` CONSTRAINED UNPREDICTABLE variants.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

theorem speSetDataVATail_run (addr : BitVec 64) (m : SailM Unit) (k : Prog) (s : State)
    (hk : ∀ t, m t = k.run t) :
    ((do
      let w ← readReg Register.SPESampleInFlight
      if w then SPESetDataVirtualAddress addr else pure ()
      m) : SailM Unit) s = (speSetDataVATail addr k).run s := by
  simp only [speSetDataVATail, Prog.run_test]
  cases h : Register.SPESampleInFlight.get s.regs
  · have hb : s.regs.bank_Bool Bank_Bool.SPESampleInFlight = false := h
    simp only [bind, EStateM.bind, PreSail.readReg_apply, h, hb, Bool.false_eq_true, ↓reduceIte,
      pure, EStateM.pure]
    exact hk s
  · have hb : s.regs.bank_Bool Bank_Bool.SPESampleInFlight = true := h
    simp only [bind, EStateM.bind, PreSail.readReg_apply, h, hb, ↓reduceIte, Prog.run_call,
        Call.run,
      ProfOp.run]
    cases SPESetDataVirtualAddress addr s with
    | ok _ s' => exact hk s'
    | error e s' => rfl

theorem exclLoadSingle_run (acqrel : Bool) (dsz elsize regsize : Nat)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤
        regsize)
    (Rn Rs Rt Rt2 : BitVec 5) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_exclusive_single acqrel dsz elsize .MemOp_LOAD Rn.toNat false
        regsize false false
      Rs.toNat Rt.toNat Rt2.toNat (Rn.toNat != 31) s =
      (exclLoadSingleProg acqrel dsz regsize Rn Rt).run s := by
  unfold execute_aarch64_instrs_memory_exclusive_single exclLoadSingleProg
  dsimp only
  simp only [Prog.run_bump, accExLDSTProg, accDescProg_run, Bool.false_eq_true, ↓reduceIte]
  refine (bind_dead _ _ s (bumpState 4435 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4436 (bumpState 4435 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hm2 : MemReady (bumpState 4436 (bumpState 4435 s)) := memReady_of_regs_eq (s := s) rfl hm
  refine (bind_okS (createAccDescExLDST_run .MemOp_LOAD acqrel (Rn.toNat != 31) _
    hm2.el0 hm2.noAArch32Above hm2.aa64el0 hm2.securityEncoding hm2.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4436 (bumpState 4435 s)).regs)
      (bumpState 769 (bumpState 4436 (bumpState 4435 s)))) :=
    memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm
  have hload : (MemOp.MemOp_LOAD == MemOp.MemOp_LOAD) = true := by decide
  simp only [Bool.false_eq_true, ↓reduceIte, hload]
  refine baseProg_run Rn _ _ _ hmt fun addr t' _ => ?_
  have hRt := Rt.isLt
  simp only [bind_assoc, Prog.run_call, Call.run, Mem.Call.run]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind, dbytes]
  split
  · rename_i v0 s0 hres0
    simp only [hres0]
    rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> (try omega) <;> (
      simp only [bind_assoc, bind_map_left, Prog.run_call, Call.run, Mem.Call.run]
      show EStateM.bind _ _ _ = _
      simp only [EStateM.bind, dbytes]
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
        split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz,
            ↓reduceIte] <;> rfl
      · rename_i e s' hres
        simp only [hres])
  · rename_i e0 s0 hres0
    simp only [hres0]

theorem exclBaseProg_run (Rn : BitVec 5) (rn_unknown : Bool) (m : BitVec 64 → SailM Unit) (k :
    BitVec 64 → Prog)
    (s : State) (hm : MemReady s)
    (htail : ∀ (addr : BitVec 64) (t : State), m addr t = (k addr).run t) :
    (((if (Rn.toNat == 31 : Bool) then do CheckSPAlignment (); SP_read ()
       else if (rn_unknown : Bool) then __UNKNOWN_bits 64
       else X_read Rn.toNat 64) >>= m) : SailM Unit) s = (exclBaseProg Rn rn_unknown k).run s := by
  by_cases hn : Rn.toNat = 31
  · simp only [exclBaseProg, hn, ↓reduceIte]
    have h1 := baseProg_run Rn m k s hm (fun addr t _ => htail addr t)
    simpa only [hn, beq_self_eq_true, ↓reduceIte] using h1
  · have hb : (Rn.toNat == 31) = false := by simp [hn]
    cases rn_unknown
    · simp only [exclBaseProg, hn, ↓reduceIte, hb, Bool.false_eq_true]
      have h1 := baseProg_run Rn m k s hm (fun addr t _ => htail addr t)
      simpa only [hb, Bool.false_eq_true, ↓reduceIte] using h1
    · simp only [exclBaseProg, hn, ↓reduceIte, hb, Bool.false_eq_true, Prog.run_choose, Undef.run,
        __UNKNOWN_bits, bind_map_left, bind_assoc]
      rw [bind_okS (occLabel_run 6 s)]
      show EStateM.bind _ _ _ = _
      have h64 : Sail.Int.toNatChecked (64 : Int) = 64 := by simp [Sail.Int.toNatChecked]
      simp only [EStateM.bind, Functor.map, EStateM.map]
      revert h64; generalize Sail.Int.toNatChecked (64 : Int) = n; intro h64; subst h64
      cases h : undefined_bitvector_at (nextLabel 6 s) 64 (bumpState 6 s) with
      | ok v s' =>
        simp only [Sail.BitVec.castWidth_eq]
        exact htail v s'
      | error e s' => rfl

theorem exclStoreSingle_run (acqrel : Bool) (dsz elsize regsize : Nat)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (rn_unknown rt_unknown : Bool) (Rn Rs Rt Rt2 : BitVec 5) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_exclusive_single acqrel dsz elsize .MemOp_STORE Rn.toNat false
        regsize
      rn_unknown rt_unknown Rs.toNat Rt.toNat Rt2.toNat (Rn.toNat != 31) s =
      (exclStoreSingleProg acqrel dsz rn_unknown rt_unknown Rn Rs Rt).run s := by
  unfold execute_aarch64_instrs_memory_exclusive_single exclStoreSingleProg
  dsimp only
  simp only [Prog.run_bump, accExLDSTProg, accDescProg_run, Bool.false_eq_true, ↓reduceIte]
  refine (bind_dead _ _ s (bumpState 4435 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4436 (bumpState 4435 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hm2 : MemReady (bumpState 4436 (bumpState 4435 s)) := memReady_of_regs_eq (s := s) rfl hm
  refine (bind_okS (createAccDescExLDST_run .MemOp_STORE acqrel (Rn.toNat != 31) _
    hm2.el0 hm2.noAArch32Above hm2.aa64el0 hm2.securityEncoding hm2.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4436 (bumpState 4435 s)).regs)
      (bumpState 769 (bumpState 4436 (bumpState 4435 s)))) :=
    memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm
  have hneq : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  simp only [Bool.false_eq_true, ↓reduceIte, hneq]
  refine exclBaseProg_run Rn rn_unknown _ _ _ hmt fun addr t' => ?_
  have htail : ∀ (d : BitVec dsz) (t'' : State),
      ((AArch64_ExclusiveMonitorsPass addr (dbytes dsz) >>= fun w__7 =>
        (if w__7 then do
            Mem_set addr (dbytes dsz)
              (accExLDST0 .MemOp_STORE acqrel (Rn.toNat != 31)
                (adDraw (bumpState 4436 (bumpState 4435 s))) (bumpState 4436 (bumpState 4435
                    s)).regs)
              (Sail.BitVec.castWidth d)
            ExclusiveMonitorsStatus ()
          else do
            let w__9 ← readReg Register.SPESampleInFlight
            if w__9 then
                do SPESetDataVirtualAddress addr; pure 1#1 else pure 1#1) >>= fun status => do
        X_set Rs.toNat 32 (Sail.BitVec.zeroExtend status 32)
        let w__15 ← readReg Register.SPESampleInFlight
        if w__15 then SPESampleExtendedLoadStore (exclArBit acqrel) 1#1 0#1 false else
            pure ()) : SailM Unit) t'' =
      (Prog.call (fun _ => .mem (.exclusivePass addr (dbytes dsz))) fun pass =>
        if pass then
          .call (fun _ => .mem (.write addr (dbytes dsz)
            (accExLDST0 .MemOp_STORE acqrel (Rn.toNat != 31)
              (adDraw (bumpState 4436 (bumpState 4435 s))) (bumpState 4436 (bumpState 4435 s)).regs)
            (Sail.BitVec.castWidth d))) fun _ =>
          .choose 2887 (.bits 1) fun status =>
            setX Rs (Sail.BitVec.zeroExtend status 64)
              (speExtendedTail (exclArBit acqrel) 1#1 0#1 false)
        else
          speSetDataVATail addr
            (setX Rs (Sail.BitVec.zeroExtend 1#1 64)
              (speExtendedTail (exclArBit acqrel) 1#1 0#1 false))).run t'' := by
    intro d t''
    have hRs := Rs.isLt
    simp only [bind_assoc, Prog.run_call, Call.run, Mem.Call.run]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind]
    split
    · rename_i pass s1 hpass
      simp only [hpass]
      cases pass
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
        refine (bind_okS (x := readReg Register.SPESampleInFlight) (a :=
            Register.SPESampleInFlight.get s1.regs) (s' := s1) rfl).trans ?_
        simp only [speSetDataVATail, Prog.run_test]
        cases h9 : Register.SPESampleInFlight.get s1.regs
        · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, setX, Prog.run_setRegs]
          show EStateM.bind _ _ _ = _
          simp only [EStateM.bind]
          rw [IsaWitness.Std.Regs.x_write32_total_spec _ _ _ hRs]
          simp only []
          rw [speExtendedTail_run]
          congr 1
          split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz,
              ↓reduceIte] <;> rfl
        · simp only [↓reduceIte, bind_assoc, pure_bind, Prog.run_call, Call.run, ProfOp.run]
          show EStateM.bind _ _ _ = _
          simp only [EStateM.bind]
          cases SPESetDataVirtualAddress addr s1 with
          | ok _ s2 =>
            simp only [setX, Prog.run_setRegs]
            show EStateM.bind _ _ _ = _
            simp only [EStateM.bind]
            rw [IsaWitness.Std.Regs.x_write32_total_spec _ _ _ hRs]
            simp only []
            rw [speExtendedTail_run]
            congr 1
            split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz,
                ↓reduceIte] <;> rfl
          | error e s2 => rfl
      · simp only [↓reduceIte, bind_assoc, Prog.run_call, Call.run, Mem.Call.run]
        show EStateM.bind _ _ _ = _
        simp only [EStateM.bind]
        split
        · rename_i _ s2 hwr
          simp only [hwr, ExclusiveMonitorsStatus, bind_assoc, Prog.run_choose, Undef.run]
          rw [bind_okS (occLabel_run 2887 s2)]
          show EStateM.bind _ _ _ = _
          simp only [EStateM.bind]
          cases hst : undefined_bitvector_at (nextLabel 2887 s2) 1 (bumpState 2887 s2) with
          | ok st s3 =>
            simp only [setX, Prog.run_setRegs]
            show EStateM.bind _ _ _ = _
            simp only [EStateM.bind]
            rw [IsaWitness.Std.Regs.x_write32_total_spec _ _ _ hRs]
            simp only []
            rw [speExtendedTail_run]
            congr 1
            split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz,
                ↓reduceIte] <;> rfl
          | error e s3 => rfl
        · rename_i e s2 hwr
          simp only [hwr]
    · rename_i e s1 hpass
      simp only [hpass]
  cases rt_unknown
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
    refine (bind_okS (s' := t') (a := ()) ?_).trans ?_
    · rcases hd with
        rfl | rfl | rfl | rfl <;> simp [ArmFull.assert, PreSail.assert, pure, EStateM.pure]
    refine xReadBits_run dsz hd Rt _ _ t' ?_
    simpa only [bind_assoc, dbytes, exclArBit] using htail (storeData dsz Rt t'.regs) t'
  · simp only [↓reduceIte, bind_assoc]
    refine unknownBits_run dsz _ _ t' fun d t'' => ?_
    simpa only [bind_assoc, dbytes, exclArBit] using htail d t''


end
end IsaWitness.Std.LdstKit
