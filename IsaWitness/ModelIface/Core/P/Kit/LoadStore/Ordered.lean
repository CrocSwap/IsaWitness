/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Ordered.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescAtomicEL0

@[expose] public section

/-!
# LOAD/STORE kit: Ordered (`LDAR*`, `STLR*`, `LDLAR*`, `STLLR*`) and RCpc (`LDAPR*`)

Provides:
* `speExtendedTail` / `speExtendedTail_run`: shared SPE profiling tail for Ordered, RCpc, LSE
Atomics, and Exclusives.
* `baseProg_run`: shared base-address (`SP` + `CheckSPAlignment` when `Rn = 31`, else `X[Rn]`) proof
helper.
* `orderedLoadProg` / `orderedLoad_run`: all 6 ordered/LOR load forms (`LDAR`, `LDARB`, `LDARH`,
`LDLAR`, `LDLARB`, `LDLARH`).
* `orderedStoreProg` / `orderedStore_run`: all 6 ordered/LOR store forms (`STLR`, `STLRB`, `STLRH`,
`STLLR`, `STLLRB`, `STLLRH`).
* `rcpcLoadProg` / `rcpcLoad_run`: all 3 RCpc load forms (`LDAPR`, `LDAPRB`, `LDAPRH`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

theorem speExtendedTail_run (ar excl at' : BitVec 1) (isLoad : Bool) (s : State) :
    (do
      let w ← readReg Register.SPESampleInFlight
      if w then SPESampleExtendedLoadStore ar excl at' isLoad else pure () : SailM Unit) s =
      (speExtendedTail ar excl at' isLoad).run s := by
  simp only [speExtendedTail, Prog.run_test]
  cases h : Register.SPESampleInFlight.get s.regs
  · have hb : s.regs.bank_Bool Bank_Bool.SPESampleInFlight = false := h
    simp [bind, EStateM.bind, PreSail.readReg_apply, hb, pure, EStateM.pure, Prog.run_done]
  · have hb : s.regs.bank_Bool Bank_Bool.SPESampleInFlight = true := h
    simp only [bind, EStateM.bind, PreSail.readReg_apply, h, hb, ↓reduceIte, Prog.run_call,
        Call.run,
      ProfOp.run, Prog.run_done]
    cases SPESampleExtendedLoadStore ar excl at' isLoad s <;> rfl

/-- Base address helper for `execute_aarch64_instrs_memory_*` (`if n == 31 then CheckSPAlignment;
  SP_read else X_read n 64`). -/
theorem baseProg_run (Rn : BitVec 5) (m : BitVec 64 → SailM Unit) (k : BitVec 64 → Prog)
    (s : State) (hm : MemReady s)
    (htail : ∀ (addr : BitVec 64) (t : State), t.regs = s.regs → m addr t = (k addr).run t) :
    (((if (Rn.toNat == 31 : Bool) then do
          CheckSPAlignment ()
          SP_read ()
        else
          X_read Rn.toNat 64) >>= m) : SailM Unit) s = (baseProg Rn k).run s := by
  by_cases hn : Rn.toNat = 31
  · simp only [hn, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
    refine spCheckProg_run _ _ s hm.el0 hm.noAArch32Above hm.aa64el0 ?_
    rw [Prog.run_peek]
    have hr : (spCheckState s).regs = s.regs := by simp [spCheckState, skipState_regs, bump_regs]
    refine (bind_okS (IsaWitness.Std.Regs.sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
    exact htail _ _ hr
  · have hb : (Rn.toNat == 31) = false := by simp [hn]
    simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true, Prog.run_peek]
    refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec Rn.toNat s Rn.isLt)).trans ?_
    simpa only [rd64, hn, ↓reduceIte] using htail (s.regs.gpr[Rn.toNat]?.getD 0) s rfl

theorem memReady_of_regs_eq {s t : State} (h : t.regs = s.regs) (hm : MemReady s) : MemReady t :=
  ⟨by rw [h]; exact hm.el0, by rw [h]; exact hm.nRW,
   by rw [h]; exact hm.noAArch32Above, by rw [h]; exact hm.aa64el0,
   by rw [h]; exact hm.securityEncoding, by rw [h]; exact hm.implementationParameters⟩

theorem orderedLoad_run (dsz regsize : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤ regsize)
    (limitedordered : Bool) (Rn Rt : BitVec 5) (offset : Int) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_ordered dsz limitedordered .MemOp_LOAD Rn.toNat offset regsize
        false Rt.toNat
      (Rn.toNat != 31) false s =
      (orderedLoadProg dsz regsize limitedordered Rn Rt).run s := by
  unfold execute_aarch64_instrs_memory_ordered orderedLoadProg
  dsimp only
  simp only [Prog.run_bump]
  refine (bind_dead _ _ s (bumpState 4430 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4431 (bumpState 4430 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4432 (bumpState 4431 (bumpState 4430 s))) default ?_ ?_).trans
      ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hm3 : MemReady (bumpState 4432 (bumpState 4431 (bumpState 4430 s))) :=
    memReady_of_regs_eq (s := s) rfl hm
  have hacc : ∀ (acc : AccessDescriptor) (t : State), MemReady t →
      (((if (Rn.toNat == 31 : Bool) then do CheckSPAlignment (); SP_read ()
          else X_read Rn.toNat 64) >>= fun addr => do
        let data ← (Sail.BitVec.castWidth <$> Mem_read addr (dbytes dsz) acc : SailM (BitVec dsz))
        ArmFull.assert ((dsz ≥b 0) && (regsize ≥b dsz))
            "sail-inputs/15-instrs64.sail:28464.69-28464.70"
        X_set Rt.toNat regsize (Sail.BitVec.castWidth (Sail.BitVec.zeroExtend data regsize))
        let w__6 ← readReg Register.SPESampleInFlight
        if w__6 then SPESampleExtendedLoadStore 1#1 0#1 0#1 true else pure ()) : SailM Unit) t =
      (baseProg Rn fun addr =>
        .call (fun _ => .mem (.read addr (dbytes dsz) acc)) fun d =>
          setX Rt (loadVal dsz regsize false (Sail.BitVec.castWidth d))
            (speExtendedTail 1#1 0#1 0#1 true)).run t := by
    intro acc t hmt
    refine baseProg_run Rn _ _ t hmt fun addr t' _ => ?_
    have hRt := Rt.isLt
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
  have hload : (MemOp.MemOp_LOAD == MemOp.MemOp_LOAD) = true := by decide
  cases limitedordered
  · simp only [Bool.false_eq_true, ↓reduceIte, accAcqRelProg, accDescProg_run, bind_assoc]
    refine (bind_okS (createAccDescAcqRel_run .MemOp_LOAD (Rn.toNat != 31) _
      hm3.el0 hm3.noAArch32Above hm3.aa64el0 hm3.securityEncoding hm3.nRW)).trans ?_
    have hmt : MemReady (skipState (accSites (bumpState 4432 (bumpState 4431 (bumpState 4430
        s))).regs)
        (bumpState 769 (bumpState 4432 (bumpState 4431 (bumpState 4430 s))))) :=
      memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm
    simpa only [bind_assoc, hload, Bool.false_eq_true, ↓reduceIte, pure_bind, dbytes] using hacc _ _
        hmt
  · simp only [↓reduceIte, accLORProg, accDescProg_run, bind_assoc]
    refine (bind_okS (createAccDescLOR_run .MemOp_LOAD (Rn.toNat != 31) _
      hm3.el0 hm3.noAArch32Above hm3.aa64el0 hm3.securityEncoding hm3.nRW)).trans ?_
    have hmt : MemReady (skipState (accSites (bumpState 4432 (bumpState 4431 (bumpState 4430
        s))).regs)
        (bumpState 769 (bumpState 4432 (bumpState 4431 (bumpState 4430 s))))) :=
      memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm
    simpa only [bind_assoc, hload, Bool.false_eq_true, ↓reduceIte, pure_bind, dbytes] using hacc _ _
        hmt

theorem orderedStore_run (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (limitedordered : Bool) (Rn Rt : BitVec 5) (offset : Int) (regsize : Nat)
    (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_ordered dsz limitedordered .MemOp_STORE Rn.toNat offset regsize
        false Rt.toNat
      (Rn.toNat != 31) false s =
      (orderedStoreProg dsz limitedordered Rn Rt offset).run s := by
  unfold execute_aarch64_instrs_memory_ordered orderedStoreProg
  dsimp only
  simp only [Prog.run_bump]
  refine (bind_dead _ _ s (bumpState 4430 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4431 (bumpState 4430 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4432 (bumpState 4431 (bumpState 4430 s))) default ?_ ?_).trans
      ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hm3 : MemReady (bumpState 4432 (bumpState 4431 (bumpState 4430 s))) :=
    memReady_of_regs_eq (s := s) rfl hm
  have hacc : ∀ (acc : AccessDescriptor) (t : State), MemReady t →
      (((if (Rn.toNat == 31 : Bool) then do CheckSPAlignment (); SP_read ()
          else X_read Rn.toNat 64) >>= fun addr => do
        let data ← (Sail.BitVec.castWidth <$> X_read Rt.toNat dsz : SailM (BitVec dsz))
        Mem_set (BitVec.addInt addr offset) (dbytes dsz) acc (Sail.BitVec.castWidth data)
        let w__6 ← readReg Register.SPESampleInFlight
        if w__6 then SPESampleExtendedLoadStore 1#1 0#1 0#1 false else pure ()) : SailM Unit) t =
      (baseProg Rn fun addr =>
        .peek (storeData dsz Rt) fun d =>
        .call (fun _ => .mem (.write (BitVec.addInt addr offset) (dbytes dsz) acc
                          (Sail.BitVec.castWidth d))) fun _ =>
          speExtendedTail 1#1 0#1 0#1 false).run t := by
    intro acc t hmt
    refine baseProg_run Rn _ _ t hmt fun addr t' _ => ?_
    have hRt := Rt.isLt
    rcases hd with rfl | rfl | rfl | rfl <;> (
      simp only [bind_assoc, bind_map_left, Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run]
      first
        | refine (bind_okS (IsaWitness.Std.Regs.x_read8_total_spec _ _ hRt)).trans ?_
        | refine (bind_okS (IsaWitness.Std.Regs.x_read16_total_spec _ _ hRt)).trans ?_
        | refine (bind_okS (IsaWitness.Std.Regs.x_read32_total_spec _ _ hRt)).trans ?_
        | refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec _ _ hRt)).trans ?_
      simp (config := { decide := true }) only [storeData, ↓reduceIte, Sail.BitVec.castWidth_eq,
          dbytes]
      show EStateM.bind _ _ _ = _
      simp only [EStateM.bind]
      split
      · rename_i v s' hres
        simp only [hres]
        exact speExtendedTail_run 1#1 0#1 0#1 false s'
      · rename_i e s' hres
        simp only [hres])
  have hneq : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  have hload : (MemOp.MemOp_LOAD == MemOp.MemOp_LOAD) = true := by decide
  cases limitedordered
  · simp only [Bool.false_eq_true, ↓reduceIte, accAcqRelProg, accDescProg_run, bind_assoc,
      pure_bind, hneq]
    refine (bind_okS (createAccDescAcqRel_run .MemOp_STORE (Rn.toNat != 31) _
      hm3.el0 hm3.noAArch32Above hm3.aa64el0 hm3.securityEncoding hm3.nRW)).trans ?_
    have hmt : MemReady (skipState (accSites (bumpState 4432 (bumpState 4431 (bumpState 4430
        s))).regs)
        (bumpState 769 (bumpState 4432 (bumpState 4431 (bumpState 4430 s))))) :=
      memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm
    simpa only [bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte, dbytes] using hacc _ _ hmt
  · simp only [↓reduceIte, accLORProg, accDescProg_run, bind_assoc, pure_bind, hneq]
    refine (bind_okS (createAccDescLOR_run .MemOp_STORE (Rn.toNat != 31) _
      hm3.el0 hm3.noAArch32Above hm3.aa64el0 hm3.securityEncoding hm3.nRW)).trans ?_
    have hmt : MemReady (skipState (accSites (bumpState 4432 (bumpState 4431 (bumpState 4430
        s))).regs)
        (bumpState 769 (bumpState 4432 (bumpState 4431 (bumpState 4430 s))))) :=
      memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm
    simpa only [bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte, dbytes] using hacc _ _ hmt

theorem rcpcLoad_run (dsz regsize : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤ regsize)
    (Rn Rt : BitVec 5) (offset : Nat) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_ordered_rcpc dsz Rn.toNat offset regsize Rt.toNat
      (Rn.toNat != 31) false false s =
      (rcpcLoadProg dsz regsize Rn Rt).run s := by
  unfold execute_aarch64_instrs_memory_ordered_rcpc rcpcLoadProg
  simp only [Prog.run_bump, accLDAcqPCProg, accDescProg_run, Bool.false_eq_true, ↓reduceIte,
    bind_assoc, pure_bind]
  refine (bind_dead _ _ s (bumpState 4397 s) default ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  have hm1 : MemReady (bumpState 4397 s) := memReady_of_regs_eq (s := s) rfl hm
  refine (bind_okS (createAccDescLDAcqPC_run (Rn.toNat != 31) _
    hm1.el0 hm1.noAArch32Above hm1.aa64el0 hm1.securityEncoding hm1.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4397 s).regs) (bumpState 769 (bumpState 4397
      s))) :=
    memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm
  refine baseProg_run Rn _ _ _ hmt fun addr t' _ => ?_
  have hRt := Rt.isLt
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
      split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte]
          <;> rfl
    · rename_i e s' hres
      simp only [hres])


end
end IsaWitness.Std.LdstKit
