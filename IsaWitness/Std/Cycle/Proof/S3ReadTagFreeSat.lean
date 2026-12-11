/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFree
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.AcqSat
public import IsaWitness.Std.Cycle.Proof.S3ReadExclusiveSat
public import IsaWitness.Std.Cycle.Proof.S3ReadSimdSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeStmt
import all IsaWitness.Std.Cycle.Proof.S3ReadExclSimdStmt
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AcqSat
import all IsaWitness.Std.Cycle.Proof.S3ReadOrdered
import all IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Proof.S3ReadExclusiveSat
import all IsaWitness.Std.Cycle.Proof.S3ReadSimdSat

/-!
# Satisfiability of the tag-free read obligations: the faulting walk

Each witness is the one of the original obligation (Pilot C1's state `witStateLdr`, whose data walk faults, so every
read takes the data abort), without the tags premise that `S3ReadTagFree` drops (decision 12, option A). The
completed-read witnesses, on a mapped state, are in the chip's `S3ReadTagFreeOkSat`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-! ### Faulting-walk witnesses of the retired tagged read obligations, kept as the source of the
tag-free ones below -/

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memRead_runOK2` (the same witness; the faulting walk makes the backing and
completed-read tags premises vacuous). -/
private theorem memRead_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ DataLoadAcc acc ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = false ∧ inQuantity16 va n ∧ MemPremises u ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) ∧
      (∀ v t, Mem_read va n acc u = .ok v t → t.tags = u.tags) := by
  have hq : inQuantity16 0x40000000#64 8 := by unfold inQuantity16; decide +kernel
  have hm : MemPremises witStateLdr := ⟨witRegsLdr_feat_lse2,
    witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide +kernel⟩
  have hd : DataLoadAcc witReadAcc := ⟨Or.inl rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨tE, hrun, _⟩ := memRead_fault_entry witFp rfl witInv witRead_inScope (by decide +kernel)
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hd rfl hq hm witRead_faults
  refine ⟨[], witStateLdr, witStateLdr, 0x40000000#64, 8, witReadAcc, witLdrDataCfg, witFp, rfl, witInv,
    witRead_inScope, by decide +kernel, Or.inr (Or.inr (Or.inr (Or.inl rfl))), hd, rfl, hq, hm, witRead_little,
    ?_, ?_⟩
  · intro alt hal pa attrs ng gp hok
    obtain ⟨k, l, hfl⟩ := witRead_faults alt hal
    rw [hok] at hfl; cases hfl
  · intro v t hok; rw [hrun] at hok

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memReadP_runOK2`: an 8-byte pair read (`readP`, two 4-byte halves) of
`0x40000000` from Pilot C1's state; the faulting walk makes the backing and completed-read tags premises vacuous. -/
private theorem memReadP_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg)
      (pair : Bool),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ (pair = true → n = 8 ∨ n = 16) ∧ DataLoadAcc acc ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = false ∧ inQuantity16 va n ∧ MemPremises u ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (isAligned va (if pair then n / 2 else n))) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) ∧
      (∀ v t, Mem_read__1 va n acc pair u = .ok v t → t.tags = u.tags) := by
  have hq : inQuantity16 0x40000000#64 8 := by unfold inQuantity16; decide +kernel
  have hm : MemPremises witStateLdr := ⟨witRegsLdr_feat_lse2,
    witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide +kernel⟩
  have hd : DataLoadAcc witReadAcc := ⟨Or.inl rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
  have hw : (8 = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hAl : IsAligned__1 0x40000000#64 (if true then Int.toNatChecked (((8 : Nat) : Int).ediv 2) else ((8 : Nat) : Int)) =
      isAligned 0x40000000#64 (if true then 8 / 2 else 8) := readAlignment hw (fun _ => Or.inl rfl) rfl
  have hdk : (witReadAcc.acctype == .AccessType_IFETCH) = false := rfl
  obtain ⟨tE, hrun2, _⟩ := Translate.Proof.memRead2_data_quantity_fault_taken_with_terminal
    (terminal := ReadAbortDone [] witStateLdr) (va := 0x40000000#64) (n := 8) (acc := witReadAcc) hm hw (by decide +kernel) true
    (fun t fr => by rw [hAl]; exact readAlignGate witRead_inScope hd hm fr.1 (fun o => by cases o)) hq
    (fun st fr => by
      rw [hAl]
      exact Translate.Proof.translateData_fault_taken_mem witRead_inScope hd.data _ witReadP_faults
        (readAbort_entry witFp rfl witInv _ witRead_inScope hdk) st fr)
  refine ⟨[], witStateLdr, witStateLdr, 0x40000000#64, 8, witReadAcc, witLdrDataCfg, true, witFp, rfl, witInv,
    witRead_inScope, by decide +kernel, hw, fun _ => Or.inl rfl, hd, rfl, hq, hm, witRead_little, ?_, ?_⟩
  · intro alt hal pa attrs ng gp hok
    obtain ⟨k, l, hfl⟩ := witReadP_faults alt hal
    rw [hok] at hfl; cases hfl
  · have hrun : Mem_read__1 0x40000000#64 8 witReadAcc true witStateLdr =
        .error (.User (.Error_ExceptionTaken ())) tE := by
      unfold Mem_read__1
      simp only [show (8 == 1 || 8 == 2 || 8 == 4 || 8 == 8 || 8 == 16) = true from rfl, ArmFull.assert,
        PreSail.assert, ite_true, Functor.map, EStateM.map, hrun2, bind, EStateM.bind, pure,
        EStateM.pure]
    intro v t hok
    rw [hrun] at hok

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memRead_ordered_runOK2` with an acquire access (`acqsc = true`, so
`orderedAligned` is used): an aligned 8-byte acquire GPR read of `0x40000000` from Pilot C1's state. -/
private theorem memRead_ordered_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ DataLoadAcc acc ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
      ((acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va n = true) ∧
      inQuantity16 va n ∧ MemPremises u ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) ∧
      (∀ v t, Mem_read va n acc u = .ok v t → t.tags = u.tags) := by
  have hq : inQuantity16 0x40000000#64 8 := by unfold inQuantity16; decide +kernel
  have hm : MemPremises witStateLdr := ⟨witRegsLdr_feat_lse2,
    witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide +kernel⟩
  have hd : DataLoadAcc witAcqAcc := ⟨Or.inl rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
  have hal : IsAligned__1 0x40000000#64 (8 : Nat) = true := by decide +kernel
  obtain ⟨tE, hrun, _⟩ := memRead_fault_entry_ord witFp rfl witInv witAcq_inScope (by decide +kernel)
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hd (fun _ => hal) hq hm witAcq_faults
  refine ⟨[], witStateLdr, witStateLdr, 0x40000000#64, 8, witAcqAcc, witLdrDataCfg, witFp, rfl, witInv,
    witAcq_inScope, by decide +kernel, Or.inr (Or.inr (Or.inr (Or.inl rfl))), hd, rfl, fun _ => hal, hq, hm,
    witAcq_little, ?_, ?_⟩
  · intro alt hal' pa attrs ng gp hok
    obtain ⟨k, l, hfl⟩ := witAcq_faults alt hal'
    rw [hok] at hfl; cases hfl
  · intro v t hok; rw [hrun] at hok

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memReadP_ordered_runOK2` with an acquire access: an 8-byte acquire pair read
(two 4-byte halves, aligned at 4) of `0x40000000` from Pilot C1's state. -/
private theorem memReadP_ordered_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg)
      (pair : Bool),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ (pair = true → n = 8 ∨ n = 16) ∧ DataLoadAcc acc ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
      ((acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va (if pair then n / 2 else n) = true) ∧
      inQuantity16 va n ∧ MemPremises u ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (isAligned va (if pair then n / 2 else n))) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) ∧
      (∀ v t, Mem_read__1 va n acc pair u = .ok v t → t.tags = u.tags) := by
  have hq : inQuantity16 0x40000000#64 8 := by unfold inQuantity16; decide +kernel
  have hm : MemPremises witStateLdr := ⟨witRegsLdr_feat_lse2,
    witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide +kernel⟩
  have hd : DataLoadAcc witAcqAcc := ⟨Or.inl rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
  have hw : (8 = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hAl : IsAligned__1 0x40000000#64 (if true then Int.toNatChecked (((8 : Nat) : Int).ediv 2) else ((8 : Nat) : Int)) =
      isAligned 0x40000000#64 (if true then 8 / 2 else 8) := readAlignment hw (fun _ => Or.inl rfl) rfl
  have hal : isAligned 0x40000000#64 (if true then 8 / 2 else 8) = true := by decide +kernel
  have hdk : (witAcqAcc.acctype == .AccessType_IFETCH) = false := rfl
  obtain ⟨tE, hrun2, _⟩ := Translate.Proof.memRead2_data_quantity_fault_taken_with_terminal
    (terminal := ReadAbortDone [] witStateLdr) (va := 0x40000000#64) (n := 8) (acc := witAcqAcc) hm hw (by decide +kernel) true
    (fun t fr => by rw [hAl]; exact readAlignGate witAcq_inScope hd hm fr.1 (fun _ => hal)) hq
    (fun st fr => by
      rw [hAl]
      exact Translate.Proof.translateData_fault_taken_mem witAcq_inScope hd.data _ witAcqP_faults
        (readAbort_entry witFp rfl witInv _ witAcq_inScope hdk) st fr)
  refine ⟨[], witStateLdr, witStateLdr, 0x40000000#64, 8, witAcqAcc, witLdrDataCfg, true, witFp, rfl, witInv,
    witAcq_inScope, by decide +kernel, hw, fun _ => Or.inl rfl, hd, rfl, fun _ => hal, hq, hm, witAcq_little,
    ?_, ?_⟩
  · intro alt hal' pa attrs ng gp hok
    obtain ⟨k, l, hfl⟩ := witAcqP_faults alt hal'
    rw [hok] at hfl; cases hfl
  · have hrun : Mem_read__1 0x40000000#64 8 witAcqAcc true witStateLdr =
        .error (.User (.Error_ExceptionTaken ())) tE := by
      unfold Mem_read__1
      simp only [show (8 == 1 || 8 == 2 || 8 == 4 || 8 == 8 || 8 == 16) = true from rfl, ArmFull.assert,
        PreSail.assert, ite_true, Functor.map, EStateM.map, hrun2, bind, EStateM.bind, pure,
        EStateM.pure]
    intro v t hok
    rw [hrun] at hok

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memRead_orderedAny_runOK2`: an 8-byte acquire GPR read of `0x40000000`
from Pilot C1's state. -/
private theorem memRead_orderedAny_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      acc.acctype = .AccessType_GPR ∧ DataLoadAcc acc ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ MemPremises u ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (inQuantity16 va n →
        ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p →
            (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
              ReadBacked n pa {u with mem := applyUpdate c.ee u.mem alt.update}) ∧
      (¬ inQuantity16 va n → ∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧
      (¬ inQuantity16 va n → ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
        Translate.Proof.CrossingReadMemory u c acc va n t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p →
            (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
              ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) ∧
      (inQuantity16 va n → ∀ v t, Mem_read va n acc u = .ok v t → t.tags = u.tags) ∧
      (¬ inQuantity16 va n → ∀ i < n, ∀ (aligned : Bool) (t t' : State) (v : BitVec (1 * 8)),
        t.regs = u.regs → AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc aligned t = .ok v t' →
          t'.tags = t.tags) := by
  have hq : inQuantity16 0x40000000#64 8 := by unfold inQuantity16; decide +kernel
  have hm : MemPremises witStateLdr := ⟨witRegsLdr_feat_lse2,
    witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide +kernel⟩
  have hd : DataLoadAcc witAcqAcc := ⟨Or.inl rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
  have hal : IsAligned__1 0x40000000#64 (8 : Nat) = true := by decide +kernel
  obtain ⟨tE, hrun, _⟩ := memRead_fault_entry_ord witFp rfl witInv witAcq_inScope (by decide +kernel)
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hd (fun _ => hal) hq hm witAcq_faults
  refine ⟨[], witStateLdr, witStateLdr, 0x40000000#64, 8, witAcqAcc, witLdrDataCfg, witFp, rfl, witInv,
    witAcq_inScope, rfl, hd, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl))), hm, witAcq_little, ?_,
    fun h => absurd hq h, fun h => absurd hq h, ?_, fun h => absurd hq h⟩
  · intro _ alt hal' pa attrs ng gp hok
    obtain ⟨k, l, hfl⟩ := witAcq_faults alt hal'
    rw [hok] at hfl; cases hfl
  · intro _ v t hok; rw [hrun] at hok

set_option maxRecDepth 100000 in
/-- **Satisfiability of statement E**: the full hypothesis set of `memRead_exclusive_runOK2` holds for an exclusive
(`exclusive = true`) aligned 8-byte GPR read of `0x40000000` from Pilot C1's state. -/
private theorem exclReadHyps_sat : ExclReadHyps_sat := by
  refine ⟨[], witStateLdr, witStateLdr, 0x40000000#64, 8, witExclAcc, witLdrDataCfg, witFp, rfl, witInv,
    witExcl_inScope, rfl, rfl, rfl, witExcl_memory, witExcl_little, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_⟩
  · intro _ alt hal' pa attrs ng gp hok
    obtain ⟨k, l, hfl⟩ := witExcl_faults alt hal'
    rw [hok] at hfl; cases hfl
  · intro v t hok; exact absurd hok (witExcl_notOk v t)

/-- **Satisfiability of statement S, unordered**: an LDR Q-shaped 16-byte AdvSIMD read of `0x40000000` from Pilot
C1's state meets the full hypothesis set of `memReadSimdHalves_runOK2`. -/
private theorem simdHalvesReadHyps_sat : SimdHalvesReadHyps_sat :=
  ⟨[], witStateLdr, witStateLdr, 0x40000000#64, witSimdAcc, witLdrDataCfg, rfl,
    witSimd_hyps witSimdAcc (.inl rfl) (fun h => by cases h)⟩

/-- **Satisfiability of statement S, ordered**: the same read with `acqpc = true` (LDAPUR Q-shaped); the address is
16-byte aligned, so `orderedAligned` is used. -/
private theorem simdHalvesReadHypsOrdered_sat : SimdHalvesReadHypsOrdered_sat :=
  ⟨[], witStateLdr, witStateLdr, 0x40000000#64, witSimdAcqAcc, witLdrDataCfg, rfl,
    witSimd_hyps witSimdAcqAcc (.inr rfl) (fun _ => by decide +kernel)⟩

public section

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memRead_runOK2NT`: the witness of `memRead_runOK2_sat` (faulting walk), without its tags premise. -/
theorem memRead_runOK2NT_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ DataLoadAcc acc ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = false ∧ inQuantity16 va n ∧ MemPremises u ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hh, hw, hd, ho, hq, hm, hl, hb, -⟩ := memRead_runOK2_sat
  exact ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hh, hw, hd, ho, hq, hm, hl, hb⟩

/-- The witness is a genuine instance of `memRead_runOK2NT`. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hh, hw, hd, ho, hq, hm, hl, hb⟩ := memRead_runOK2NT_sat
  have _ := memRead_runOK2NT hW ha hI hs hh hw hd ho hq hm hl hb
  trivial

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memReadP_runOK2NT`: the witness of `memReadP_runOK2_sat` (faulting walk), without its tags premise. -/
theorem memReadP_runOK2NT_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg)
      (pair : Bool),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ (pair = true → n = 8 ∨ n = 16) ∧ DataLoadAcc acc ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = false ∧ inQuantity16 va n ∧ MemPremises u ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (isAligned va (if pair then n / 2 else n))) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) := by
  obtain ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hI, hs, hh, hw, hp, hd, ho, hq, hm, hl, hb, -⟩ := memReadP_runOK2_sat
  exact ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hI, hs, hh, hw, hp, hd, ho, hq, hm, hl, hb⟩

/-- The witness is a genuine instance of `memReadP_runOK2NT`. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hI, hs, hh, hw, hp, hd, ho, hq, hm, hl, hb⟩ := memReadP_runOK2NT_sat
  have _ := memReadP_runOK2NT hW ha hI pair hs hh hw hp hd ho hq hm hl hb
  trivial

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memRead_ordered_runOK2NT`: the witness of `memRead_ordered_runOK2_sat` (faulting walk), without its tags premise. -/
theorem memRead_ordered_runOK2NT_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ DataLoadAcc acc ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
      ((acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va n = true) ∧
      inQuantity16 va n ∧ MemPremises u ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hh, hw, hd, h_1, ho, hq, hm, hl, hb, -⟩ := memRead_ordered_runOK2_sat
  exact ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hh, hw, hd, h_1, ho, hq, hm, hl, hb⟩

/-- The witness is a genuine instance of `memRead_ordered_runOK2NT`. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hh, hw, hd, h_1, ho, hq, hm, hl, hb⟩ := memRead_ordered_runOK2NT_sat
  have _ := memRead_ordered_runOK2NT hW ha hI hs hh hw hd ho hq hm hl hb
  trivial

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memReadP_ordered_runOK2NT`: the witness of `memReadP_ordered_runOK2_sat` (faulting walk), without its tags premise. -/
theorem memReadP_ordered_runOK2NT_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg)
      (pair : Bool),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ (pair = true → n = 8 ∨ n = 16) ∧ DataLoadAcc acc ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
      ((acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va (if pair then n / 2 else n) = true) ∧
      inQuantity16 va n ∧ MemPremises u ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (isAligned va (if pair then n / 2 else n))) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) := by
  obtain ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hI, hs, hh, hw, hp, hd, h_1, ho, hq, hm, hl, hb, -⟩ := memReadP_ordered_runOK2_sat
  exact ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hI, hs, hh, hw, hp, hd, h_1, ho, hq, hm, hl, hb⟩

/-- The witness is a genuine instance of `memReadP_ordered_runOK2NT`. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, pair, hW, ha, hI, hs, hh, hw, hp, hd, h_1, ho, hq, hm, hl, hb⟩ := memReadP_ordered_runOK2NT_sat
  have _ := memReadP_ordered_runOK2NT hW ha hI pair hs hh hw hp hd ho hq hm hl hb
  trivial

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memRead_orderedAny_runOK2NT`: the witness of `memRead_orderedAny_runOK2_sat` (faulting walk), without its tags premise. -/
private theorem memRead_orderedAny_runOK2NT_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      acc.acctype = .AccessType_GPR ∧ DataLoadAcc acc ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ MemPremises u ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (inQuantity16 va n →
        ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p →
            (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
              ReadBacked n pa {u with mem := applyUpdate c.ee u.mem alt.update}) ∧
      (¬ inQuantity16 va n → ∀ i < n, InScope u (va + BitVec.ofNat 64 i) acc c) ∧
      (¬ inQuantity16 va n → ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
        Translate.Proof.CrossingReadMemory u c acc va n t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p →
            (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
              ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hg, hd, ho, hw, hm, hl, hb, hn, hy, -, -⟩ := memRead_orderedAny_runOK2_sat
  exact ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hg, hd, ho, hw, hm, hl, hb, hn, hy⟩

/-- **Satisfiability of statement E without the tags premise** (faulting walk). -/
theorem exclReadHypsNT_sat : ExclReadHypsNT_sat := by
  obtain ⟨W, sX, u, va, n, acc, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := exclReadHyps_sat
  exact ⟨W, sX, u, va, n, acc, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- **Satisfiability of statement S without the tags premises**, unordered access (faulting walk). -/
theorem simdHalvesReadHypsNT_sat : SimdHalvesReadHypsNT_sat := by
  obtain ⟨W, sX, u, va, acc, c, ho, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := simdHalvesReadHyps_sat
  exact ⟨W, sX, u, va, acc, c, ho, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- **Satisfiability of statement S without the tags premises**, ordered (`acqpc`) access (faulting walk). -/
theorem simdHalvesReadHypsOrderedNT_sat : SimdHalvesReadHypsOrderedNT_sat := by
  obtain ⟨W, sX, u, va, acc, c, ho, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ :=
    simdHalvesReadHypsOrdered_sat
  exact ⟨W, sX, u, va, acc, c, ho, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- The E and S witnesses are genuine instances. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hyps⟩ := exclReadHypsNT_sat
  have _ := exclReadObligationNT W sX u va n acc c hyps
  obtain ⟨W, sX, u, va, acc, c, _, hyps⟩ := simdHalvesReadHypsNT_sat
  have _ := simdHalvesReadObligationNT W sX u va acc c hyps
  have _ := simdHalvesReadPObligationNT W sX u va acc c false hyps
  obtain ⟨W, sX, u, va, acc, c, _, hyps⟩ := simdHalvesReadHypsOrderedNT_sat
  have _ := simdHalvesReadObligationNT W sX u va acc c hyps
  trivial

end


end IsaWitness.Std.Cycle.Proof
