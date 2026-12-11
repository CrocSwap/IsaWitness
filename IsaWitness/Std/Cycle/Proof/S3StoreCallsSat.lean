/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreOrderedCross
public import IsaWitness.Std.Cycle.Proof.S3StoreCross
public import IsaWitness.Std.Cycle.Proof.S3StoreSimd
public import IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

/-! # Satisfiability of the store call obligations' hypotheses (Pilot C1's state, a faulting store)

Pilot C1's state is both the instruction start and the call state, with an empty write footprint and a plain EL0 GPR
store of `0x40000000`, whose level-1 walk faults. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- A plain EL0 GPR data store descriptor (Pilot C1's read descriptor, writing). -/
private noncomputable def witStoreAcc : AccessDescriptor :=
  { witReadAcc with read := false, write := true }

private def faultsAll' (alts : List Alt) : Bool :=
  alts.all fun a => match a.outcome with | .fault _ _ => true | _ => false

set_option maxHeartbeats 2000000 in
/-- The fields `witStoreAcc` shares with `witReadAcc` (all but `read`/`write`, which only `descMem` reads through
`accessOf`) come from ReadSat's `witRead_inScope`; `dsimp only [witStoreAcc]` first, since the struct update hides the
projections behind a `have` and plain defeq unfolds `witLdrAcc` instead. -/
private theorem witStore_inScope : InScope witStateLdr 0x40000000#64 witStoreAcc witLdrDataCfg := by
  have h := witRead_inScope
  constructor
  case cfg => exact witLdrCfg_data_eq
  case el0 => (try dsimp only [witStoreAcc]); exact h.el0
  case nonsecure => (try dsimp only [witStoreAcc]); exact h.nonsecure
  case plain => (try dsimp only [witStoreAcc]); exact h.plain
  case s1on => (try dsimp only [witStoreAcc]); exact h.s1on
  case noA32 => (try dsimp only [witStoreAcc]); exact h.noA32
  case curSS => (try dsimp only [witStoreAcc]); exact h.curSS
  case debugQuiet => (try dsimp only [witStoreAcc]); exact h.debugQuiet
  case kind => exact Or.inl rfl
  case execEL0 => rfl
  case aarch64 => rfl
  case aa64el0 => exact witRegsLdr_feat_aa64el0
  case noSPE => rfl
  case descMem =>
    intro a ha i hi
    have hreads : (translate witLdrDataCfg (memOf witStateLdr) (accessOf witStoreAcc true) 0x40000000#64).reads =
        [0, 0x2008] := by
      rw [memOf_witLdr]; decide +kernel
    rw [hreads] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
    · match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        refine ⟨?_, by decide +kernel, by decide +kernel⟩
        show ((insertEntries witLdrEntries ∅).get? _).isSome = true
        rw [insertEntries_get?_empty]
        decide

private theorem witStore_faults (al : Bool) :
    ∀ alt ∈ (translate witLdrDataCfg (memOf witStateLdr) (accessOf witStoreAcc al) 0x40000000#64).alts,
      ∃ kind level, alt.outcome = .fault kind level := by
  have h : faultsAll' (translate witLdrDataCfg (memOf witStateLdr) (accessOf witStoreAcc al) 0x40000000#64).alts =
      true := by
    rw [memOf_witLdr]; cases al <;> decide +kernel
  intro alt hm
  have ha := List.all_eq_true.1 h alt hm
  revert ha
  cases alt.outcome with
  | fault k l => intro _; exact ⟨k, l, rfl⟩
  | _ => intro ha; simp at ha

private theorem witStore_acc : StoreAcc witStoreAcc := ⟨Or.inl rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem witStore_memory : MemPremises witStateLdr := ⟨witRegsLdr_feat_lse2,
  witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
  by decide +kernel⟩

private theorem witStore_little : runVal (BigEndian witStoreAcc.acctype) witStateLdr = some false :=
  witRead_little

/-- Satisfiability of the hypotheses of `storePage_of_quantity`. -/
theorem storePage_of_quantity_sat :
    ∃ (n : Nat) (va : BitVec 64), (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ inQuantity16 va n :=
  ⟨8, 0x40000000#64, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by unfold inQuantity16; decide⟩

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨n, va, hw, hq⟩ := storePage_of_quantity_sat
  have _ := storePage_of_quantity (c := witLdrDataCfg) (m := memOf witStateLdr) (acc := accessOf witStoreAcc true) hw hq
  trivial

/-- Satisfiability of the hypothesis of `takenInv_of_execInvW`. -/
theorem takenInv_of_execInvW_sat : ∃ (W : Footprint) (sX s : State), ExecInvW W sX s :=
  ⟨[], witStateLdr, witStateLdr, witInv⟩

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, s, h⟩ := takenInv_of_execInvW_sat
  have _ := takenInv_of_execInvW h
  trivial

/-- Satisfiability of the hypotheses of `execInvW_walkUpdate`: the faulting walk's own (absent) update. -/
theorem execInvW_walkUpdate_sat :
    ∃ (W : Footprint) (sX s t : State) (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access) (alt : Alt),
      ExecInvW W sX s ∧ cfgAt s va = some c ∧ alt ∈ (translate c (memOf s) acc va).alts ∧ t.regs = s.regs ∧
      t.mem = applyUpdate c.ee s.mem alt.update ∧ t.tags = s.tags := by
  have hne : (translate witLdrDataCfg (memOf witStateLdr) (accessOf witStoreAcc true) 0x40000000#64).alts ≠ [] := by
    rw [memOf_witLdr]; decide +kernel
  obtain ⟨alt, hmem⟩ := List.exists_mem_of_ne_nil _ hne
  have hnone : alt.update = none := by
    have h : (translate witLdrDataCfg (memOf witStateLdr) (accessOf witStoreAcc true) 0x40000000#64).alts.all
        (fun a => a.update.isNone) = true := by
      rw [memOf_witLdr]; decide +kernel
    have := List.all_eq_true.1 h alt hmem
    simpa using this
  refine ⟨[], witStateLdr, witStateLdr, witStateLdr, 0x40000000#64, witLdrDataCfg, accessOf witStoreAcc true, alt,
    witInv, witLdrCfg_data_eq, hmem, rfl, ?_, rfl⟩
  rw [hnone]; rfl

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, s, t, va, c, acc, alt, h, hc, hm, hr, hmem, ht⟩ := execInvW_walkUpdate_sat
  have _ := execInvW_walkUpdate h hc hm hr hmem ht
  trivial

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memSet2_fault_entry`: an aligned 8-byte GPR store of `0x40000000`. -/
theorem memSet2_fault_entry_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧ StoreAcc acc ∧
      MemPremises u ∧ (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ inQuantity16 va n ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ kind level, alt.outcome = .fault kind level) :=
  ⟨[], witStateLdr, witStateLdr, 0x40000000#64, 8, witStoreAcc, witLdrDataCfg, witFp, rfl, witInv,
    witStore_inScope, witStore_acc, witStore_memory, by decide +kernel, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
    by unfold inQuantity16; decide +kernel, witStore_little, witStore_faults _⟩

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hst, hm, hh, hw, hq, hl, hf⟩ := memSet2_fault_entry_sat
  have _ := memSet2_fault_entry hW ha hI hs hst hm hh hw hq hl 0 hf
  trivial

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memSet2Pair_fault_entry`: a 16-byte GPR pair store of `0x40000000`. -/
theorem memSet2Pair_fault_entry_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧ StoreAcc acc ∧
      acc.acctype = .AccessType_GPR ∧ MemPremises u ∧ (n = 8 ∨ n = 16) ∧ inQuantity16 va n ∧
      runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (isAligned va (n / 2))) va).alts,
        ∃ kind level, alt.outcome = .fault kind level) :=
  ⟨[], witStateLdr, witStateLdr, 0x40000000#64, 16, witStoreAcc, witLdrDataCfg, witFp, rfl, witInv,
    witStore_inScope, witStore_acc, rfl, witStore_memory, Or.inr rfl, by unfold inQuantity16; decide +kernel,
    witStore_little, witStore_faults _⟩

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hst, hg, hm, hw, hq, hl, hf⟩ := memSet2Pair_fault_entry_sat
  have _ := memSet2Pair_fault_entry hW ha hI hs hst hg hm hw hq hl 0 hf
  trivial

end


end IsaWitness.Std.Cycle.Proof
