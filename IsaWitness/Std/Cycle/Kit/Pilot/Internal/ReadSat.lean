/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair

/-! # Satisfiability of the read data-abort kind's hypotheses (Pilot C1's faulting-load state) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- A plain EL0 GPR data read descriptor, built from Pilot C1's fetch descriptor. -/
private noncomputable def witReadAcc : AccessDescriptor :=
  { witLdrAcc with
    acctype := .AccessType_GPR
    read := true
    write := false
    exclusive := false
    atomicop := false
    rcw := false
    acqsc := false
    acqpc := false
    relsc := false }

private def faultsAll (alts : List Alt) : Bool :=
  alts.all fun a => match a.outcome with | .fault _ _ => true | _ => false

set_option maxHeartbeats 2000000 in
private theorem witRead_inScope : InScope witStateLdr 0x40000000#64 witReadAcc witLdrDataCfg where
  cfg := witLdrCfg_data_eq
  el0 := by decide +kernel
  nonsecure := Option.some.inj (eq_of_isSomeNS (by decide +kernel))
  kind := Or.inl rfl
  plain := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := witRegsLdr_feat_aa64el0
  noA32 := ⟨witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  curSS := by
    have ns : witReadAcc.ss = .SS_NonSecure :=
      Option.some.inj (eq_of_isSomeNS (by decide +kernel))
    rw [ns]
    exact eq_of_isSomeNS (by decide +kernel)
  noSPE := rfl
  debugQuiet := ⟨⟨true, by decide +kernel, Or.inr (by decide +kernel)⟩, by decide +kernel⟩
  descMem := by
    intro a ha i hi
    have hreads : (translate witLdrDataCfg (memOf witStateLdr) (accessOf witReadAcc true) 0x40000000#64).reads =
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

private theorem witRead_faults :
    ∀ alt ∈ (translate witLdrDataCfg (memOf witStateLdr) (accessOf witReadAcc (IsAligned__1 0x40000000#64 8))
      0x40000000#64).alts, ∃ kind level, alt.outcome = .fault kind level := by
  have h : faultsAll (translate witLdrDataCfg (memOf witStateLdr) (accessOf witReadAcc (IsAligned__1 0x40000000#64 8))
      0x40000000#64).alts = true := by
    rw [memOf_witLdr]; decide +kernel
  intro alt hm
  have ha := List.all_eq_true.1 h alt hm
  revert ha
  cases alt.outcome with
  | fault k l => intro _; exact ⟨k, l, rfl⟩
  | _ => intro ha; simp at ha

private theorem witStateLdr_stepReady : UserView.StepReady witStateLdr where
  off := witStateLdr_debugOff
  user := {
    el0 := rfl
    aarch64 := rfl
    aa64el0 := witRegsLdr_feat_aa64el0
    noAArch32Above := witStateLdr_userReadyCycle.noAArch32Above
    securityEncoding := witRegsLdr_secEnc
    pmuCounters := witRegsLdr_census.pmuCounters
  }
  cycle := ⟨rfl, rfl⟩
  btt := fun h => by cases h

set_option maxRecDepth 100000 in
private theorem witFp : WriteFpOK [] := by
  refine writeFpOK_of_strict fun el hel => ?_
  unfold Exception.Disj
  rcases hel with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem witInv : ExecInvW [] witStateLdr witStateLdr :=
  execInvW_start [] witStateLdr ((UserView.cycleExecReady_iff _).2 ⟨witStateLdr_stepReady, witRegsLdr_nonSecure⟩)
    ⟨witRegsLdr_syncCfg, UserView.thisInstrA64_iff.2 rfl⟩ witRegsLdr_kernelCfg rfl

private theorem witRead_little : runVal (BigEndian witReadAcc.acctype) witStateLdr = some false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Satisfiability of the hypotheses of `memRead_fault_entry`: Pilot C1's state as both the instruction start and
the call state, an empty write footprint, an aligned 8-byte GPR read of `0x40000000` (whose level-1 walk faults). -/
theorem memRead_fault_entry_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧ InScope u va acc c ∧
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ DataLoadAcc acc ∧
      (acc.acqsc || acc.acqpc || acc.relsc) = false ∧ inQuantity16 va n ∧ MemPremises u ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ kind level, alt.outcome = .fault kind level) := by
  refine ⟨[], witStateLdr, witStateLdr, 0x40000000#64, 8, witReadAcc, witLdrDataCfg, witFp, rfl, witInv,
    witRead_inScope, by decide +kernel, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
    ⟨Or.inl rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩, rfl, by unfold inQuantity16; decide +kernel, ⟨witRegsLdr_feat_lse2,
      witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by decide +kernel⟩, witRead_faults⟩

/-- The witness is a genuine instance. -/
example : True := by
  obtain ⟨W, sX, u, va, n, acc, c, hW, ha, hI, hs, hh, hw, hd, ho, hq, hm, hf⟩ := memRead_fault_entry_sat
  have _ := memRead_fault_entry hW ha hI hs hh hw hd ho hq hm hf
  trivial

private theorem witReadP_faults :
    ∀ alt ∈ (translate witLdrDataCfg (memOf witStateLdr)
      (accessOf witReadAcc (isAligned 0x40000000#64 (if true then 8 / 2 else 8))) 0x40000000#64).alts,
      ∃ kind level, alt.outcome = .fault kind level := by
  have h : faultsAll (translate witLdrDataCfg (memOf witStateLdr)
      (accessOf witReadAcc (isAligned 0x40000000#64 (if true then 8 / 2 else 8))) 0x40000000#64).alts = true := by
    rw [memOf_witLdr]; decide +kernel
  intro alt hm
  have ha := List.all_eq_true.1 h alt hm
  revert ha
  cases alt.outcome with
  | fault k l => intro _; exact ⟨k, l, rfl⟩
  | _ => intro ha; simp at ha

end


end IsaWitness.Std.Cycle.Proof
