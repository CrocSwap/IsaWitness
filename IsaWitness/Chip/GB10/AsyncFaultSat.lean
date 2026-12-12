/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.AsyncFaultRun
public import IsaWitness.Std.Release.Premises.WalkFold
public import IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Chip.GB10.CycleL2Sat
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Chip.GB10.CycleL2Sat
namespace IsaWitness.Chip.GB10.SplitStore
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

public theorem fault_change_sat :
    ∃ (s t : State) (c : Cfg) (acc acc' : AccessDescriptor),
      RunPremises s c acc ∧ t.regs = s.regs ∧
      s.mem.get? 8 = none ∧ t.mem.get? 8 = some 1#8 ∧
      WalkBytesKept s t s.regs._PC acc c ∧ RunPremises t c acc' ∧
      (∃ alt ∈ (translate c (memOf t) (accessOf acc' true) t.regs._PC).alts,
        alt.outcome = .fault .translation 0) ∧
      ∀ alt ∈ (translate c (memOf t) (accessOf acc' true) t.regs._PC).alts,
        alt.outcome = .fault .translation 0 := by
  obtain ⟨m, k, _, emu, el0, a64, see⟩ := gb10FaultState_cfg
  obtain ⟨btt, il, _⟩ := vhe_regs_new
  have ready := CycleL2Cfg.gb10_userReadyCycle _ m k emu el0 a64 see
  have start : RunPremises gb10FaultState wCfg wAcc :=
    ⟨el0, a64, see, ready.noTx, acc_eq, htr, fault_residuals, btt, il⟩
  let t : State := { gb10FaultState with mem := gb10FaultState.mem.insert 8 1#8 }
  have walk : WalkBytesKept gb10FaultState t gb10FaultState.regs._PC wAcc wCfg := by
    refine WalkBytesKept.of_insert (x := 8) (b := 1#8) rfl ?_
    rw [pc0, reads0]
    intro a ha i hi
    rcases List.mem_singleton.mp ha with rfl
    omega
  have ne : (translate wCfg (memOf gb10FaultState) (accessOf wAcc true) 0#64).alts ≠ [] := by
    rw [memOf_eq]
    decide +kernel
  obtain ⟨a, _, ht, hit, all⟩ := start.fault_of_walk_kept (t := t) rfl walk allFault ne
  refine ⟨gb10FaultState, t, _, _, a, start, rfl, ?_, ?_, walk, ht, hit, all⟩
  · change faultMem.get? 8 = none
    have h := fold_bytes_outside ∅ ((List.range 8).map (fun i => (i, 0#8))) 8 (by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      exact Nat.ne_of_lt (List.mem_range.mp hi))
    rw [List.foldl_map] at h
    exact h.trans (by simp [Std.ExtHashMap.get?_eq_getElem?])
  · simp [t, Std.ExtHashMap.get?_eq_getElem?]

end IsaWitness.Chip.GB10.SplitStore

