/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadOrdered
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ReadOrdered
import all IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair

/-!
# Satisfiability of `memRead_ordered_runOK2` / `memReadP_ordered_runOK2`

Pilot C1's state with an *acquire* (`acqsc`) aligned GPR read of `0x40000000`, so the `orderedAligned` premise is used,
not vacuous. The level-1 walk faults, as in `S3ReadAbortSat`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- Pilot C1's plain read descriptor with acquire semantics (LDAR-shaped). -/
private noncomputable def witAcqAcc : AccessDescriptor := { witReadAcc with acqsc := true }

set_option maxHeartbeats 2000000 in
private theorem witAcq_inScope : InScope witStateLdr 0x40000000#64 witAcqAcc witLdrDataCfg where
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
    have ns : witAcqAcc.ss = .SS_NonSecure :=
      Option.some.inj (eq_of_isSomeNS (by decide +kernel))
    rw [ns]
    exact eq_of_isSomeNS (by decide +kernel)
  noSPE := rfl
  debugQuiet := ⟨⟨true, by decide +kernel, Or.inr (by decide +kernel)⟩, by decide +kernel⟩
  descMem := by
    intro a ha i hi
    have hreads : (translate witLdrDataCfg (memOf witStateLdr) (accessOf witAcqAcc true) 0x40000000#64).reads =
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

private theorem witAcq_faults :
    ∀ alt ∈ (translate witLdrDataCfg (memOf witStateLdr) (accessOf witAcqAcc (IsAligned__1 0x40000000#64 8))
      0x40000000#64).alts, ∃ kind level, alt.outcome = .fault kind level := by
  have h : faultsAll (translate witLdrDataCfg (memOf witStateLdr) (accessOf witAcqAcc (IsAligned__1 0x40000000#64 8))
      0x40000000#64).alts = true := by
    rw [memOf_witLdr]; decide +kernel
  intro alt hm
  have ha := List.all_eq_true.1 h alt hm
  revert ha
  cases alt.outcome with
  | fault k l => intro _; exact ⟨k, l, rfl⟩
  | _ => intro ha; simp at ha

private theorem witAcq_little : runVal (BigEndian witAcqAcc.acctype) witStateLdr = some false := by
  decide +kernel

public section

private theorem witAcqP_faults :
    ∀ alt ∈ (translate witLdrDataCfg (memOf witStateLdr)
      (accessOf witAcqAcc (isAligned 0x40000000#64 (if true then 8 / 2 else 8))) 0x40000000#64).alts,
      ∃ kind level, alt.outcome = .fault kind level := by
  have h : faultsAll (translate witLdrDataCfg (memOf witStateLdr)
      (accessOf witAcqAcc (isAligned 0x40000000#64 (if true then 8 / 2 else 8))) 0x40000000#64).alts = true := by
    rw [memOf_witLdr]; decide +kernel
  intro alt hm
  have ha := List.all_eq_true.1 h alt hm
  revert ha
  cases alt.outcome with
  | fault k l => intro _; exact ⟨k, l, rfl⟩
  | _ => intro ha; simp at ha

end


end IsaWitness.Std.Cycle.Proof
