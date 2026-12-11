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

/-- `witAcqAcc` differs from `witReadAcc` only in `acqsc`, which no `InScope` field reads (`accessOf` keeps
`acctype`/`read`/`write`): each field is ReadSat's, instead of ~25 kernel decides on `witStateLdr` (42 s). -/
private theorem witAcq_inScope : InScope witStateLdr 0x40000000#64 witAcqAcc witLdrDataCfg := by
  have h := witRead_inScope
  constructor
  case cfg => (try dsimp only [witAcqAcc]); exact h.cfg
  case el0 => (try dsimp only [witAcqAcc]); exact h.el0
  case nonsecure => (try dsimp only [witAcqAcc]); exact h.nonsecure
  case kind => (try dsimp only [witAcqAcc]); exact h.kind
  case plain => (try dsimp only [witAcqAcc]); exact h.plain
  case s1on => (try dsimp only [witAcqAcc]); exact h.s1on
  case execEL0 => (try dsimp only [witAcqAcc]); exact h.execEL0
  case aarch64 => (try dsimp only [witAcqAcc]); exact h.aarch64
  case aa64el0 => (try dsimp only [witAcqAcc]); exact h.aa64el0
  case noA32 => (try dsimp only [witAcqAcc]); exact h.noA32
  case curSS => (try dsimp only [witAcqAcc]); exact h.curSS
  case noSPE => (try dsimp only [witAcqAcc]); exact h.noSPE
  case debugQuiet => (try dsimp only [witAcqAcc]); exact h.debugQuiet
  case descMem =>
    rw [show accessOf witAcqAcc true = accessOf witReadAcc true by unfold witAcqAcc accessOf; rfl]
    exact h.descMem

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
