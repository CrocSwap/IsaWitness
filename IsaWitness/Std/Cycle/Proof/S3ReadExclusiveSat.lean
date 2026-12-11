/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadExclusive
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ReadExclusive
import all IsaWitness.Std.Cycle.Proof.S3ReadExclSimdStmt
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusivePayloadNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicMemoryNoME
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair

/-!
# Satisfiability of statement E (`ExclReadHyps`, `memRead_exclusive_runOK2`)

Pilot C1's state with an *exclusive* (`exclusive = true`, LDXR-shaped) aligned 8-byte GPR read of `0x40000000`.
The level-1 walk faults, as in `S3ReadAbortSat` / `S3ReadOrderedSat`, so the read takes a data abort: the backing
premise holds vacuously and the tags premise holds because the read does not complete normally.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- Pilot C1's plain read descriptor made exclusive (LDXR-shaped). -/
private noncomputable def witExclAcc : AccessDescriptor := { witReadAcc with exclusive := true }

set_option maxHeartbeats 2000000 in
private theorem witExcl_inScope : InScope witStateLdr 0x40000000#64 witExclAcc witLdrDataCfg where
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
    have ns : witExclAcc.ss = .SS_NonSecure :=
      Option.some.inj (eq_of_isSomeNS (by decide +kernel))
    rw [ns]
    exact eq_of_isSomeNS (by decide +kernel)
  noSPE := rfl
  debugQuiet := ⟨⟨true, by decide +kernel, Or.inr (by decide +kernel)⟩, by decide +kernel⟩
  descMem := by
    intro a ha i hi
    have hreads : (translate witLdrDataCfg (memOf witStateLdr) (accessOf witExclAcc true) 0x40000000#64).reads =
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

private theorem witExcl_faults :
    ∀ alt ∈ (translate witLdrDataCfg (memOf witStateLdr) (accessOf witExclAcc (IsAligned__1 0x40000000#64 8))
      0x40000000#64).alts, ∃ kind level, alt.outcome = .fault kind level := by
  have h : faultsAll (translate witLdrDataCfg (memOf witStateLdr)
      (accessOf witExclAcc (IsAligned__1 0x40000000#64 8)) 0x40000000#64).alts = true := by
    rw [memOf_witLdr]; decide +kernel
  intro alt hm
  have ha := List.all_eq_true.1 h alt hm
  revert ha
  cases alt.outcome with
  | fault k l => intro _; exact ⟨k, l, rfl⟩
  | _ => intro ha; simp at ha

private theorem witExcl_little : runVal (BigEndian witExclAcc.acctype) witStateLdr = some false := by
  decide +kernel

private theorem witExcl_memory : MemPremises witStateLdr := ⟨witRegsLdr_feat_lse2,
  witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
  by decide +kernel⟩

/-- On the witness the exclusive read does not complete normally (every translation alternative faults). -/
private theorem witExcl_notOk : ∀ v t, Mem_read 0x40000000#64 8 witExclAcc witStateLdr ≠ .ok v t := by
  have hq : inQuantity16 0x40000000#64 8 := by unfold inQuantity16; decide +kernel
  have width : (8 : Nat) = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16 := by decide
  have guard t (frame : Translate.Proof.Frame witStateLdr t) :=
    Mem.Store.Atomic.exclusiveAtomicAlignment_run (va := 0x40000000#64) (n := 8)
      witExcl_inScope.execEL0 witExcl_inScope.noA32 witExcl_inScope.aa64el0 witExcl_memory rfl rfl
      witExcl_inScope.plain.2.2.2.1 rfl (by omega) frame
  have good t (frame : Translate.Proof.Frame witStateLdr t) := by
    simpa only [Translate.Proof.exclusiveAlignmentDecision width,
      (Translate.Proof.inQuantity16Flag_iff 0x40000000#64 8).2 hq, Bool.not_true, Bool.and_false] using guard t frame
  have sizeOK : ((8 : Nat) == 1 || (8 : Nat) == 2 || (8 : Nat) == 4 || (8 : Nat) == 8 || (8 : Nat) == 16) = true :=
    rfl
  intro v t hok
  have hread : Mem_read 0x40000000#64 8 witExclAcc witStateLdr =
      (Sail.BitVec.castWidth <$> Mem_read__2 0x40000000#64 8 witExclAcc false false) witStateLdr := by
    simp only [Mem_read, sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind]
  rcases Translate.Proof.exclRead_quantity_mem witFp rfl witInv witExcl_inScope rfl rfl witExcl_memory width hq
      witExcl_little good (fun alt member pa a g p ok => by
        obtain ⟨k, l, hfl⟩ := witExcl_faults alt member
        rw [ok] at hfl; cases hfl) with ⟨w, t', run2, _, post⟩ | ⟨tE, taken, _⟩
  · obtain ⟨alt, member, pa, a, g, p, ok, _⟩ := post
    obtain ⟨k, l, hfl⟩ := witExcl_faults alt member
    rw [ok] at hfl; cases hfl
  · rw [hread] at hok
    simp only [Functor.map, EStateM.map, taken] at hok
    cases hok

public section

end


end IsaWitness.Std.Cycle.Proof
