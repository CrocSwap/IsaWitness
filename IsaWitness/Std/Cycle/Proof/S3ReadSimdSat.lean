/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadSimd
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ReadSimd
import all IsaWitness.Std.Cycle.Proof.S3ReadExclSimdStmt
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair

/-!
# Satisfiability of statement S (`SimdHalvesReadHyps`, `memReadSimdHalves_runOK2` / `memReadPSimdHalves_runOK2`)

Pilot C1's state with a 16-byte AdvSIMD (`AccessType_ASIMD`, LDR Q-shaped) read of `0x40000000` (8-byte aligned, so
the model takes the two-half path), once unordered and once ordered (`acqpc = true`, LDAPUR Q-shaped, 16-byte aligned
so `orderedAligned` holds non-vacuously). The level-1 walk faults, as in `S3ReadAbortSat` / `S3ReadOrderedSat`: the
first half takes a data abort, the backing premises and the second-half premises hold vacuously, and the first-half
tags premise holds because the first half read does not complete normally from any frame of the witness state.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- Pilot C1's plain read descriptor as an AdvSIMD access (LDR Q-shaped). -/
private noncomputable def witSimdAcc : AccessDescriptor := { witReadAcc with acctype := .AccessType_ASIMD }

/-- The same, ordered (`acqpc`, LDAPUR Q-shaped). -/
private noncomputable def witSimdAcqAcc : AccessDescriptor := { witSimdAcc with acqpc := true }

set_option maxHeartbeats 2000000 in
private theorem witSimd_inScope0 : InScope witStateLdr 0x40000000#64 witSimdAcc witLdrDataCfg where
  cfg := witLdrCfg_data_eq
  el0 := by decide +kernel
  nonsecure := Option.some.inj (eq_of_isSomeNS (by decide +kernel))
  kind := Or.inr (Or.inr rfl)
  plain := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := witRegsLdr_feat_aa64el0
  noA32 := ⟨witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  curSS := by
    have ns : witSimdAcc.ss = .SS_NonSecure :=
      Option.some.inj (eq_of_isSomeNS (by decide +kernel))
    rw [ns]
    exact eq_of_isSomeNS (by decide +kernel)
  noSPE := rfl
  debugQuiet := ⟨⟨true, by decide +kernel, Or.inr (by decide +kernel)⟩, by decide +kernel⟩
  descMem := by
    intro a ha i hi
    have hreads : (translate witLdrDataCfg (memOf witStateLdr) (accessOf witSimdAcc true) 0x40000000#64).reads =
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

set_option maxHeartbeats 2000000 in
private theorem witSimd_inScope1 : InScope witStateLdr 0x40000000#64 witSimdAcqAcc witLdrDataCfg where
  cfg := witLdrCfg_data_eq
  el0 := by decide +kernel
  nonsecure := Option.some.inj (eq_of_isSomeNS (by decide +kernel))
  kind := Or.inr (Or.inr rfl)
  plain := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := witRegsLdr_feat_aa64el0
  noA32 := ⟨witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  curSS := by
    have ns : witSimdAcqAcc.ss = .SS_NonSecure :=
      Option.some.inj (eq_of_isSomeNS (by decide +kernel))
    rw [ns]
    exact eq_of_isSomeNS (by decide +kernel)
  noSPE := rfl
  debugQuiet := ⟨⟨true, by decide +kernel, Or.inr (by decide +kernel)⟩, by decide +kernel⟩
  descMem := by
    intro a ha i hi
    have hreads : (translate witLdrDataCfg (memOf witStateLdr) (accessOf witSimdAcqAcc true) 0x40000000#64).reads =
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

private theorem witSimd_inScope (acc : AccessDescriptor)
    (hacc : acc = witSimdAcc ∨ acc = witSimdAcqAcc) : InScope witStateLdr 0x40000000#64 acc witLdrDataCfg := by
  rcases hacc with rfl | rfl
  · exact witSimd_inScope0
  · exact witSimd_inScope1

private theorem witSimd_faults (acc : AccessDescriptor) (hacc : acc = witSimdAcc ∨ acc = witSimdAcqAcc) :
    ∀ alt ∈ (translate witLdrDataCfg (memOf witStateLdr) (accessOf acc (IsAligned__1 0x40000000#64 (if false then 8 else 16)))
      0x40000000#64).alts, ∃ kind level, alt.outcome = .fault kind level := by
  have h : faultsAll (translate witLdrDataCfg (memOf witStateLdr)
      (accessOf acc (IsAligned__1 0x40000000#64 (if false then 8 else 16))) 0x40000000#64).alts = true := by
    rcases hacc with rfl | rfl <;> (rw [memOf_witLdr]; decide +kernel)
  intro alt hm
  have ha := List.all_eq_true.1 h alt hm
  revert ha
  cases alt.outcome with
  | fault k l => intro _; exact ⟨k, l, rfl⟩
  | _ => intro ha; simp at ha

private theorem witSimd_data (acc : AccessDescriptor) (hacc : acc = witSimdAcc ∨ acc = witSimdAcqAcc) :
    DataLoadAcc acc := by
  rcases hacc with rfl | rfl <;> exact ⟨Or.inr rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

private theorem witSimd_little (acc : AccessDescriptor) (hacc : acc = witSimdAcc ∨ acc = witSimdAcqAcc) :
    runVal (BigEndian acc.acctype) witStateLdr = some false := by
  rcases hacc with rfl | rfl <;> decide +kernel

private theorem witSimd_memory : MemPremises witStateLdr := ⟨witRegsLdr_feat_lse2,
  witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
  by decide +kernel⟩

/-- The (faulting) first translation admits no `ReadPost`. -/
private theorem witSimd_noReadPost (acc : AccessDescriptor) (hacc : acc = witSimdAcc ∨ acc = witSimdAcqAcc)
    {s : State} (hs : memOf s = memOf witStateLdr) {low : BitVec (8 * 8)} {t : State} :
    ¬ ReadPost s (translate witLdrDataCfg (memOf s)
      (accessOf acc (IsAligned__1 0x40000000#64 (if false then 8 else 16))) 0x40000000#64) witLdrDataCfg.ee 8 low t := by
  rintro ⟨alt, member, pa, a, g, p, ok, _⟩
  rw [hs] at member
  obtain ⟨k, l, hfl⟩ := witSimd_faults acc hacc alt member
  rw [ok] at hfl; cases hfl

/-- The full hypothesis set of statement S on the witness, for either descriptor. -/
private theorem witSimd_hyps (acc : AccessDescriptor) (hacc : acc = witSimdAcc ∨ acc = witSimdAcqAcc)
    (orderedAligned : (acc.acqsc || acc.acqpc || acc.relsc) = true →
      IsAligned__1 0x40000000#64 (if false then 8 else 16) = true) :
    SimdHalvesReadHyps [] witStateLdr witStateLdr 0x40000000#64 acc witLdrDataCfg false := by
  have scope := witSimd_inScope acc hacc
  have simd : acc.acctype = .AccessType_ASIMD := by rcases hacc with rfl | rfl <;> rfl
  have h8 : (0x40000000#64).toNat % 8 = 0 := by decide
  refine ⟨witFp, rfl, witInv, scope, witSimd_data acc hacc, simd, witSimd_memory, h8,
    witSimd_little acc hacc, orderedAligned, ?_, ?_, ?_, ?_⟩
  · intro alt member pa attrs ng gp hok
    obtain ⟨k, l, hfl⟩ := witSimd_faults acc hacc alt member
    rw [hok] at hfl; cases hfl
  · intro low t post
    exact absurd post (witSimd_noReadPost acc hacc rfl)
  · intro v t t' frame hok
    have sameMem : memOf t = memOf witStateLdr := by unfold memOf; rw [frame.2.1]
    have here := Translate.Proof.inScope_same_regs_mem scope frame.1 frame.2.1
    have hT : ExecInvW [] witStateLdr t := execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 witInv
    have quantity : inQuantity16 0x40000000#64 8 := by unfold inQuantity16; decide +kernel
    rcases Translate.Proof.simdHalfRead_mem witFp rfl hT here (witSimd_data acc hacc)
      (Translate.Proof.simdHalf_memPremises scope witSimd_memory frame.1) simd _ false quantity orderedAligned
      (by intro alt member pa attrs ng gp ok
          rw [sameMem] at member
          obtain ⟨k, l, hfl⟩ := witSimd_faults acc hacc alt member
          rw [ok] at hfl; cases hfl) with ⟨w, u, completed, post⟩ | ⟨tE, taken, _⟩
    · exact absurd post (witSimd_noReadPost acc hacc sameMem)
    · rw [taken] at hok
  · intro low v t t' post
    exact absurd post (witSimd_noReadPost acc hacc rfl)

public section

end


end IsaWitness.Std.Cycle.Proof
