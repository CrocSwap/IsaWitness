/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.MachineStart
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.CodeImage
public import IsaWitness.Release.Export.ReadReadyView

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
open IsaWitness.Std.Cycle IsaWitness.Std.Release IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Release.Export.Waypoint IsaWitness.Release.Export.ReadReadyView
set_option autoImplicit false
variable {tg : Bool}
set_option maxRecDepth 20000

def readCheck (x : BitVec 64) (v : BitVec 8) (c : Cfg) : Bool :=
  match okResult (translate c b ⟨false,true,false,true⟩ x) with
  | some (p, none) => !isMMIO p && decide (0x20000 ≤ p ∧ p < leafEnd) && b p == v
  | _ => false

theorem read_of {x : BitVec 64} {v : BitVec 8} {c : Cfg}
    (hc : cfgAt (stateFor tg) x = some c) (h : readCheck x v c) : el0ReadByte? (stateFor tg) x =
        some v := by
  unfold readCheck at h
  split at h
  · rename_i p hr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hm,hp⟩,rfl⟩ := h
    unfold el0ReadByte?
    rw [hc,mem]
    simp only [Bind.bind, Option.bind, hr, need, hm, Bool.not_false, ite_true, applyUpdate]
    rw [stateFor, EntryW11.initial_mem, get?_mkMem, ite_eq_left ((in_ram p).mpr (.inr hp))]
  · cases h

private def codeCheck (o : BitVec 64) (im : Nat → BitVec 8) (c : Cfg) (i : Nat) : Bool :=
  let x := base + o + BitVec.ofNat 64 i
  !x.getLsbD 55 && readCheck x (im i) c &&
    (okResult (translate c b ⟨true,false,false,true⟩ x)).isSome

set_option maxHeartbeats 1800000 in
private theorem codeDec_ok :
    (cfgAt (stateFor tg) 0).any (fun c => (List.range decLen).all (codeCheck entry imgDec c)) := by
  cases tg <;> decide +kernel

set_option maxHeartbeats 1800000 in
private theorem codeMf_ok :
    (cfgAt (stateFor tg) 0).any (fun c => (List.range mfLen).all (codeCheck mfEntry imgMf c)) := by
  cases tg <;> decide +kernel

private theorem code_of {o : BitVec 64} {im : Nat → BitVec 8} {n : Nat}
    (h : (cfgAt (stateFor tg) 0).any (fun c => (List.range n).all (codeCheck o im c))) :
    Step.CodeImg (seeReset (stateFor tg)) (base + o) n im := by
  rw [reset]
  intro i hi
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (total (tg := tg) 0)
  rw [hc] at h
  have ok := List.all_eq_true.mp (show (List.range n).all (codeCheck o im c) = true from h)
    i (List.mem_range.mpr hi)
  simp only [codeCheck,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨lo,r⟩,f⟩ := ok
  have hx := (cfgAt_sameVARange (stateFor tg) _ 0#64 (lo.trans (by decide))).trans hc
  refine ⟨read_of hx r, ?_, fun c' hc' => readsBacked _ c' hc' _⟩
  unfold el0FetchPA?
  rw [hx,mem]
  cases hr : okResult (translate c b ⟨true,false,false,true⟩
    (base + o + BitVec.ofNat 64 i)) with
  | none => rw [hr] at f; cases f
  | some p => simp [hr]

theorem codeDec : Step.CodeImg (seeReset (stateFor tg)) (base + entry) decLen imgDec := code_of
    (codeDec_ok (tg := tg))

theorem codeMf : Step.CodeImg (seeReset (stateFor tg)) (base + mfEntry) mfLen imgMf := code_of
    (codeMf_ok (tg := tg))

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
