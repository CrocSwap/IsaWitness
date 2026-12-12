/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAccessCompare
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
public import IsaWitness.Std.Forms.Sve.Length.Defs
public import IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
public import IsaWitness.Chip.GB10.SveProgAccess
public import IsaWitness.Chip.GB10.SveCntdOutcome
import all IsaWitness.Chip.GB10.SveCntdOutcome
public import IsaWitness.Chip.GB10.SveCntdRelease
public import IsaWitness.Std.Arch.Kit.SveAccess.Entry
public import IsaWitness.Chip.GB10.VectorDecodeOutcome
import all IsaWitness.Chip.GB10.MsrSystemTrapPhase
import all IsaWitness.Chip.GB10.ReleaseFpEntryOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Model.Regime

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open SveAccess SveCount SimdAccess SimdLength Regime
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 350000

open Forms.Sve

open BtiStep

private theorem end_compare (p q : Prog) (bti : Bool) (s : State) :
    (EodCases.eodW bti p).run s = (EodCases.eodW bti q).run s ∨
      ((EodCases.eodW bti p).run s = p.run s ∧ (EodCases.eodW bti q).run s = q.run s) := by
  cases bti
  · exact .inr ⟨rfl,rfl⟩
  cases fault : btiFault s
  · right
    simp only [EodCases.eodW, ite_true, Prog.run_test, fault, Bool.false_eq_true, ite_false, and_self]
  · left
    simp only [EodCases.eodW, ite_true, Prog.run_test, fault, EodCases.bteCall, Prog.run_call,
      Call.run, Exc.run]
    obtain ⟨e, t, he⟩ := (ae_bte (pcBits s)).err s
    rw [he]

private theorem frame (ks : List Nat) (s : State) :
    (bumpsState ks s).mem = s.mem ∧ (bumpsState ks s).events = s.events ∧
      (bumpsState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

theorem sve_exact_path (k : Nat → Prog) (invalid bti : Bool) (s : State)
    (matched : MatchesChipFull gb10 s.regs) :
    let actionAt := fun (f : Nat → Prog) => (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (f vl)))).run s
    actionAt k = actionAt (fun _ => .done) ∨
      (invalid = false ∧ ∃ u : State, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
        u.tags = s.tags ∧ actionAt k = (k (lengthAt s.regs).toNat).run u) := by
  intro actionAt
  let ks := lengthSites (streaming s.regs) s.regs
  let t := bumpsState ks s
  have same : t.regs = s.regs := bumpsState_regs _ _
  have sve : featureAt s.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have on : enabled s.regs = true := by simp [enabled, sve]
  let vl := (lengthAt s.regs).toNat
  let p := fun (f : Nat → Prog) => if invalid then undefinedBody else checkSVE (f vl)
  have cut (f : Nat → Prog) : actionAt f = (EodCases.eodW bti (p f)).run t := by
    cases hs : streaming s.regs <;>
      simp only [actionAt, t, ks, p, vl, withVL, gate, testRegs, Prog.run_test, hs, Bool.false_eq_true,
        ite_false, ite_true, lengthSetup_run, Prog.run_peek, bumpsState_regs, on]
  rcases end_compare (p k) (p fun _ => .done) bti t with sameEnd | ⟨left,right⟩
  · exact .inl ((cut k).trans (sameEnd.trans (cut (fun _ => .done)).symm))
  have l := (cut k).trans left
  have r := (cut (fun _ => .done)).trans right
  by_cases hi : invalid = false
  · simp only [p, hi, Bool.false_eq_true, ite_false] at l r
    rcases sve_compare (k vl) .done t (same.symm ▸ matched) with h | h
    · exact .inl (l.trans (h.trans r.symm))
    let b := bumpState 1710 t
    let u := bumpsState (hostSites t.regs) b
    let v := bumpsState (el2Sites u.regs) u
    obtain ⟨m,e,g⟩ := frame ks s
    obtain ⟨m',e',g'⟩ := frame (hostSites t.regs) b
    obtain ⟨m'',e'',g''⟩ := frame (el2Sites u.regs) u
    exact .inr ⟨hi,v,(bumpsState_regs _ u).trans ((bumpsState_regs _ b).trans same),
      m''.trans (m'.trans m), e''.trans (e'.trans e), g''.trans (g'.trans g), l.trans h⟩
  · have yes : invalid = true := by simpa using hi
    simp only [p, yes, ite_true] at l r
    exact .inl (l.trans r.symm)

end IsaWitness.Chip.GB10
end
