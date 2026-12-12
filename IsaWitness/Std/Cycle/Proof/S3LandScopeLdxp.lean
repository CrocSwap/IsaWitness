/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3LandScopeKinds
public import IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
public import IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDXP
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDXP.Defs
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXP
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXP.Defs
import all IsaWitness.Std.Kit.Memory.Defs.ExclPairLoad
public meta import Lean

/-!
# A30 (exclusive pair loads): `LandScopeQ` at LDXP / LDAXP (census A30, decision 283)

The only restricted call of LDXP / LDAXP is the model defect `ldxpOverlap128`, reached when `Rt = Rt2`
(`rt_unknown`, site 1197) and `sz = 1`. A word with `sz = 0` or `Rt ≠ Rt2` never reaches it.
-/

open Lean Elab Tactic Meta
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

namespace IsaWitness.Std.Cycle.Proof.S3LandScope

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- The defect branch (`Rt = Rt2`, `elsz ≠ 32`) contradicts the field fact. -/
theorem ldxp_contra {sz : BitVec 1} {Rt Rt2 : BitVec 5} (hL : (sz == 1#1 && Rt == Rt2) = false)
    (h1 : (Rt.toNat == Rt2.toNat) = true) (hs : sz = 1#1) : False := by
  have hR : Rt = Rt2 := BitVec.eq_of_toNat_eq (by simpa using h1)
  subst hR hs
  simp at hL

theorem ldxp_sz (x : Forms.LoadStore.Exclusive.LDXP.Fields) (h : ¬ Forms.LoadStore.Exclusive.LDXP.elsz x = 32) :
    x.sz = 1#1 := by
  unfold Forms.LoadStore.Exclusive.LDXP.elsz at h
  by_cases hs : x.sz = 1#1
  · exact hs
  · simp [hs] at h

theorem ldaxp_sz (x : Forms.LoadStore.Exclusive.LDAXP.Fields) (h : ¬ Forms.LoadStore.Exclusive.LDAXP.elsz x = 32) :
    x.sz = 1#1 := by
  unfold Forms.LoadStore.Exclusive.LDAXP.elsz at h
  by_cases hs : x.sz = 1#1
  · exact hs
  · simp [hs] at h

/-- Close a `LandScopeQ` call goal; the defect call's branch is contradictory under the field fact. -/
macro "land_call_x" : tactic =>
  `(tactic| (intro s hG; first
    | exact trivial
    | (simp only [LandScopeQ, CallScopeQ]; done)
    | (simp only [LandScopeQ, CallScopeQ]; done)))

set_option hygiene false in
macro "land_x_walk" : tactic =>
  `(tactic| (
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | ca_step | land_call_x | ca_kont | (intro _) | split | contradiction | ca_delta)))

public section

/-- LDXP: no 128-bit overlap (`sz = 0` or `Rt ≠ Rt2`). -/
theorem land_Ldxp (c : Case (Forms.LoadStore.Exclusive.LDXP.witness).spec.Fields)
    (hc : c ∈ (Forms.LoadStore.Exclusive.LDXP.witness).spec.cases)
    (real : Type) [SailReal real] (x : (Forms.LoadStore.Exclusive.LDXP.witness).spec.Fields)
    (hL : (x.sz == 1#1 && x.Rt == x.Rt2) = false) :
    (c.prog real x).CallArgs @LandScopeQ (fun _ => True) := by
  land_x_walk
  all_goals first | exact (ldxp_contra hL (by assumption) (ldxp_sz x (by assumption))).elim | (exfalso; simp_all; done)

/-- LDAXP: no 128-bit overlap (`sz = 0` or `Rt ≠ Rt2`). -/
theorem land_Ldaxp (c : Case (Forms.LoadStore.Exclusive.LDAXP.witness).spec.Fields)
    (hc : c ∈ (Forms.LoadStore.Exclusive.LDAXP.witness).spec.cases)
    (real : Type) [SailReal real] (x : (Forms.LoadStore.Exclusive.LDAXP.witness).spec.Fields)
    (hL : (x.sz == 1#1 && x.Rt == x.Rt2) = false) :
    (c.prog real x).CallArgs @LandScopeQ (fun _ => True) := by
  land_x_walk
  all_goals first | exact (ldxp_contra hL (by assumption) (ldaxp_sz x (by assumption))).elim | (exfalso; simp_all; done)

end

end IsaWitness.Std.Cycle.Proof.S3LandScope
