/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.RegsSameGen
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Cone.C000
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GenRulesS
public noncomputable section
/-!
# D2731: Statistical profiling is off at `OEL0` (using `RegsSame` over the SPE cone)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

set_option Elab.async false
set_option maxRecDepth 100000

#rs_direct_range ArmFull.Functions.StatisticalProfilingEnabled 0 1000

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

theorem e_beq (x : BitVec 1) (h : x = 0#1) : (x == 1#1) = false := by subst h; decide

theorem rs_undef_bv (n : Nat) (k : Nat) :
    RegsSame (do (undefined_bitvector_at (← occLabel n) k) : M (BitVec k)) :=
  rs_bind _ _ (rs_occ n) (fun l => by
    unfold undefined_bitvector_at
    exact rs_chooseAt _ l)

theorem rs_undef_bool (n : Nat) :
    RegsSame (do (undefined_bool_at (← occLabel n) ()) : M Bool) :=
  rs_bind _ _ (rs_occ n) (fun l => by
    unfold undefined_bool_at
    exact rs_chooseAt _ l)

theorem rs_undef_ss (n : Nat) :
    RegsSame (do (undefined_SecurityState (← occLabel n) ()) : M SecurityState) :=
  rs_bind _ _ (rs_occ n) (fun l => RSDirect.ArmFull.Functions.undefined_SecurityState l ())

theorem pbe_false (u : State)
    (hpmb : _get_PMBLIMITR_EL1_Type_E (Register.PMBLIMITR_EL1.get u.regs) = 0#1)
    (a : Bool) (t : State)
    (h : (ProfilingBufferEnabled () : M Bool) u = .ok a t) : a = false := by
  unfold ProfilingBufferEnabled at h
  obtain ⟨_, v1, h1, h⟩ := ok_bind h
  have hr1 := rs_ok (rs_undef_bv 586 2) h1
  obtain ⟨_, v2, h2, h⟩ := ok_bind h
  have hr2 := rs_ok (rs_undef_ss 587) h2
  obtain ⟨w0, v3, h3, h⟩ := ok_bind h
  have hr3 := rs_ok (RSDirect.ArmFull.Functions.HaveStatisticalProfiling _) h3
  cases w0 with
  | false => cases h; rfl
  | true =>
    dsimp only [Bool.not_true, ite_false] at h
    obtain ⟨w1, v4, h4, h⟩ := ok_bind h
    have hr4 := rs_ok (RSDirect.ArmFull.Functions.ProfilingBufferOwner _) h4
    obtain ⟨_, v5, h5, h⟩ := ok_bind h
    have hr5 := rs_ok (rs_undef_bv 588 2) h5
    obtain ⟨w2, v6, h6, h⟩ := ok_bind h
    have hr6 := rs_ok (RSDirect.ArmFull.Functions.HaveRME _) h6
    obtain ⟨sb, v7, h7, h⟩ := ok_bind h
    have hr7 : v7.regs = v6.regs := by
      cases w2
      · obtain ⟨_, _, h7a, h7b⟩ := ok_bind h7
        cases h7a; cases h7b; rfl
      · obtain ⟨_, _, h7a, h7b⟩ := ok_bind h7
        cases h7a
        obtain ⟨_, _, h7c, h7d⟩ := ok_bind h7b
        have hrc := rs_ok (RSDirect.ArmFull.Functions.EffectiveSCR_EL3_NS _) h7c
        cases h7d; exact hrc
    obtain ⟨sm, v8, h8, h⟩ := ok_bind h
    have hr8 := rs_ok (rs_undef_bool 589) h8
    obtain ⟨w6, v9, h9, h⟩ := ok_bind h
    have hr9 := rs_ok (RSDirect.ArmFull.Functions.ELUsingAArch32 _) h9
    obtain ⟨c1, v10, h10, h⟩ := ok_bind h
    cases h10
    obtain ⟨c2, v11, h11, h⟩ := ok_bind h
    have hv11 : v11 = v9 := by cases h11; rfl
    subst hv11
    cases c2 with
    | true =>
      obtain ⟨cond, _, h12, h13⟩ := ok_bind h
      have hcond : cond = false := by
        obtain ⟨w8, _, h12a, h12b⟩ := ok_bind h12
        cases h12a; cases h12b
        have hregs : v11.regs = u.regs := by
          rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
        rw [hregs]
        exact e_beq _ hpmb
      subst hcond; cases h13; rfl
    | false =>
      obtain ⟨cond, _, h12, h13⟩ := ok_bind h
      cases h12; cases h13; rfl

theorem spe_false (s : State) (m : Mem) (u : State) (hs : OEL0 s m u)
    (_hside : Side armCls u.mem m (newEvents u ((StatisticalProfilingEnabled () : M Bool) u)))
    (a : Bool) (t : State)
    (h : (StatisticalProfilingEnabled () : M Bool) u = .ok a t) : a = false := by
  unfold StatisticalProfilingEnabled at h
  obtain ⟨p, v0, h0, h⟩ := ok_bind h
  cases h0
  unfold StatisticalProfilingEnabled__1 at h
  obtain ⟨_, v1, h1, h⟩ := ok_bind h
  have hr1 := rs_ok (rs_undef_bv 590 2) h1
  obtain ⟨_, v2, h2, h⟩ := ok_bind h
  have hr2 := rs_ok (rs_undef_ss 591) h2
  obtain ⟨w4, v3, h3, h⟩ := ok_bind h
  have hw4 : w4 = true := by
    obtain ⟨w0, v30, h30, h31⟩ := ok_bind h3
    have hr30 := rs_ok (RSDirect.ArmFull.Functions.HaveStatisticalProfiling _) h30
    obtain ⟨c0, v31, h31a, h31b⟩ := ok_bind h31
    cases h31a
    cases w0 with
    | false =>
      dsimp only [Bool.not_false, ite_true] at h31b
      obtain ⟨_, _, h32a, h32b⟩ := ok_bind h31b
      cases h32a; cases h32b; rfl
    | true =>
      dsimp only [Bool.not_true, ite_false] at h31b
      obtain ⟨ua, v32, h32a, h32b⟩ := ok_bind h31b
      have hr32 := rs_ok (RSDirect.ArmFull.Functions.UsingAArch32 _) h32a
      cases ua with
      | true => cases h32b; rfl
      | false =>
        change (do let w__3 ← ProfilingBufferEnabled (); pure !w__3) v32 = _ at h32b
        obtain ⟨w3, _, h33a, h33b⟩ := ok_bind h32b
        have hregs : v32.regs = u.regs := by rw [hr32, hr30, hr2, hr1]
        have hpmb : _get_PMBLIMITR_EL1_Type_E (Register.PMBLIMITR_EL1.get v32.regs) = 0#1 := by
          rw [hregs]; exact oel0_speOff hs
        have hw3 := pbe_false v32 hpmb _ _ h33a
        subst hw3; cases h33b; rfl
  subst hw4
  cases h; rfl

/-- The rule `Origins/Gen.lean` uses for `StatisticalProfilingEnabled () >>= k` from `OEL0`. -/
theorem orig_speOff_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hq : Orig OEL0 OEL0 (StatisticalProfilingEnabled () : M Bool))
    (hmrk : ∀ b : Bool, MemReify (k b))
    (hk : Orig OEL0 B (k false)) :
    Orig OEL0 B ((StatisticalProfilingEnabled () : M Bool) >>= k) :=
  orig_speEnabled_bind k spe_false hq hmrk hk


/-- The `OrigS OEL0S` rule `Origins/Gen.lean` uses for `StatisticalProfilingEnabled () >>= k`. -/
theorem origS_speOff_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hq : OrigS OEL0S OEL0S OEL0S (StatisticalProfilingEnabled () : M Bool))
    (hmrk : ∀ b : Bool, MemReify (k b))
    (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((StatisticalProfilingEnabled () : M Bool) >>= k) :=
  origS_bind_post OEL0S _ k (· = false)
    (fun s m u a t hu hside h => spe_false s m u hu.2 hside a t h)
    hq hmrk (fun a ha => ha ▸ hk)

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
