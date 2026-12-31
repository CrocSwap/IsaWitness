/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Check
public import IsaWitness.Std.MemModel.Theorems

/-!
# Kernel-Checked Litmus Smoke Tests (M4)

Proves canonical Armv8/v9 EL0 litmus outcomes directly against `Cat.Consistent`
(zero `sorry`, zero `native_decide`, standard axioms only, ~2 s under `-M12288`):

1. `co_ww_ok_allowed`     : `CoWW` consistent execution (Check + `decide`)
2. `co_ww_bad_forbidden`  : `CoWW` inverted `co` (Check + `decide`)
3. `co_rw_bad_forbidden`  : `CoRW` reading `po`-later write (Check + `decide`)
4. `mp_dmb_forbidden`     : `MP+dmb.sys` forbids `r0=1, r1=0` (direct `ob` cycle)
5. `mp_rel_acq_forbidden` : `MP+rel+acq` (`STLR`/`LDAR`) forbids `r0=1, r1=0` (direct `ob` cycle)
6. `corr_forbidden`       : `CoRR` forbids `r0=2, r1=1` (via `Theorems.coherence_rr_ext`)
-/
namespace IsaWitness.Std.MemModel.Litmus

set_option autoImplicit false
@[expose] public section

def addrX : Addr := 0x1000#64
def addrY : Addr := 0x1008#64

def mkInitW (a : Addr) : Event :=
  { kind := .write, isInit := true, tid := none, loc := some a, val := 0#64 }

def mkW (t : ThreadId) (a : Addr) (v : BitVec 64) (inst : InstId)
    (rel : Bool := false) : Event :=
  { kind := .write, isRelease := rel, tid := some t, loc := some a, val := v, instId := inst }

def mkR (t : ThreadId) (a : Addr) (v : BitVec 64) (inst : InstId)
    (acq : Bool := false) : Event :=
  { kind := .read, isAcquire := acq, tid := some t, loc := some a, val := v, instId := inst }

def mkDmb (t : ThreadId) (inst : InstId) : Event :=
  { kind := .barrier .dmbFull, tid := some t, instId := inst }

def relOfPairs {n : Nat} (ps : List (Nat × Nat)) : BRel n :=
  BRel.ofFn (fun i j => ps.any (fun p => p.1 == i.val && p.2 == j.val))

def emptyExec {n : Nat} (evs : Fin n → Event) (po rf co : List (Nat × Nat)) : FinExec n :=
  { ev := evs
  , po := relOfPairs po
  , rf := relOfPairs rf
  , co := relOfPairs co
  , rmw := brEmpty
  , amo := brEmpty
  , lxsx := brEmpty
  , sm := brEmpty
  , iicoData := brEmpty
  , iicoCtrl := brEmpty
  , iicoOrder := brEmpty
  }

/-! ## 1-3. Kernel `decide` tests via `Check.checkConsistent` -/

/-- `CoWW` consistent: `0=T0:W(x,1), 1=T0:W(x,2)` with `po(0,1), co(0,1)`. -/
def coWWOk : FinExec 2 :=
  emptyExec
    (fun i => match i.val with
      | 0 => mkW 0 addrX 1#64 0
      | _ => mkW 0 addrX 2#64 1)
    [(0, 1)] [] [(0, 1)]

theorem co_ww_ok_allowed : Cat.Consistent Variant.el0Default coWWOk.toCandidateExec :=
  Check.checkConsistent_sound Variant.el0Default coWWOk (by decide)

/-- `CoWW` inconsistent: `0=T0:W(x,1), 1=T0:W(x,2)` with `po(0,1), co(1,0)`. -/
def coWWBad : FinExec 2 :=
  emptyExec
    (fun i => match i.val with
      | 0 => mkW 0 addrX 1#64 0
      | _ => mkW 0 addrX 2#64 1)
    [(0, 1)] [] [(1, 0)]

theorem co_ww_bad_forbidden : ¬ Cat.Consistent Variant.el0Default coWWBad.toCandidateExec :=
  Check.checkConsistent_refute Variant.el0Default coWWBad (by decide)

/-- `CoRW` inconsistent: `0=T0:R(x,1), 1=T0:W(x,1)` with `po(0,1), rf(1,0)`. -/
def coRWBad : FinExec 2 :=
  emptyExec
    (fun i => match i.val with
      | 0 => mkR 0 addrX 1#64 0
      | _ => mkW 0 addrX 1#64 1)
    [(0, 1)] [(1, 0)] []

theorem co_rw_bad_forbidden : ¬ Cat.Consistent Variant.el0Default coRWBad.toCandidateExec :=
  Check.checkConsistent_refute Variant.el0Default coRWBad (by decide)

/-! ## 4. MP+dmb.sys: `r0=1, r1=0` is FORBIDDEN -/

def mpDmb : FinExec 8 :=
  emptyExec
    (fun i => match i.val with
      | 0 => mkInitW addrX
      | 1 => mkInitW addrY
      | 2 => mkW 0 addrX 1#64 0
      | 3 => mkDmb 0 1
      | 4 => mkW 0 addrY 1#64 2
      | 5 => mkR 1 addrY 1#64 0
      | 6 => mkDmb 1 1
      | _ => mkR 1 addrX 0#64 2)
    [(2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)]
    [(4, 5), (0, 7)]
    [(0, 2), (1, 4)]

theorem mp_dmb_forbidden : ¬ Cat.Consistent Variant.el0Default mpDmb.toCandidateExec := by
  intro hc
  have h24 : Cat.ob Variant.el0Default mpDmb.toCandidateExec ⟨2, by omega⟩ ⟨4, by omega⟩ := by
    apply Theorems.ob_of_hwReqs; left; apply TransGen.single; left; apply TransGen.single
    right; right; right; left; left; left
    exact ⟨⟨4, by omega⟩, ⟨⟨3, by omega⟩, ⟨⟨3, by omega⟩,
      ⟨⟨2, by omega⟩, ⟨rfl, Or.inl ⟨by rfl, by rfl⟩⟩, by rfl⟩, ⟨rfl, by rfl⟩⟩, by rfl⟩,
      ⟨rfl, Or.inl ⟨by rfl, by rfl⟩⟩⟩
  have h45 : Cat.ob Variant.el0Default mpDmb.toCandidateExec ⟨4, by omega⟩ ⟨5, by omega⟩ := by
    apply Theorems.ob_of_obs; left
    refine ⟨⟨5, by omega⟩, Or.inl ⟨⟨5, by omega⟩,
      ⟨⟨4, by omega⟩, ⟨rfl, ⟨by rfl, by rfl⟩⟩, ⟨by rfl, ?_⟩⟩, ⟨rfl, ⟨by rfl, by rfl⟩⟩⟩, Or.inr rfl⟩
    intro h; exact Nat.noConfusion (Option.some.inj h.2)
  have h57 : Cat.ob Variant.el0Default mpDmb.toCandidateExec ⟨5, by omega⟩ ⟨7, by omega⟩ := by
    apply Theorems.ob_of_hwReqs; left; apply TransGen.single; left; apply TransGen.single
    right; right; right; left; left; left
    exact ⟨⟨7, by omega⟩, ⟨⟨6, by omega⟩, ⟨⟨6, by omega⟩,
      ⟨⟨5, by omega⟩, ⟨rfl, Or.inl ⟨by rfl, by rfl⟩⟩, by rfl⟩, ⟨rfl, by rfl⟩⟩, by rfl⟩,
      ⟨rfl, Or.inl ⟨by rfl, by rfl⟩⟩⟩
  have h72 : Cat.ob Variant.el0Default mpDmb.toCandidateExec ⟨7, by omega⟩ ⟨2, by omega⟩ := by
    apply Theorems.ob_of_obs; left
    refine ⟨⟨2, by omega⟩, Or.inr ⟨⟨2, by omega⟩,
      ⟨⟨7, by omega⟩, ⟨rfl, ⟨by rfl, by rfl⟩⟩, ⟨Or.inl ⟨⟨0, by omega⟩, by rfl, by rfl⟩, ?_⟩⟩,
      ⟨rfl, ⟨by rfl, by rfl⟩⟩⟩, Or.inr rfl⟩
    intro h; exact Nat.noConfusion (Option.some.inj h.2)
  exact Theorems.ob_asymm hc (Theorems.ob_trans h24 (Theorems.ob_trans h45 h57)) h72

/-! ## 5. MP+rel+acq (`STLR`/`LDAR`): `r0=1, r1=0` is FORBIDDEN -/

def mpRelAcq : FinExec 6 :=
  emptyExec
    (fun i => match i.val with
      | 0 => mkInitW addrX
      | 1 => mkInitW addrY
      | 2 => mkW 0 addrX 1#64 0
      | 3 => mkW 0 addrY 1#64 1 (rel := true)
      | 4 => mkR 1 addrY 1#64 0 (acq := true)
      | _ => mkR 1 addrX 0#64 1)
    [(2, 3), (4, 5)]
    [(3, 4), (0, 5)]
    [(0, 2), (1, 3)]

theorem mp_rel_acq_forbidden : ¬ Cat.Consistent Variant.el0Default mpRelAcq.toCandidateExec := by
  intro hc
  have h23 : Cat.ob Variant.el0Default mpRelAcq.toCandidateExec ⟨2, by omega⟩ ⟨3, by omega⟩ := by
    apply Theorems.ob_of_hwReqs; left; apply TransGen.single; left; apply TransGen.single
    right; right; right; right; right; right
    exact ⟨⟨3, by omega⟩, ⟨⟨2, by omega⟩, ⟨rfl, Or.inl ⟨by rfl, by rfl⟩⟩, by rfl⟩,
      ⟨rfl, ⟨⟨by rfl, by rfl⟩, by rfl⟩⟩⟩
  have h34 : Cat.ob Variant.el0Default mpRelAcq.toCandidateExec ⟨3, by omega⟩ ⟨4, by omega⟩ := by
    apply Theorems.ob_of_obs; left
    refine ⟨⟨4, by omega⟩, Or.inl ⟨⟨4, by omega⟩,
      ⟨⟨3, by omega⟩, ⟨rfl, ⟨by rfl, by rfl⟩⟩, ⟨by rfl, ?_⟩⟩, ⟨rfl, ⟨by rfl, by rfl⟩⟩⟩, Or.inr rfl⟩
    intro h; exact Nat.noConfusion (Option.some.inj h.2)
  have h45 : Cat.ob Variant.el0Default mpRelAcq.toCandidateExec ⟨4, by omega⟩ ⟨5, by omega⟩ := by
    apply Theorems.ob_of_hwReqs; left; apply TransGen.single; left; apply TransGen.single
    right; right; right; right; right; left
    exact ⟨⟨5, by omega⟩, ⟨⟨4, by omega⟩, ⟨rfl, Or.inl ⟨⟨by rfl, by rfl⟩, by rfl⟩⟩, by rfl⟩,
      ⟨rfl, Or.inl ⟨by rfl, by rfl⟩⟩⟩
  have h52 : Cat.ob Variant.el0Default mpRelAcq.toCandidateExec ⟨5, by omega⟩ ⟨2, by omega⟩ := by
    apply Theorems.ob_of_obs; left
    refine ⟨⟨2, by omega⟩, Or.inr ⟨⟨2, by omega⟩,
      ⟨⟨5, by omega⟩, ⟨rfl, ⟨by rfl, by rfl⟩⟩, ⟨Or.inl ⟨⟨0, by omega⟩, by rfl, by rfl⟩, ?_⟩⟩,
      ⟨rfl, ⟨by rfl, by rfl⟩⟩⟩, Or.inr rfl⟩
    intro h; exact Nat.noConfusion (Option.some.inj h.2)
  exact Theorems.ob_asymm hc (Theorems.ob_trans h23 (Theorems.ob_trans h34 h45)) h52

/-! ## 6. CoRR: `r0=2, r1=1` is FORBIDDEN -/

def coRRBad : FinExec 5 :=
  emptyExec
    (fun i => match i.val with
      | 0 => mkInitW addrX
      | 1 => mkW 0 addrX 1#64 0
      | 2 => mkW 0 addrX 2#64 1
      | 3 => mkR 1 addrX 2#64 0
      | _ => mkR 1 addrX 1#64 1)
    [(1, 2), (3, 4)]
    [(2, 3), (1, 4)]
    [(0, 1), (0, 2), (1, 2)]

theorem corr_forbidden : ¬ Cat.Consistent Variant.el0Default coRRBad.toCandidateExec := by
  intro hc
  have hloc : Cat.sameLoc Variant.el0Default coRRBad.toCandidateExec
      ⟨3, by omega⟩ ⟨4, by omega⟩ := by
    left
    refine ⟨⟨4, by omega⟩, ⟨⟨3, by omega⟩, ⟨rfl, ⟨Or.inl (Or.inl (by rfl)), ?_⟩⟩, by rfl⟩,
      ⟨rfl, ⟨Or.inl (Or.inl (by rfl)), ?_⟩⟩⟩
    · intro h; exact Bool.noConfusion h.1
    · intro h; exact Bool.noConfusion h.1
  have hext1 : coRRBad.toCandidateExec.extRel ⟨2, by omega⟩ ⟨3, by omega⟩ := by
    intro h; exact Nat.noConfusion (Option.some.inj h.2)
  have hext2 : coRRBad.toCandidateExec.extRel ⟨4, by omega⟩ ⟨2, by omega⟩ := by
    intro h; exact Nat.noConfusion (Option.some.inj h.2)
  exact Theorems.coherence_rr_ext hc (r₁ := ⟨3, by omega⟩) (r₂ := ⟨4, by omega⟩)
    (w₁ := ⟨2, by omega⟩) (w₂ := ⟨1, by omega⟩)
    ⟨by rfl, by rfl⟩ ⟨by rfl, by rfl⟩ ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩ ⟨by rfl, by rfl⟩ (fun h => Bool.noConfusion h) (by rfl) hloc (by rfl) hext1
    (by rfl) (by rfl) hext2

end
end IsaWitness.Std.MemModel.Litmus
