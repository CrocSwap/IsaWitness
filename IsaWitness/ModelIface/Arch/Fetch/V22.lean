/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Kit.UserView

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# UserView v2.2 (additive): branch-target state and the fetch view

v2.1 erased `PSTATE.BTYPE` under a `GP = 0` premise and had no instruction-fetch view. The
liftability run over
the ledger (2026-12-04, finding F3) shows every form reads `PSTATE.BTYPE` and the current page's
guarded bit, and
fetch uses fetch permission (finding F1: an execute-only page is fetchable but not readable). v2.2
adds, without
changing `UserRegs`, `UserView`, `proj` or any v2.1 consumer:
* `projBtype`: `PSTATE.BTYPE` at EL0, `SPSR_ELx[11:10]` at a handling level (the same convention as
NZCV);
* `el0FetchByte?`: the byte an EL0 instruction fetch of `va` returns (fetch permission, through
`Translate`);
* `el0FetchGuarded?`: the guarded-page bit (GP) of the leaf an EL0 fetch of `va` reaches;
* `UserViewX extends UserView` and `projX`, with `(projX m).toUserView = proj m`.

`none` from a view means NO CLAIM, not "faults": e.g. on a Device-memory fetch the model may fault
or execute (by
oracle), and the views make no claim there.

Open obligations (shadow rule), beside the v2.1 read-byte one; both rest on `TranslateEquiv`:
* `FetchBytesOpen`: the fetch view's word is the model's 4-byte instruction read;
* `GuardedOpen`: the guarded view is what the model writes to `InGuardedPage`.
`okGuarded_leaf` (proved): a defined guarded view is bit 50 (GP) of the reached leaf descriptor.

Consumer notes: on an exception entry the model picks `SPSR_ELx.BTYPE` by oracle (the old value or
0), so OS
contracts and the IM must not assume a value of `projBtype` at a handling level without a premise.
`projBtype` is
faithful only with FEAT_BTI (GB10 implements it).
-/

namespace IsaWitness.Std.UserView
open ArmFull
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
set_option autoImplicit false




omit hMF in
/-- The guarded-page bit (GP) of the leaf an EL0 instruction fetch of `va` reaches; `none`: no
  claim. -/
noncomputable def el0FetchGuarded? (s : State) (va : BitVec 64) : Option Bool := do
  let c ← cfgAt s va
  okGuarded (translate c (memOf s) fetchAccess va)

omit hMF in
/-- `PSTATE.BTYPE` at EL0; `SPSR_ELx[11:10]` at a handling level. -/
def projBtype (m : State) : BitVec 2 :=
  if m.regs.PSTATE.EL == 0#2 then m.regs.PSTATE.BTYPE else (spsrAt m.regs).extractLsb' 10 2

/-! ## The guarded bit is the leaf's GP bit (reviewer's lemmas) -/

theorem okGuarded_some (r : Result) (g : Bool) (h : okGuarded r = some g) :
    ∃ x ∈ r.alts, ∃ pa at' nG, x.outcome = .ok pa at' nG g := by
  unfold okGuarded at h
  split at h
  · rename_i heq; cases h; rw [heq]; exact ⟨_, List.mem_singleton_self _, _, _, _, rfl⟩
  · cases h

theorem translate_ok_gp (c : Cfg) (m : PhysMem) (a : Access) (va : BitVec 64) :
    ∀ x ∈ (translate c m a va).alts, ∀ pa at' nG gp, x.outcome = .ok pa at' nG gp →
      ∃ l ad d t, (translate c m a va).leaf = some (l, ad, d, t) ∧ d.getLsbD 50 = gp := by
  intro x hx pa at' nG gp hxo
  unfold translate at hx ⊢
  split at hx
  · simp at hx; subst hx; cases hxo
  · rename_i hn
    simp only [hn] at ⊢
    revert hx
    generalize c.walkFrom m va 4 c.startLevel c.tableBase0 {} = p
    obtain ⟨reads, w⟩ := p
    cases w with
    | error e => obtain ⟨k, l⟩ := e; intro hx; simp at hx; subst hx; cases hxo
    | ok v =>
      obtain ⟨l, ad, d, t⟩ := v
      intro hx
      refine ⟨l, ad, d, t, rfl, ?_⟩
      simp only at hx
      repeat' (split at hx)
      all_goals
        simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
            List.cons_append,
          List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      all_goals repeat' (obtain hx | hx := hx)
      all_goals (try subst hx)
      all_goals (first | cases hxo
                       | (simp only [Outcome.ok.injEq] at hxo; obtain ⟨-, -, -, rfl⟩ := hxo))
      all_goals exact (BitVec.testBit_toNat d).symm

/-- A defined guarded view is bit 50 (GP) of the leaf descriptor the walk reached. -/
theorem okGuarded_leaf (c : Cfg) (m : PhysMem) (a : Access) (va : BitVec 64) (g : Bool)
    (h : okGuarded (translate c m a va) = some g) :
    ∃ l ad d t, (translate c m a va).leaf = some (l, ad, d, t) ∧ d.getLsbD 50 = g := by
  obtain ⟨x, hx, pa, at', nG, hxo⟩ := okGuarded_some _ g h
  exact translate_ok_gp c m a va x hx pa at' nG g hxo

/-! ## The fetch word and the open obligations -/


omit hMF in
/-- The guarded bit of the fetched leaf (`false` where the view makes no claim). -/
noncomputable def fetchGuarded (s : State) (va : BitVec 64) : Bool := (el0FetchGuarded? s va).getD
    false


open ArmFull.Functions Sail in
omit hMF in
/-- **OPEN** (rests on `TranslateEquiv`): where the fetch view answers, the model's fetch returns
  that word. -/
def FetchBytesOpen : Prop :=
  ∀ (s : State), FetchReady s → ∀ w, fetchWord? s s.regs._PC = some w →
    ∃ t : State, (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) t

open ArmFull.Functions Sail in
omit hMF in
/-- **OPEN** (rests on `TranslateEquiv`): after a successful fetch the model's `InGuardedPage` is
the guarded
view. -/
def GuardedOpen : Prop :=
  ∀ (s : State), FetchReady s → ∀ w (t : State), fetchWord? s s.regs._PC = some w →
    (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) t →
    el0FetchGuarded? s s.regs._PC = some (t.regs.bank_Bool .InGuardedPage)

omit hMF in
/-- The v2.2 user view: v2.1 plus branch-target state and the fetch view. -/
structure UserViewX extends UserView where
  btype : BitVec 2
  fetch : BitVec 64 → Option (BitVec 8)
  guarded : BitVec 64 → Option Bool

omit hMF in
/-- The v2.2 projection. -/
noncomputable def projX (m : State) : UserViewX :=
  { toUserView := proj m, btype := projBtype m, fetch := el0FetchByte? m, guarded :=
      el0FetchGuarded? m }

theorem projX_toUserView (m : State) : (projX m).toUserView = proj m := rfl

theorem projBtype_congr {m1 m2 : State} (h : m1.regs = m2.regs) : projBtype m1 = projBtype m2 := by
  unfold projBtype; rw [h]

theorem projBtype_el0 {m : State} (h : m.regs.PSTATE.EL = 0#2) : projBtype m = m.regs.PSTATE.BTYPE
    := by
  simp [projBtype, h]

end IsaWitness.Std.UserView

