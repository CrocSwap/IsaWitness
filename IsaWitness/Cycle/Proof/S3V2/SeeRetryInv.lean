/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.S3V2.SeeRetry
public import IsaWitness.Cycle.Proof.CensusSee
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.RestoreComposeMono
import IsaWitness.Cycle.Proof.S3V2.TakenInv
import IsaWitness.Base.Tools.HostRegime

@[expose] public noncomputable section
/-!
# S3 V2 `seeRetryInv_of_link` (D981, v10 `S3SeeClean` + `S3SeeRetryFinal`)

Port of v10 `IsaWitness/Std/Cycle/Proof/S3SeeClean.lean` and `S3SeeRetryFinal.lean`:
- `Prog.NoSee` / `Prog.SeeClean` (adapted to rewrite 3-arg `Prog.setRegs`) and `PrimNoSee`.
- `execInvW_set_see` (preserving `ExecInvW [.bInt .SEE] sX` across `SEE`-framed writes, C9-clean)
  and `execInvW_of_same_ev` (preserving `ExecInvW W sX` across `bumpState` / `skipState`).
- `Prog.SeeClean.execInvW` and `seeRetryInv_of_link_proved` discharging
  `S3V2Top.Facts.seeRetryInv_of_link` (`S3SeeRetryFinal.S3V2F.seeRetryInv_of_link canon`).
- `canonSeeClean_of_instance` / `nonRaiserNoSee_of_instance` / `seeRetryInv_of_instance`:
  discharges all non-raiser forms (`f ∉ SeeRetry.seeRaiserForms`) from `Forms.Api.Instance`
  via `CensusSee.seeFreeKinds` + `CensusMono.raises_mono` + `FormValid.{raiseKinds_ok,calls_ok}`,
  leaving only `RaiserSeeClean` for the 14 `seeRaiserForms`, `PrimNoSee` (call-side no-SEE, D812),
  and `SeeFramesDebugOff` (`Debug.Off` preservation under `SEE`-only writes).
-/
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Cycle.Proof

/-- A program none of whose raises (own or through a call / draw, given `PrimNoSee`) is
`Error_See`. -/
inductive Prog.NoSee : Prog → Prop where
  | done : Prog.NoSee .done
  | setRegs {g fp k} : Prog.NoSee k → Prog.NoSee (.setRegs g fp k)
  | bump {site k} : Prog.NoSee k → Prog.NoSee (.bump site k)
  | skip {ks k} : Prog.NoSee k → Prog.NoSee (.skip ks k)
  | peek {α : Type} {f : Regs → α} {k : α → Prog} :
      (∀ v, Prog.NoSee (k v)) → Prog.NoSee (.peek f k)
  | choose {α : Type} {site : Nat} {u : Undef α} {k : α → Prog} :
      (∀ v, Prog.NoSee (k v)) → Prog.NoSee (.choose site u k)
  | test {c t e} : Prog.NoSee t → Prog.NoSee e → Prog.NoSee (.test c t e)
  | call {α : Type} {c : State → Call α} {k : α → Prog} :
      (∀ s, (c s).kind ≠ .query) → (∀ v, Prog.NoSee (k v)) → Prog.NoSee (.call c k)
  | raise {e : State → exception} :
      (∀ s, IsSEE (e s) = false) → Prog.NoSee (.raise e)

/-- A program whose `Error_See` raises happen before any call, after writes to `SEE` only. -/
inductive Prog.SeeClean : Prog → Prop where
  | done : Prog.SeeClean .done
  | setRegsSee {g fp k} : (∀ s, Footprint.Frames [.bInt .SEE] (g s)) → Prog.SeeClean k →
      Prog.SeeClean (.setRegs g fp k)
  | setRegs {g fp k} : Prog.NoSee k → Prog.SeeClean (.setRegs g fp k)
  | bump {site k} : Prog.SeeClean k → Prog.SeeClean (.bump site k)
  | skip {ks k} : Prog.SeeClean k → Prog.SeeClean (.skip ks k)
  | peek {α : Type} {f : Regs → α} {k : α → Prog} :
      (∀ v, Prog.SeeClean (k v)) → Prog.SeeClean (.peek f k)
  | choose {α : Type} {site : Nat} {u : Undef α} {k : α → Prog} :
      (∀ v, Prog.SeeClean (k v)) → Prog.SeeClean (.choose site u k)
  | test {c t e} : Prog.SeeClean t → Prog.SeeClean e → Prog.SeeClean (.test c t e)
  | call {α : Type} {c : State → Call α} {k : α → Prog} :
      (∀ s, (c s).kind ≠ .query) → (∀ v, Prog.NoSee (k v)) → Prog.SeeClean (.call c k)
  | raise {e : State → exception} : Prog.SeeClean (.raise e)

/-- Model-side fact: no non-query call raises `Error_See` (v10 `S3CallNoSee.primNoSee_of`,
combining proven roots with D812 `ModelCallsNoSee`). -/
structure PrimNoSee : Prop where
  call : ∀ {α : Type} (c : Call α), c.kind ≠ .query →
    ∀ (s t : State) (e : exception), c.run s = .error (.User e) t → IsSEE e = false

/-- `[F]` bridge gap (ModelIface.Step): writing only `SEE` preserves `Debug.Off`. -/
structure SeeFramesDebugOff : Prop where
  keeps : ∀ (s : State) (g : Regs → Regs), Footprint.Frames [.bInt .SEE] g →
    Debug.Off s → Debug.Off { s with regs := g s.regs }

/-- Every case program of every witnessed form in `canon` is `Prog.SeeClean`. -/
structure CanonSeeClean (canon : InventoryWitnesses) : Prop where
  clean : ∀ (f : Form) (W : FormWitness f), canon f = some W →
    ∀ (real : Type) [SailReal real] [SailReal.Laws real]
      (c0 : Case W.spec.Fields), c0 ∈ W.spec.cases → ∀ x, Prog.SeeClean (c0.prog real x)

/-- Per-form `Prog.SeeClean` for the 14 forms in `SeeRetry.seeRaiserForms`. -/
structure RaiserSeeClean (canon : InventoryWitnesses) : Prop where
  clean : ∀ (f : Form) (W : FormWitness f), f ∈ SeeRetry.seeRaiserForms → canon f = some W →
    ∀ (real : Type) [SailReal real] [SailReal.Laws real]
      (c0 : Case W.spec.Fields), c0 ∈ W.spec.cases → ∀ x, Prog.SeeClean (c0.prog real x)

theorem see_not_mem_seeFreeKinds : RaiseKind.see ∉ CensusSee.seeFreeKinds := by decide

/-- `Raises ks` without `.see` and `Calls cs` without `.query` give `Prog.NoSee`. -/
theorem Prog.NoSee.of_raises_calls {ks : List RaiseKind} {cs : List CallKind}
    (hks : RaiseKind.see ∉ ks) (hcs : CallKind.query ∉ cs)
    {p : Prog} (h : p.Raises ks) (hC : p.Calls cs) : Prog.NoSee p := by
  induction h with
  | done => exact .done
  | setRegs _ ih => cases hC with | setRegs h => exact .setRegs (ih h)
  | bump _ ih => cases hC with | bump h => exact .bump (ih h)
  | skip _ ih => cases hC with | skip h => exact .skip (ih h)
  | peek _ ih => cases hC with | peek h => exact .peek fun v => ih v (h v)
  | choose _ ih => cases hC with | choose h => exact .choose fun v => ih v (h v)
  | test _ _ iht ihe => cases hC with | test h1 h2 => exact .test (iht h1) (ihe h2)
  | call _ ih =>
    cases hC with
    | call hk h => exact .call (fun s hq => hcs (hq ▸ hk s)) fun v => ih v (h v)
  | @raise e hr =>
    refine .raise fun s => ?_
    have h1 := hr s
    cases hE : e s <;> rw [hE] at h1 <;> first | rfl | exact absurd h1 hks

/-- Every `Prog.NoSee` program is `Prog.SeeClean`. -/
theorem Prog.SeeClean.of_noSee {p : Prog} (h : Prog.NoSee p) : Prog.SeeClean p := by
  cases h with
  | done => exact .done
  | setRegs hk => exact .setRegs hk
  | bump hk => exact .bump (Prog.SeeClean.of_noSee hk)
  | skip hk => exact .skip (Prog.SeeClean.of_noSee hk)
  | peek hk => exact .peek fun v => Prog.SeeClean.of_noSee (hk v)
  | choose hk => exact .choose fun v => Prog.SeeClean.of_noSee (hk v)
  | test ht he => exact .test (Prog.SeeClean.of_noSee ht) (Prog.SeeClean.of_noSee he)
  | call hq hk => exact .call hq hk
  | raise _ => exact .raise

private theorem undef_pure {α : Type} (u : Undef α) (hu : u.Safe) (l : ChoiceLabel) (s : State) :
    ∃ v, u.run l s = .ok v s := by
  cases u with
  | bits _ => exact ⟨_, rfl⟩
  | bool => exact ⟨_, rfl⟩
  | int => exact ⟨_, rfl⟩
  | nat => exact ⟨_, rfl⟩
  | range lo hi =>
    change lo ≤ hi at hu
    simp only [Undef.run, PreSail.undefined_range_at, hu, ↓reduceIte, bind, EStateM.bind, pure,
      EStateM.pure, PreSail.chooseAt]
    exact ⟨_, rfl⟩
  | real => exact ⟨_, rfl⟩
  | model _ => exact hu l s

private theorem run_done (s : State) : Prog.done.run s = .ok () s := rfl
private theorem run_setRegs (g : State → Regs → Regs) (fp : Footprint) (k : Prog) (s : State) :
    (Prog.setRegs g fp k).run s = k.run { s with regs := g s s.regs } := rfl
private theorem run_bump (site : Nat) (k : Prog) (s : State) :
    (Prog.bump site k).run s = k.run (bumpState site s) := rfl
private theorem run_skip (ks : Regs → List Nat) (k : Prog) (s : State) :
    (Prog.skip ks k).run s = k.run (skipState (ks s.regs) s) := by
  change (EStateM.bind (skipSites (ks s.regs)) (fun _ => k.run) s) = _
  suffices ∀ (sites : List Nat) (u : State),
      EStateM.bind (skipSites sites) (fun _ => k.run) u = k.run (skipState sites u) from
    this (ks s.regs) s
  intro sites
  induction sites with
  | nil => intro u; rfl
  | cons n ns ih => intro u; exact ih (bumpState n u)
private theorem run_peek {α : Type} (f : Regs → α) (k : α → Prog) (s : State) :
    (Prog.peek f k).run s = (k (f s.regs)).run s := rfl
private theorem run_test (c : State → Bool) (t e : Prog) (s : State) :
    (Prog.test c t e).run s = if c s then t.run s else e.run s := by
  simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  cases c s <;> rfl
private theorem run_raise (e : State → exception) (s : State) :
    (Prog.raise e).run s = .error (.User (e s)) s := rfl

/-- A `Prog.NoSee` program with `DrawsSafe` never throws an `IsSEE` exception. -/
theorem Prog.NoSee.run (hP : PrimNoSee) {p : Prog} (hp : Prog.NoSee p) : p.DrawsSafe →
    ∀ {s t : State} {e : exception}, p.run s = .error (.User e) t → IsSEE e = false := by
  induction hp with
  | done => intro _ s t e h; rw [run_done] at h; cases h
  | setRegs _ ih => intro hD s t e h; rw [run_setRegs] at h; exact ih hD h
  | bump _ ih => intro hD s t e h; rw [run_bump] at h; exact ih hD h
  | skip _ ih => intro hD s t e h; rw [run_skip] at h; exact ih hD h
  | peek _ ih => intro hD s t e h; rw [run_peek] at h; exact ih _ (hD _) h
  | @choose α site u k _ ih =>
    intro hD s t e h
    simp only [Prog.DrawsSafe] at hD
    obtain ⟨v0, hv0⟩ := undef_pure u hD.1 (nextLabel site s) (bumpState site s)
    change EStateM.bind (u.run (nextLabel site s)) (fun v => (k v).run) (bumpState site s) = _
      at h
    unfold EStateM.bind at h
    rw [hv0] at h
    exact ih v0 (hD.2 v0) h
  | test _ _ iht ihe =>
    intro hD s t e h
    simp only [Prog.DrawsSafe] at hD
    rw [run_test] at h
    split at h
    · exact iht hD.1 h
    · exact ihe hD.2 h
  | @call α c k hq _ ih =>
    intro hD s t e h
    change EStateM.bind (c s).run (fun v => (k v).run) s = _ at h
    unfold EStateM.bind at h
    cases hc : (c s).run s with
    | ok v s' => rw [hc] at h; exact ih v (hD v) h
    | error e' t' =>
      rw [hc] at h
      cases h
      exact hP.call (c s) (hq s) _ _ _ hc
  | raise he =>
    intro _ s t e h
    rw [run_raise] at h
    cases h
    exact he s

private def safeNotSEE : Loc → Bool
  | .bInt .SEE => false
  | .vlow _ => false
  | _ => true

private theorem trLocs_safeNotSEE :
    ArchFacts.translationControlLocs.all safeNotSEE = true := by decide +kernel

private theorem entryLocs_safeNotSEE :
    Iesb.entryReadLocs.all safeNotSEE = true := by decide

private def atomNotSEE : Atom → Bool
  | .sysInt .SEE _ => false
  | _ => true

private theorem kmcAtoms_notSEE :
    kernelMaintainedCfgAtoms.all atomNotSEE = true := by decide

private def setSee (r : Regs) (v : Int) : Regs :=
  { r with bank_Int := RegMap.set r.bank_Int .SEE v }

private theorem atom_holds_setSee (a : Atom) (ha : atomNotSEE a = true) (r : Regs) (v : Int) :
    a.holds (setSee r v) = a.holds r := by
  cases a with
  | sysInt k w =>
    have hne : k ≠ .SEE := by intro e; subst e; simp [atomNotSEE] at ha
    simp [Atom.holds, setSee, RegMap.set, hne]
  | _ => rfl

private theorem regMap_set_self {K : Type} [DecidableEq K] {V : Type} (m : K → V) (k : K) :
    RegMap.set m k (m k) = m := by
  funext x
  unfold RegMap.set
  split <;> simp_all

private theorem regMap_set_comm {K : Type} [DecidableEq K] {V : Type} (m : K → V)
    {k1 k2 : K} (hne : k1 ≠ k2) (v1 v2 : V) :
    RegMap.set (RegMap.set m k1 v1) k2 v2 = RegMap.set (RegMap.set m k2 v2) k1 v1 := by
  funext x
  unfold RegMap.set
  by_cases h1 : x = k1 <;> by_cases h2 : x = k2 <;> simp_all

private theorem copy_self_safe (l : Loc) (hl : safeNotSEE l = true) (r : Regs) :
    l.copy r r = r := by
  cases l with
  | vlow _ => simp [safeNotSEE] at hl
  | pstate f => cases f <;> rfl
  | field f => cases f <;> rfl
  | z i => simp [Loc.copy]
  | _ => simp [Loc.copy, regMap_set_self]

private theorem copy_comm_see (l : Loc) (hl : safeNotSEE l = true)
    (src dst : Regs) (v : Int) :
    l.copy src (setSee dst v) = setSee (l.copy src dst) v := by
  cases l with
  | vlow _ => simp [safeNotSEE] at hl
  | bInt k =>
    have hne : k ≠ .SEE := by intro e; subst e; simp [safeNotSEE] at hl
    simp only [Loc.copy, setSee]
    congr 1
    exact regMap_set_comm dst.bank_Int hne.symm v (src.bank_Int k)
  | pstate f => cases f <;> rfl
  | field f => cases f <;> rfl
  | _ => rfl

private theorem copy_src_see (l : Loc) (hl : safeNotSEE l = true)
    (src dst : Regs) (v : Int) :
    l.copy (setSee src v) dst = l.copy src dst := by
  cases l with
  | vlow _ => simp [safeNotSEE] at hl
  | bInt k =>
    have hne : k ≠ .SEE := by intro e; subst e; simp [safeNotSEE] at hl
    simp [Loc.copy, setSee, RegMap.set, hne]
  | pstate f => cases f <;> rfl
  | field f => cases f <;> rfl
  | _ => rfl

private theorem agree_see_step {ls : List Loc} (hnb : ls.all safeNotSEE = true)
    {r : Regs} (g : Regs → Regs) (hfr : Footprint.Frames [.bInt .SEE] g) :
    Agree ls r (g r) := by
  have heq : setSee (g r) (r.bank_Int .SEE) = r := hfr r
  generalize g r = r' at heq ⊢
  intro l hl
  have hnl : safeNotSEE l = true := List.all_eq_true.1 hnb l hl
  change l.copy r r' = r'
  rw [← heq, copy_src_see l hnl r' r']
  exact copy_self_safe l hnl r'

private theorem agree_see_trans {ls : List Loc} (hnb : ls.all safeNotSEE = true)
    {s r : Regs} (g : Regs → Regs) (hfr : Footprint.Frames [.bInt .SEE] g)
    (hAg : Agree ls s r) : Agree ls s (g r) := by
  have heq : setSee (g r) (r.bank_Int .SEE) = r := hfr r
  generalize g r = r' at heq ⊢
  have hgr : setSee r (r'.bank_Int .SEE) = r' := by
    rw [← heq]
    simp only [setSee]
    cases r'
    congr 1
    funext x
    unfold RegMap.set
    split <;> simp_all
  intro l hl
  have hnl : safeNotSEE l = true := List.all_eq_true.1 hnb l hl
  change l.copy s r' = r'
  rw [← hgr, copy_comm_see l hnl s r (r'.bank_Int .SEE)]
  have h0 : l.copy s r = r := hAg l hl
  rw [h0]

/-- Setting `SEE` keeps `ExecInvW [.bInt .SEE] sX`. -/
theorem execInvW_set_see
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hRCM : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    (hC2 : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hOff : SeeFramesDebugOff)
    {sX u : State} (g : Regs → Regs) (hfr : Footprint.Frames [.bInt .SEE] g)
    (hI : ExecInvW [.bInt .SEE] sX u) :
    ExecInvW [.bInt .SEE] sX { u with regs := g u.regs } := by
  have heq : setSee (g u.regs) (u.regs.bank_Int .SEE) = u.regs := hfr u.regs
  obtain ⟨⟨⟨hCER, hEF, hKMC, hIT, hCfg, hTI⟩, hAg⟩, hRes⟩ := hI
  obtain ⟨⟨hD, hUser, hCyc, hBtt⟩, hNS⟩ := (cycleExecReady_iff u).1 hCER
  have hD' : Debug.Off { u with regs := g u.regs } := hOff.keeps u g hfr hD
  have hUser' : Debug.UserCtx { u with regs := g u.regs } := by
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hUser
    rw [← heq] at u1 u2 u3 u4 u5 u6
    exact ⟨u1, u2, u3, u4, u5, u6⟩
  have hCyc' : CycleReady (g u.regs) := by
    rw [← heq] at hCyc; exact ⟨hCyc.1, hCyc.2⟩
  have hBtt' : BttNotReset (g u.regs) := by
    rw [← heq] at hBtt; exact hBtt
  have hNS' : NonSecureCycle (g u.regs) := by
    rw [← heq] at hNS; exact hNS
  have hCER' : CycleExecReady { u with regs := g u.regs } :=
    (cycleExecReady_iff _).2 ⟨⟨hD', hUser', hCyc', hBtt'⟩, hNS'⟩
  have hEF' : ExecFrame (g u.regs) := by
    rw [← heq] at hEF; exact hEF
  have hKMC' : KernelMaintainedCfg (g u.regs) := by
    rw [← heq] at hKMC
    refine ⟨fun a ha => ?_, hKMC.2, hKMC.3.congr rfl rfl rfl rfl rfl rfl, hKMC.4⟩
    have h0 := hKMC.1 a ha
    rw [atom_holds_setSee a (List.all_eq_true.1 kmcAtoms_notSEE a ha)] at h0
    exact h0
  have hIT' : Register.ShouldAdvanceIT.get (g u.regs) = false := by
    rw [← heq] at hIT; exact hIT
  have hCfg' : ∀ va, Translate.cfgAt { u with regs := g u.regs } va = Translate.cfgAt sX va :=
    fun va =>
      (hC2 u { u with regs := g u.regs } va (agree_see_step trLocs_safeNotSEE g hfr)).trans
        (hCfg va)
  have hTI' : Cycle.TakenInv sX { u with regs := g u.regs } :=
    IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_congr' rfl rfl hTI
  have hAg' : Agree Iesb.entryReadLocs sX.regs (g u.regs) :=
    agree_see_trans entryLocs_safeNotSEE g hfr hAg
  have hWd : ([.bInt .SEE] : Footprint).Pairwise Exception.Disj := List.pairwise_singleton _ _
  have hRes' : Footprint.restore [.bInt .SEE] sX.regs (g u.regs) = sX.regs :=
    hRCM.restore_trans hWd sX.regs u.regs (g u.regs) hRes (hfr u.regs)
  exact ⟨⟨⟨hCER', hEF', hKMC', hIT', hCfg', hTI'⟩, hAg'⟩, hRes'⟩

private theorem answers_same {α : Type} {q : SailM α} {s t : State} {v : α}
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags) (he : t.events = s.events)
    (h : Debug.Answers q s v) : Debug.Answers q t v :=
  fun u hu => h u ⟨hu.1.trans hr, hu.2.1.trans hm, hu.2.2.1.trans ht, hu.2.2.2.trans he⟩

private theorem execInvW_of_same_ev (hC2 : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    {W : Footprint} {sX s t : State}
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags) (he : t.events = s.events)
    (hI : ExecInvW W sX s) : ExecInvW W sX t := by
  obtain ⟨⟨⟨hCER, hEF, hKMC, hIT, hCfg, hTI⟩, hAg⟩, hRes⟩ := hI
  obtain ⟨⟨hOff, hUser, hCyc, hBtt⟩, hNS⟩ := (cycleExecReady_iff s).1 hCER
  have hOff' : Debug.Off t :=
    ⟨hr ▸ hOff.mdscr,
     ⟨let ⟨w, ha, h1, h2, h3⟩ := hOff.noHalt.edscr
      ⟨w, answers_same hr hm ht he ha, h1, h2, h3⟩,
      answers_same hr hm ht he hOff.noHalt.edeccr,
      hr ▸ hOff.noHalt.edecr⟩,
     answers_same hr hm ht he hOff.speOff,
     hr ▸ hOff.speIdle,
     hr ▸ answers_same hr hm ht he hOff.brbeOff⟩
  have hUser' : Debug.UserCtx t :=
    ⟨hr ▸ hUser.el0, hr ▸ hUser.aarch64, hr ▸ hUser.noAArch32Above,
     hr ▸ hUser.securityEncoding, hr ▸ hUser.aa64el0, hr ▸ hUser.pmuCounters⟩
  have hCER' : CycleExecReady t :=
    (cycleExecReady_iff t).2 ⟨⟨hOff', hUser', hr ▸ hCyc, hr ▸ hBtt⟩, hr ▸ hNS⟩
  have hTrAg : Agree ArchFacts.translationControlLocs s.regs t.regs := by
    intro l hl
    rw [hr]
    exact copy_self_safe l (List.all_eq_true.1 trLocs_safeNotSEE l hl) s.regs
  exact ⟨⟨⟨hCER', hr ▸ hEF, hr ▸ hKMC, hr ▸ hIT,
    fun va => (hC2 s t va hTrAg).trans (hCfg va),
    IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_congr' hm ht hTI⟩,
    hr ▸ hAg⟩, hr ▸ hRes⟩

private theorem skipState_same (ks : List Nat) (s : State) :
    (skipState ks s).regs = s.regs ∧ (skipState ks s).mem = s.mem ∧
    (skipState ks s).tags = s.tags ∧ (skipState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

/-- Any `Prog.SeeClean` program that raises `IsSEE` preserves `ExecInvW [.bInt .SEE] sX`. -/
theorem Prog.SeeClean.execInvW
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    (hC2 : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hOff : SeeFramesDebugOff)
    (hP : PrimNoSee) {sX : State} {p : Prog} (hp : Prog.SeeClean p) :
    p.DrawsSafe → ∀ {s t : State} {e : exception}, ExecInvW [.bInt .SEE] sX s →
      p.run s = .error (.User e) t → IsSEE e = true → ExecInvW [.bInt .SEE] sX t := by
  induction hp with
  | done => intro _ s t e _ h; rw [run_done] at h; cases h
  | setRegsSee hfr _ ih =>
    intro hD s t e hI h hs
    rw [run_setRegs] at h
    exact ih hD (execInvW_set_see hC2 hOff _ (hfr s) hI) h hs
  | setRegs hk =>
    intro hD s t e _ h hs
    rw [run_setRegs] at h
    exact absurd hs (by rw [hk.run hP hD h]; decide)
  | bump _ ih =>
    intro hD s t e hI h hs
    rw [run_bump] at h
    exact ih hD (execInvW_of_same_ev hC2 (s := s) (t := bumpState _ s) rfl rfl rfl rfl hI) h hs
  | @skip ks k _ ih =>
    intro hD s t e hI h hs
    rw [run_skip] at h
    have hS := skipState_same (ks s.regs) s
    exact ih hD (execInvW_of_same_ev hC2 hS.1 hS.2.1 hS.2.2.1 hS.2.2.2 hI) h hs
  | peek _ ih =>
    intro hD s t e hI h hs
    rw [run_peek] at h
    exact ih _ (hD _) hI h hs
  | @choose α site u k _ ih =>
    intro hD s t e hI h hs
    simp only [Prog.DrawsSafe] at hD
    obtain ⟨v0, hv0⟩ := undef_pure u hD.1 (nextLabel site s) (bumpState site s)
    change EStateM.bind (u.run (nextLabel site s)) (fun v => (k v).run) (bumpState site s) = _
      at h
    unfold EStateM.bind at h
    rw [hv0] at h
    exact ih v0 (hD.2 v0)
      (execInvW_of_same_ev hC2 (s := s) (t := bumpState site s) rfl rfl rfl rfl hI) h hs
  | test _ _ iht ihe =>
    intro hD s t e hI h hs
    simp only [Prog.DrawsSafe] at hD
    rw [run_test] at h
    split at h
    · exact iht hD.1 hI h hs
    · exact ihe hD.2 hI h hs
  | @call α c k hq hk =>
    intro hD s t e _ h hs
    change EStateM.bind (c s).run (fun v => (k v).run) s = _ at h
    unfold EStateM.bind at h
    cases hc : (c s).run s with
    | ok v s' =>
      rw [hc] at h
      exact absurd hs (by rw [(hk v).run hP (hD v) h]; decide)
    | error e' t' =>
      rw [hc] at h
      cases h
      exact absurd hs (by rw [hP.call (c s) (hq s) _ _ _ hc]; decide)
  | raise =>
    intro _ s t e hI h _
    rw [run_raise] at h
    cases h
    exact hI

/-- **S3 V2 `seeRetryInv_of_link`** (v10 `S3SeeRetryFinal.seeRetryInv_of_link`):
discharges `S3V2Top.Facts.seeRetryInv_of_link` for `canon` from `PrimNoSee`,
`SeeFramesDebugOff`, and `CanonSeeClean canon`. -/
theorem seeRetryInv_of_link_proved (canon : InventoryWitnesses)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    (hC2 : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hOff : SeeFramesDebugOff)
    (hP : PrimNoSee)
    (hClean : CanonSeeClean canon) :
    IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal.S3V2F.seeRetryInv_of_link canon := by
  intro inv link hDraws real _ _ w sX sExec d0 c0 e _hcl hc0 _hctx hrun hsee hEI
  have hcl := hClean.clean d0.form d0.witness (link d0.form d0.witness d0.inInv) real c0 hc0
    d0.fields
  have hds := hDraws d0.form d0.witness d0.inInv real c0 hc0 d0.fields
  exact hcl.execInvW hC2 hOff hP hds ⟨hEI, hRA.restore_self [.bInt .SEE] sX.regs⟩ hrun hsee

/-- Every non-raiser form in a `Forms.Api.Instance` whose `FormData` avoids `.see` raises and
`.query` calls has `Prog.NoSee` on every case program. -/
theorem nonRaiser_prog_noSee {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V)
    (hSeeFree : ∀ f d, I.data f = some d → f ∉ SeeRetry.seeRaiserForms →
      ∀ k ∈ d.raiseKinds, k ∈ CensusSee.seeFreeKinds)
    (hNoQuery : ∀ f d, I.data f = some d → f ∉ SeeRetry.seeRaiserForms →
      CallKind.query ∉ d.calls)
    {f : Form} {W : FormWitness f} (hW : I.inventory f = some W)
    (hNR : f ∉ SeeRetry.seeRaiserForms)
    (real : Type) [SailReal real]
    (c0 : Case W.spec.Fields) (hc0 : c0 ∈ W.spec.cases) (x : W.spec.Fields) :
    Prog.NoSee (c0.prog real x) := by
  unfold IsaWitness.Forms.Api.Instance.inventory at hW
  split at hW
  · rename_i d hd
    cases hW
    have hv := I.valid f d hd
    have hR : (c0.prog real x).Raises CensusSee.seeFreeKinds :=
      IsaWitness.Cycle.Proof.CensusMono.raises_mono (hSeeFree f d hd hNR)
        (hv.raiseKinds_ok c0 hc0 real x)
    have hC : (c0.prog real x).Calls d.calls := hv.calls_ok c0 hc0 real x
    exact Prog.NoSee.of_raises_calls see_not_mem_seeFreeKinds (hNoQuery f d hd hNR) hR hC
  · cases hW

/-- Discharges `SeeRetry.NonRaiserNoSee I.inventory` from `PrimNoSee` + pure `FormData` checks. -/
theorem nonRaiserNoSee_of_instance {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V)
    (hP : PrimNoSee)
    (hSeeFree : ∀ f d, I.data f = some d → f ∉ SeeRetry.seeRaiserForms →
      ∀ k ∈ d.raiseKinds, k ∈ CensusSee.seeFreeKinds)
    (hNoQuery : ∀ f d, I.data f = some d → f ∉ SeeRetry.seeRaiserForms →
      CallKind.query ∉ d.calls) :
    SeeRetry.NonRaiserNoSee I.inventory :=
  ⟨fun real _ _ _ _ hW hNR _ c0 hc0 x _ _ hDS hrun =>
    (nonRaiser_prog_noSee I hSeeFree hNoQuery hW hNR real c0 hc0 x).run hP hDS hrun⟩

/-- Discharges `CanonSeeClean I.inventory` for all non-raiser forms via `CensusSee.seeFreeKinds`,
leaving only `RaiserSeeClean I.inventory` for the 14 `SeeRetry.seeRaiserForms`. -/
theorem canonSeeClean_of_instance {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V)
    (hSeeFree : ∀ f d, I.data f = some d → f ∉ SeeRetry.seeRaiserForms →
      ∀ k ∈ d.raiseKinds, k ∈ CensusSee.seeFreeKinds)
    (hNoQuery : ∀ f d, I.data f = some d → f ∉ SeeRetry.seeRaiserForms →
      CallKind.query ∉ d.calls)
    (hRaisers : RaiserSeeClean I.inventory) :
    CanonSeeClean I.inventory :=
  ⟨fun f W hW real _ _ c0 hc0 x => by
    by_cases hmem : f ∈ SeeRetry.seeRaiserForms
    · exact hRaisers.clean f W hmem hW real c0 hc0 x
    · exact Prog.SeeClean.of_noSee
        (nonRaiser_prog_noSee I hSeeFree hNoQuery hW hmem real c0 hc0 x)⟩

/-- **S3 V2 `seeRetryInv_of_link` for `I.inventory`**: discharges all non-raiser forms from
`Forms.Api.Instance`, leaving `PrimNoSee`, `SeeFramesDebugOff`, the two pure `FormData` checks,
and `RaiserSeeClean` for the 14 `seeRaiserForms`. -/
theorem seeRetryInv_of_instance {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    (hC2 : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hOff : SeeFramesDebugOff)
    (hP : PrimNoSee)
    (hSeeFree : ∀ f d, I.data f = some d → f ∉ SeeRetry.seeRaiserForms →
      ∀ k ∈ d.raiseKinds, k ∈ CensusSee.seeFreeKinds)
    (hNoQuery : ∀ f d, I.data f = some d → f ∉ SeeRetry.seeRaiserForms →
      CallKind.query ∉ d.calls)
    (hRaisers : RaiserSeeClean I.inventory) :
    IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal.S3V2F.seeRetryInv_of_link I.inventory :=
  seeRetryInv_of_link_proved I.inventory hC2 hOff hP
    (canonSeeClean_of_instance I hSeeFree hNoQuery hRaisers)

end IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
