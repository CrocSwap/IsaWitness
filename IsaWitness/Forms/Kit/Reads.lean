/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Common.Data4
public import IsaWitness.Forms.ScalarFP.Data2
public meta import Lean

/-!
# `IsaWitness.Forms.Kit.Reads`: generic `reads_ok` combinators + `rd_walk` tactic (D909)

Closes `reads_ok : d.AllProgs (·.Reads d.reads)` for all 490 `ExecSpec`-based forms
(`BtiStep.cases`, `FieldReadyBtiStep.cases`, `RealBtiStep.cases`, `GuardedBtiStep.cases`)
in one lemma per builder, and provides `rd_rule` / `rd_walk` for the 124 `ScalarFP`
`RealEndOfDecode` forms and 160 `EodCases` forms.
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Kit.Reads
open IsaWitness.Std IsaWitness.ModelIface IsaWitness.Forms.Impl

public section

private theorem allProgs_two {f : Form} {d : FormData f} {c1 c2 : Case d.Fields}
    (hc : d.cases = [c1, c2])
    (h1 : ∀ (real : Type) [Model.SailReal real] (x : d.Fields), (c1.prog real x).Reads d.reads)
    (h2 : ∀ (real : Type) [Model.SailReal real] (x : d.Fields), (c2.prog real x).Reads d.reads) :
    d.AllProgs (·.Reads d.reads) := by
  intro c hmem real _ x
  rw [hc] at hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact h1 real x
  · rcases List.mem_cons.mp hmem with rfl | hmem
    · exact h2 real x
    · nomatch hmem

/-- Generic `reads_ok` for `BtiStep.cases` (448 forms). -/
theorem btiStep_reads {f : Form} {d : FormData f}
    (E : BtiStep.ExecSpec d.Fields) (see : Int) (ks : List Nat)
    (hc : d.cases = BtiStep.cases E see ks) (hr : d.reads = E.reads) :
    d.AllProgs (·.Reads d.reads) := by
  refine allProgs_two hc (fun _ _ x => ?_) (fun _ _ x => ?_)
  · rw [hr]
    exact BtiStep.prefix_reads see ks _ (E.prog_reads x)
  · rw [hr]
    exact BtiStep.prefix_reads see ks _ (EodCases.eodW_reads E.bti_reads true (E.prog_reads x))

/-- Generic `reads_ok` for `FieldReadyBtiStep.cases` (26 forms). -/
theorem fieldReadyBtiStep_reads {f : Form} {d : FormData f}
    (E : BtiStep.ExecSpec d.Fields) (see : Int) (sites : d.Fields → List Nat)
    (hc : d.cases = FieldReadyBtiStep.cases E see sites) (hr : d.reads = E.reads) :
    d.AllProgs (·.Reads d.reads) := by
  refine allProgs_two hc (fun _ _ x => ?_) (fun _ _ x => ?_)
  · rw [hr]
    exact BtiStep.prefix_reads see (sites x) _ (E.prog_reads x)
  · rw [hr]
    exact BtiStep.prefix_reads see (sites x) _
      (EodCases.eodW_reads E.bti_reads true (E.prog_reads x))

/-- Generic `reads_ok` for `RealBtiStep.cases` (9 forms). -/
theorem realBtiStep_reads {f : Form} {d : FormData f}
    (E : RealBtiStep.ExecSpec d.Fields) (see : Int) (ks : List Nat)
    (hc : d.cases = RealBtiStep.cases E see ks) (hr : d.reads = E.reads) :
    d.AllProgs (·.Reads d.reads) := by
  refine allProgs_two hc (fun real _ x => ?_) (fun real _ x => ?_)
  · rw [hr]
    exact BtiStep.prefix_reads see ks _ ((E.forCarrier real).prog_reads x)
  · rw [hr]
    exact BtiStep.prefix_reads see ks _
      (EodCases.eodW_reads (E.forCarrier real).bti_reads true ((E.forCarrier real).prog_reads x))

/-- Generic `reads_ok` for `GuardedBtiStep.cases` (7 forms). -/
theorem guardedBtiStep_reads {f : Form} {d : FormData f}
    (E : BtiStep.ExecSpec d.Fields) (reject : d.Fields → Bool) (see : Int) (ks : List Nat)
    (hc : d.cases = GuardedBtiStep.cases E reject see ks) (hr : d.reads = E.reads) :
    d.AllProgs (·.Reads d.reads) := by
  refine allProgs_two hc (fun _ _ x => ?_) (fun _ _ x => ?_)
  · rw [hr]
    apply BtiStep.prefix_reads
    cases reject x
    · exact E.prog_reads x
    · exact .raise (fun _ _ _ => rfl)
  · rw [hr]
    apply BtiStep.prefix_reads
    cases reject x
    · exact EodCases.eodW_reads E.bti_reads true (E.prog_reads x)
    · exact .raise (fun _ _ _ => rfl)

/-- Reduction for `EodCases.cases` (160 forms). -/
theorem eodCases_reads {f : Form} {d : FormData f}
    (D : Bool → d.Fields → Prog) (see : Int) (ks : List Nat)
    (hc : d.cases = EodCases.cases D see ks)
    (hD : ∀ b x, (D b x).Reads d.reads) :
    d.AllProgs (·.Reads d.reads) :=
  allProgs_two hc (fun _ _ x => BtiStep.prefix_reads see ks _ (hD false x))
    (fun _ _ x => BtiStep.prefix_reads see ks _ (hD true x))

/-- Reduction for `Forms.ScalarFP.Sign.RealEndOfDecode.cases` (124 forms). -/
theorem realEndOfDecode_reads {f : Form} {d : FormData f}
    (D : Forms.ScalarFP.Sign.RealEndOfDecode.Program d.Fields) (see : Int)
    (hc : d.cases = Forms.ScalarFP.Sign.RealEndOfDecode.cases D see)
    (hD : ∀ (real : Type) [Model.SailReal real] (b : Bool) (x : d.Fields),
      (D real b x).Reads d.reads) :
    d.AllProgs (·.Reads d.reads) :=
  allProgs_two hc (fun real _ x => BtiStep.prefix_reads see [] _ (hD real false x))
    (fun real _ x => BtiStep.prefix_reads see [] _ (hD real true x))

/-- Unwrap `Case.prog (Case.ofLawful ctx p fb) real x` for `Prog.Reads`. -/
theorem caseOfLawful_reads {F : Type} {ls : List Loc} {ctx : List Atom}
    {p : (real : Type) → [Model.SailReal real] → [Model.SailReal.Laws real] → F → Prog}
    {fb : Prog} (real : Type) [Model.SailReal real] (x : F)
    (h : ∀ [Model.SailReal.Laws real], (p real x).Reads ls)
    (hfb : fb.Reads ls) :
    ((Case.ofLawful ctx p fb).prog real x).Reads ls := by
  unfold Case.ofLawful
  dsimp only
  split
  · exact h
  · exact hfb

theorem test_featureAt_reads {ls : List Loc} (feat : Model.Feature)
    (hfeat : Loc.field .FeatureImpl ∈ ls) {t e : Prog}
    (ht : t.Reads ls) (he : e.Reads ls) :
    (Prog.test (fun s => featureAt s.regs feat) t e).Reads ls :=
  .test (fun _ _ h => FeatureGate.feature_agree feat h hfeat) ht he

theorem test_featureAt_and_reads {ls : List Loc} (feat : Model.Feature) (b : Bool)
    (hfeat : Loc.field .FeatureImpl ∈ ls) {t e : Prog}
    (ht : t.Reads ls) (he : e.Reads ls) :
    (Prog.test (fun s => featureAt s.regs feat && b) t e).Reads ls :=
  .test (fun _ _ h => by rw [FeatureGate.feature_agree feat h hfeat]) ht he

theorem call_const_reads {ls : List Loc} {α : Type} (c : Call α) {k : α → Prog}
    (hk : ∀ v, (k v).Reads ls) : (Prog.call (fun _ => c) k).Reads ls :=
  .call (fun _ _ _ => rfl) hk

theorem raise_const_reads {ls : List Loc} (ex : Model.exception) :
    (Prog.raise (fun _ => ex)).Reads ls :=
  .raise (fun _ _ _ => rfl)

theorem reads_mono {ls ls' : List Loc} {p : Prog} (hsub : ∀ l ∈ ls, l ∈ ls') (hp : p.Reads ls) :
    p.Reads ls' := by
  induction hp with
  | done => exact .done
  | setRegs hg _ ih =>
    exact .setRegs (fun s s' r r' ha hfr =>
      hg s s' r r' (fun l hl => ha l (hsub l hl)) (fun l hl => hfr l (hsub l hl))) ih
  | bump _ ih => exact .bump ih
  | skip hks _ ih =>
    exact .skip (fun r r' ha => hks r r' (fun l hl => ha l (hsub l hl))) ih
  | peek hf _ ih => exact .peek (fun r r' ha => hf r r' (fun l hl => ha l (hsub l hl))) ih
  | choose _ ih => exact .choose ih
  | test hc _ _ iht ihe =>
    exact .test (fun s s' ha => hc s s' (fun l hl => ha l (hsub l hl))) iht ihe
  | call hc _ ih => exact .call (fun s s' ha => hc s s' (fun l hl => ha l (hsub l hl))) ih
  | raise he => exact .raise (fun s s' ha => he s s' (fun l hl => ha l (hsub l hl)))

theorem list_sub_of_all {α : Type} [DecidableEq α] {xs ys : List α}
    (h : xs.all (fun x => decide (x ∈ ys)) = true) : ∀ x ∈ xs, x ∈ ys :=
  fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

end

/-! ## `rd_rule` and `rd_walk`: head-directed walker for `Prog.Reads` goals -/

open Lean Meta Elab Tactic Command

public section

meta initialize rdExt :
    SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (h, r) => m.insert h r
    addImportedFn := fun ess =>
      ess.foldl (fun m es => es.foldl (fun m (h, r) => m.insert h r) m) {} }

meta initialize rdSideExt :
    SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun a n => a.push n
    addImportedFn := fun ess => ess.foldl (fun a es => a ++ es) #[] }

/-- `rd_rule head lemma`: at a `Prog.Reads` goal whose program head is `head`, apply `lemma`. -/
syntax (name := rdRule) "rd_rule " ident ident : command
/-- `rd_side lemma`: register a zero-cost side-goal closer (e.g. `btiReads`, `fpcr_agree`). -/
syntax (name := rdSide) "rd_side " ident : command

@[command_elab rdRule] meta def elabRdRule : CommandElab := fun stx => do
  let h ← liftCoreM (realizeGlobalConstNoOverload stx[1])
  let l ← liftCoreM (realizeGlobalConstNoOverload stx[2])
  modifyEnv (rdExt.addEntry · (h, l))

@[command_elab rdSide] meta def elabRdSide : CommandElab := fun stx => do
  let l ← liftCoreM (realizeGlobalConstNoOverload stx[1])
  modifyEnv (rdSideExt.addEntry · l)

meta def tryCloseSideGoal (g : MVarId) : MetaM Bool := do
  -- First try registered zero-cost side lemmas
  let sides := rdSideExt.getState (← getEnv)
  for lem in sides do
    let s ← saveState
    try
      let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
      if gs.isEmpty then return true
    catch _ => pure ()
    restoreState s
  g.withContext do
    let ty ← whnfR (← g.getType)
    -- `x ∈ ys`
    if ty.isAppOf ``Membership.mem && !ty.hasFVar then
      let s ← saveState
      try
        let decInst ← synthInstance (mkApp (mkConst ``Decidable) ty)
        let lhs := mkApp2 (mkConst ``decide) ty decInst
        if ← isDefEq lhs (mkConst ``Bool.true) then
          let pf := mkApp3 (mkConst ``of_decide_eq_true) ty decInst
            (← mkEqRefl (mkConst ``Bool.true))
          g.assign pf
          return true
      catch _ => pure ()
      restoreState s
    return false

meta partial def walkGoal (fuel : Nat) (g : MVarId) : TacticM (List MVarId) := do
  if fuel == 0 then return [g]
  -- Try closing side goals BEFORE intros (so `∀ l ∈ ..., l ∈ ...` and `ReadsRegs` match directly!)
  if ← tryCloseSideGoal g then return []
  let g ← g.withContext do
    let ty ← g.getType
    if ty.isForall then
      let (_, g') ← g.intros
      return g'
    return g
  if ← tryCloseSideGoal g then return []
  g.withContext do
    let ty ← whnfR (← g.getType)
    unless ty.isAppOfArity ``Prog.Reads 2 do
      return [g]
    let p := ty.getArg! 1
    let p ← whnfCore p
    if p.isLet then
      let p' := p.letBody!.instantiate1 p.letValue!
      let g' ← g.change (mkApp2 (mkConst ``Prog.Reads) (ty.getArg! 0) p')
      return ← walkGoal (fuel - 1) g'
    -- Check `ite` / `dite` / `cond`
    if p.isAppOf ``ite || p.isAppOf ``dite || p.isAppOf ``cond then
      setGoals [g]
      try
        evalTactic (← `(tactic| split))
        let gs ← getGoals
        let mut rem : List MVarId := []
        for g' in gs do
          rem := rem ++ (← walkGoal (fuel - 1) g')
        return rem
      catch _ => return [g]
    -- Check matcher (`.match_`)
    let fn := p.getAppFn
    if let some nm := fn.constName? then
      if (← isMatcher nm) || nm.isInternalDetail then
        setGoals [g]
        try
          evalTactic (← `(tactic| split))
          let gs ← getGoals
          let mut rem : List MVarId := []
          for g' in gs do
            rem := rem ++ (← walkGoal (fuel - 1) g')
          return rem
        catch _ => pure ()
      -- Built-in `Prog` constructors
      if nm == ``Prog.done then
        let gs ← g.apply (mkConst ``Prog.Reads.done)
        return gs
      if nm == ``Prog.bump then
        let gs ← g.apply (mkConst ``Prog.Reads.bump)
        let mut rem : List MVarId := []
        for g' in gs do rem := rem ++ (← walkGoal (fuel - 1) g')
        return rem
      if nm == ``Prog.peek then
        let gs ← g.apply (mkConst ``Prog.Reads.peek)
        let mut rem : List MVarId := []
        for g' in gs do rem := rem ++ (← walkGoal (fuel - 1) g')
        return rem
      if nm == ``Prog.choose then
        let gs ← g.apply (mkConst ``Prog.Reads.choose)
        let mut rem : List MVarId := []
        for g' in gs do rem := rem ++ (← walkGoal (fuel - 1) g')
        return rem
      if nm == ``Prog.call then
        try
          let gs ← g.apply (mkConst ``call_const_reads)
          let mut rem : List MVarId := []
          for g''' in gs do rem := rem ++ (← walkGoal (fuel - 1) g''')
          return rem
        catch _ => pure ()
      if nm == ``Prog.raise then
        try
          let gs ← g.apply (mkConst ``raise_const_reads)
          if gs.isEmpty then return []
        catch _ => pure ()
      if nm == ``Prog.test then
        try
          let gs ← g.apply (mkConst ``test_featureAt_reads)
          let mut rem : List MVarId := []
          for g' in gs do rem := rem ++ (← walkGoal (fuel - 1) g')
          return rem
        catch _ => pure ()
      if nm == ``Case.prog then
        try
          let gs ← g.apply (mkConst ``caseOfLawful_reads)
          let mut rem : List MVarId := []
          for g' in gs do rem := rem ++ (← walkGoal (fuel - 1) g')
          return rem
        catch _ => pure ()
      -- Registered `rd_rule` (if registered, do NOT unfold if apply fails!)
      let tbl := rdExt.getState (← getEnv)
      if let some lem := tbl.find? nm then
        try
          let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
          let mut rem : List MVarId := []
          for g' in gs do rem := rem ++ (← walkGoal (fuel - 1) g')
          return rem
        catch _ => return [g]
      -- Unfold one step ONLY for `IsaWitness.Forms.Impl.Forms.*`
      if nm.toString.startsWith "IsaWitness.Forms.Impl.Forms." then
        if let some p' ← unfoldDefinition? p then
          let newTy := mkApp2 (mkConst ``Prog.Reads) (ty.getArg! 0) p'
          let g' ← g.change newTy
          return ← walkGoal (fuel - 1) g'
    return [g]

elab "rd_walk" : tactic => do
  let g ← getMainGoal
  let rem ← walkGoal 80 g
  setGoals rem

end
end IsaWitness.Forms.Kit.Reads
