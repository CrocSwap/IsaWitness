/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import ArmFull
public import Lean
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Choice.Internal.DeadDraw
public meta import Lean

public section

-- CORE: read congruence of a driven decision tree. `read_congr name : spec` takes a
-- `drive_interface` spec `∀ .. s .., f .. s = T s` and proves that a successful value of `f .. a`
-- is a successful value of `f .. b` whenever `a` and `b` agree on the state fields the tree reads
-- (outside result states). The read set is collected from the tree; the proof rewrites the read
-- fields and walks both trees in lockstep with the lemmas below (`ite` / `dite` / recursor splits /
-- leaves). Every emitted theorem is checked by the kernel.

open Lean Meta Elab Command

namespace IsaWitness.Std.Kit.Tools.ReadCongr
set_option autoImplicit false

theorem okc_refl {ε σ α : Type} (r : EStateM.Result ε σ α) : OkCongr r r := fun _ t h => ⟨t, h⟩

theorem okc_ok {ε σ α : Type} (v : α) (s₁ s₂ : σ) : OkCongr (.ok v s₁ : EStateM.Result ε σ α)
    (.ok v s₂) := by
  intro w t h; cases h; exact ⟨s₂, rfl⟩

theorem okc_err {ε σ α : Type} (e : ε) (s : σ) (r : EStateM.Result ε σ α) : OkCongr (.error e s)
    r := by
  intro w t h; cases h

theorem okc_ite {ε σ α : Type} (c : Prop) [Decidable c] {x₁ x₂ y₁ y₂ : EStateM.Result ε σ α}
    (hx : OkCongr x₁ x₂) (hy : OkCongr y₁ y₂) : OkCongr
        (if c then x₁ else y₁) (if c then x₂ else y₂) := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; exact hx
  · rw [if_neg h, if_neg h]; exact hy

theorem okc_ite_h {ε σ α : Type} (c : Prop) [Decidable c] {x₁ x₂ y₁ y₂ : EStateM.Result ε σ α}
    (hx : c → OkCongr x₁ x₂) (hy : ¬c → OkCongr y₁ y₂) : OkCongr
        (if c then x₁ else y₁) (if c then x₂ else y₂) := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; exact hx h
  · rw [if_neg h, if_neg h]; exact hy h

theorem okc_ok_eq {ε σ α : Type} {v v' : α} (t t' : σ) (h : v = v') :
    OkCongr (EStateM.Result.ok (ε := ε) v t) (EStateM.Result.ok v' t') := by
  subst h; exact fun _ _ hr => by cases hr; exact ⟨t', rfl⟩

theorem okc_dite {ε σ α : Type} (c : Prop) [Decidable c] {x₁ x₂ : c → EStateM.Result ε σ α}
    {y₁ y₂ : ¬c → EStateM.Result ε σ α} (hx : ∀ h, OkCongr (x₁ h) (x₂ h))
        (hy : ∀ h, OkCongr (y₁ h) (y₂ h)) :
    OkCongr (dite c x₁ y₁) (dite c x₂ y₂) := by
  by_cases h : c
  · rw [dif_pos h, dif_pos h]; exact hx h
  · rw [dif_neg h, dif_neg h]; exact hy h

theorem okc_of_eq {ε σ α : Type} {l₁ l₂ r₁ r₂ : EStateM.Result ε σ α} (h₁ : l₁ = r₁) (h₂ : l₂ = r₂)
    (h : OkCongr r₁ r₂) : OkCongr l₁ l₂ := by
  subst h₁ h₂; exact h

-- CORE: two-way congruence between oracle variants is a dead draw for the value (math-1's
-- `DeadDraw`).
theorem deadDraw_val_of_okc {α : Type} {m : ArmFull.SailM α}
    (h : ∀ s s' : IsaWitness.Std.State, IsaWitness.Std.OracleVariant s s' → OkCongr (m s) (m s') ∧
        OkCongr (m s') (m s)) :
    IsaWitness.Std.DeadDraw.Val m id := by
  intro s s' hs
  obtain ⟨h1, h2⟩ := h s s' hs
  cases e1 : m s with
  | ok v u =>
    obtain ⟨u', e2⟩ := h1 v u e1
    exact .inl ⟨v, u, v, u', rfl, e2, rfl⟩
  | error e u =>
    cases e2 : m s' with
    | ok v' u' =>
      obtain ⟨_, e3⟩ := h2 v' u' e2
      rw [e1] at e3; cases e3
    | error e' u' => exact .inr ⟨e, u, e', u', rfl, rfl⟩

theorem okVal_eq_of_okc {ε σ α : Type} {r₁ r₂ : EStateM.Result ε σ α} (h₁ : OkCongr r₁ r₂)
    (h₂ : OkCongr r₂ r₁) :
    okVal r₁ = okVal r₂ := by
  cases r₁ with
  | ok a t =>
    obtain ⟨t', h⟩ := h₁ a t rfl
    rw [h]; rfl
  | error e t =>
    cases r₂ with
    | ok a t' =>
      obtain ⟨_, h⟩ := h₂ a t' rfl
      cases h
    | error e' t' => rfl

-- CORE: the values of a one- or two-bit vector (an Exception level, a field bit), for exhausting a
-- leaf's cases.
theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide
theorem bv2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by revert x; decide

/-- Close `g` by `rfl` / `simp_all`; else (from the goal before `simp_all`) split on the condition
of an `if` with an
oracle read in a branch, and recurse. -/
meta partial def leafEqGo (g : MVarId) (fuel : Nat) (split : Array Expr := #[]) : MetaM Bool := do
  try
    g.refl
    return true
  catch _ => pure ()
  let saved ← saveState
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
                                                  (congrTheorems := ← getSimpCongrTheorems)
  let closed ← try (do let (r, _) ← simpAll g ctx #[← Simp.getSimprocs]; pure r.isNone) catch _
                                                        => pure false
  if closed then return true
  saved.restore
  if fuel == 0 then
    if (← IO.getEnv "RC_DEBUG").isSome then IO.eprintln s!"leafEq out of fuel: {← ppGoal g}"
    return false
  let tgt ← instantiateMVars (← g.getType)
  let some site := tgt.find? fun e =>
      (e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5) && !mentionsOracle (e.getArg! 1) &&
        !split.contains (e.getArg! 1) &&
        (mentionsOracle (e.getArg! 3) || mentionsOracle (e.getArg! 4)) | do
    -- no guarding condition left: exhaust a one- or two-bit variable of the goal (an unreachable
    -- `else` of a level dispatch)
    let lctx ← getLCtx
    for d in lctx do
      if d.isImplementationDetail || split.contains d.toExpr then continue
      let w? ← do
        let t ← whnfR d.type
        if t.isAppOfArity ``BitVec 1 then pure (← evalNat t.appArg!) else pure none
      let some w := w? | continue
      unless w == 1 || w == 2 do continue
      unless tgt.containsFVar d.fvarId || lctx.any
          (fun d' => d'.fvarId != d.fvarId && d'.type.containsFVar d.fvarId) do
        continue
      let pf := mkApp (mkConst (if w == 1 then ``bv1_cases else ``bv2_cases)) d.toExpr
      let (h, g2) ← (← g.assert `hbv (← inferType pf) pf).intro1
      let mut all := true
      for (sub, hf) in ← splitOrs g2 h do
        let some sub' ← prune sub hf | continue
        unless ← leafEqGo sub' (fuel - 1) (split.push d.toExpr) do all := false
      return all
    if (← IO.getEnv "RC_DEBUG").isSome then IO.eprintln s!"leafEq stuck (fuel {fuel}): {← ppGoal g}"
    return false
  let c := site.getArg! 1
  let (pos, neg) ← g.byCases c
  for (sub, hf) in [(pos.mvarId, pos.fvarId), (neg.mvarId, neg.fvarId)] do
    let some sub' ← prune sub hf | continue
    unless ← leafEqGo sub' (fuel - 1) (split.push c) do return false
  return true

/-- `v = v'` for successful values that differ only in dead oracle terms: `rfl`, `simp_all` over the
branch
hypotheses in scope, and case splits on the register conditions that guard an oracle read, then on
one- or two-bit variables (at most 8 deep). -/
meta def leafEq? (v v' : Expr) : MetaM (Option Expr) := do
  let g ← mkFreshExprSyntheticOpaqueMVar (← mkEq v v')
  try
    unless ← leafEqGo g.mvarId! 8 do return none
    let p ← instantiateMVars g
    if p.hasSorry || p.hasMVar then
      if (← IO.getEnv "RC_DEBUG").isSome then IO.eprintln s!"leafEq: proof has holes"
      return none
    return some p
  catch e =>
    if (← IO.getEnv "RC_DEBUG").isSome
            then IO.eprintln s!"leafEq exception: {← e.toMessageData.toString}"
    return none

meta partial def walk (x y : Expr) (depth : Nat) (lenient : Bool := false) : MetaM Expr := do
  if depth > 20000 then throwError "read-congr: walk too deep"
  let x := x.consumeMData
  let y := y.consumeMData
  let goal ← mkAppM ``OkCongr #[x, y]
  if x == y then return ← mkAppM ``okc_refl #[x]
  if x.isAppOfArity ``EStateM.Result.error 5 then
    return ← mkExpectedTypeHint (← mkAppM ``okc_err #[x.appFn!.appArg!, x.appArg!, y]) goal
  if x.isAppOfArity ``EStateM.Result.ok 5 && y.isAppOfArity ``EStateM.Result.ok 5 then
    let v := x.appFn!.appArg!
    unless ← isDefEq v y.appFn!.appArg! do
      if lenient then
        if let some pf ← leafEq? v y.appFn!.appArg! then
          return ← mkExpectedTypeHint (← mkAppOptM ``okc_ok_eq
            #[some x.getAppArgs[0]!, none, none, none, none, some x.appArg!, some y.appArg!, some
                pf]) goal
      let path ← (← getLCtx).foldlM (init := #[]) fun acc d => do
        if d.userName == `h then return acc.push (← ppExpr d.type) else return acc
      throwError "read-congr: a successful value differs between the states: {← ppExpr v}\non the \
          path {path}"
    let xa := x.getAppArgs
    return ← mkExpectedTypeHint (← mkAppOptM ``okc_ok
      #[some xa[0]!, some xa[1]!, some xa[2]!, some v, some x.appArg!, some y.appArg!]) goal
  if x.isAppOfArity ``ite 5 && y.isAppOfArity ``ite 5 then
    let xa := x.getAppArgs
    let ya := y.getAppArgs
    unless ← isDefEq xa[1]! ya[1]!
               do throwError "read-congr: a condition differs: {← ppExpr xa[1]!}"
    if lenient then
      let c := xa[1]!
      let hx ← withLocalDeclD `h c fun h => do mkLambdaFVars #[h]
                                                 (← walk xa[3]! ya[3]! (depth+1) lenient)
      let hy ← withLocalDeclD `h (mkNot c) fun h => do mkLambdaFVars #[h]
                                                         (← walk xa[4]! ya[4]! (depth+1) lenient)
      return ← mkExpectedTypeHint (← mkAppOptM ``okc_ite_h
        #[none, none, none, c, xa[2]!, none, none, none, none, hx, hy]) goal
    let hx ← walk xa[3]! ya[3]! (depth+1) lenient
    let hy ← walk xa[4]! ya[4]! (depth+1) lenient
    return ← mkExpectedTypeHint (← mkAppOptM ``okc_ite
      #[none, none, none, xa[1]!, xa[2]!, none, none, none, none, hx, hy]) goal
  if x.isAppOfArity ``dite 5 && y.isAppOfArity ``dite 5 then
    let xa := x.getAppArgs
    let ya := y.getAppArgs
    unless ← isDefEq xa[1]! ya[1]!
               do throwError "read-congr: a condition differs: {← ppExpr xa[1]!}"
    let c := xa[1]!
    let hx ← withLocalDeclD `h c fun h => do mkLambdaFVars #[h]
                                               (← walk (mkApp xa[3]! h).headBeta
                                                    (mkApp ya[3]! h).headBeta (depth+1) lenient)
    let hy ← withLocalDeclD `h (mkNot c) fun h => do mkLambdaFVars #[h]
                                                       (← walk (mkApp xa[4]! h).headBeta (mkApp
                                                            ya[4]! h).headBeta (depth+1) lenient)
    return ← mkExpectedTypeHint (← mkAppOptM ``okc_dite
      #[none, none, none, c, xa[2]!, none, none, none, none, hx, hy]) goal
  let x' ← whnfCore x
  let y' ← whnfCore y
  if x' != x || y' != y then return ← mkExpectedTypeHint (← walk x' y' (depth+1) lenient) goal
  let .const head _ := x.getAppFn | throwError "read-congr: unsupported tree node {← ppExpr x}"
  unless y.getAppFn.isConstOf head do throwError "read-congr: the trees differ at {head}"
  if let .recInfo info ← getConstInfo head then
    let some major := x.getAppArgs[info.getMajorIdx]? | throwError "read-congr: missing major"
    let goalM ← mkFreshExprSyntheticOpaqueMVar goal
    let mut g := goalM.mvarId!
    let mut fv := major
    unless major.isFVar do
      let (fvs, g') ← g.generalize #[{ expr := major, xName? := some `scrutinee }]
      g := g'
      fv := mkFVar fvs[0]!
    let majorType ← g.withContext do whnf (← inferType fv)
    let .const typeName _ := majorType.getAppFn | throwError "read-congr: unknown data type"
    let .inductInfo data ← getConstInfo typeName | throwError "read-congr: not data"
    if data.isRec || data.numIndices != 0 || data.ctors.length > 256 then
      throwError "read-congr: recursive/indexed/large data refused: {typeName}"
    for branch in ← g.cases fv.fvarId! do
      branch.mvarId.withContext do
        let target ← instantiateMVars (← branch.mvarId.getType)
        unless target.isAppOf ``OkCongr do throwError "read-congr: case changed the target"
        let ta := target.getAppArgs
        branch.mvarId.assign (← walk ta[3]! ta[4]! (depth+1) lenient)
    let result ← instantiateMVars goalM
    if result.hasMVar then throwError "read-congr: incomplete case split"
    return result
  if let some ux ← unfoldDefinition? x then
    if let some uy ← unfoldDefinition? y then
      return ← mkExpectedTypeHint (← walk ux.headBeta uy.headBeta (depth+1) lenient) goal
  throwError "read-congr: unsupported tree node {head}"

/-- `OkCongr ra rb` from read-field equations `(src, dst, proof : src = dst)` (longest first): the
`src` subterms of
`ra` are rewritten to `dst` and the two trees are walked in lockstep. -/
meta def congrCore (ra rb : Expr) (eqs : Array (Expr × Expr × Expr))
       (lenient : Bool := false) : MetaM Expr := do
  let mut cur := ra
  let mut steps : Array (Expr × Expr) := #[]
  for (src, dst, pf) in eqs do
    -- syntactic abstraction (the chains were collected from this tree): `kabstract` would try
    -- `isDefEq` against every same-headed subterm, which diverges on large bit-vector conditions.
    -- The kernel checks the theorem.
    let found := (cur.find? (· == src)).isSome
    unless found do continue
    let (motive, next) ← withLocalDeclD `z (← inferType src) fun z => do
      let body := cur.replace fun e => if e == src then some z else none
      let okc ← mkAppOptM ``OkCongr #[none, none, none, body, rb]
      pure (← mkLambdaFVars #[z] okc, body.replaceFVar z dst)
    steps := steps.push (motive, pf)
    cur := next
  let mut proof ← walk cur rb 0 lenient
  for (motive, hv) in steps.reverse do
    proof ← mkEqMPR (← mkCongrArg motive hv) proof
  return proof

meta def elaborate (name spec : Syntax) (writes? : Option
       Syntax := none) (dropChoice : Bool := false) :
    CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    let specName ← realizeGlobalConstNoOverloadWithInfo spec
    let info ← getConstInfo specName
    forallTelescope info.type fun xs body => do
      let some (_, lhs, _) := body.eq? | throwError "read-congr: the spec is not an equation"
      let s := lhs.getAppArgs.back!
      unless s.isFVar && xs.contains s
          do throwError "read-congr: the action is not applied to a bound state"
      let stateType ← inferType s
      withLocalDeclD `a stateType fun a => withLocalDeclD `b stateType fun b => do
        let mut args : Array Expr := #[]
        let mut factsA : Array (Expr × Expr) := #[]
        for x in xs do
          if x == s then continue
          let t ← inferType x
          if t.containsFVar s.fvarId! then
            unless ← isProp t do throwError "read-congr: a data parameter depends on the state"
            factsA := factsA.push (x, t)
          else args := args.push x
        let rec withFacts (i : Nat) (st : Expr) (acc : Array Expr)
            (k : Array Expr → TermElabM Expr) : TermElabM Expr := do
          if h : i < factsA.size then
            let (x, t) := factsA[i]
            withLocalDeclD ((← x.fvarId!.getUserName).appendAfter (if st == a then "_a" else "_b"))
              (t.replaceFVar s st) fun f => withFacts (i+1) st (acc.push f) k
          else k acc
        let specAt (st : Expr) (facts : Array Expr) : Expr :=
          mkAppN (mkConst specName (info.levelParams.map mkLevelParam)) (Id.run do
            let mut out := #[]
            let mut j := 0
            for x in xs do
              if x == s then out := out.push st
              else if factsA.any (·.1 == x) then out := out.push facts[j]!; j := j + 1
              else out := out.push x
            return out)
        let (_, chains) ← (readSet s (← reduceProjCtor body.appArg!)).run #[]
        let chains := chains.qsort (fun c d => c.approxDepth > d.approxDepth)
        let oracle := chains.filter (isOracleChain s)
        let chains := if dropChoice then chains.filter (!isOracleChain s ·) else chains
        if let some wstx := writes? then
          let reg ← Term.elabTerm wstx none
          Term.synthesizeSyntheticMVarsNoPostponing
          let reg ← instantiateMVars reg
          let regTy ← whnf (← inferType reg)
          unless regTy.isAppOf ``Sail.ConcurrencyInterfaceV1.RegisterRef do
            throwError "read-congr: `writes` expects a register reference"
          let valTy := regTy.getAppArgs.back!
          let value ← withLocalDeclD `v valTy fun v => withFacts 0 a #[] fun fa => do
            let written ← withRegs a (← mkAppM ``Sail.ConcurrencyInterfaceV1.RegisterRef.set
              #[reg, v, ← mkProjection a `regs])
            let factTypesB := factsA.map fun (_, t) => t.replaceFVar s written
            let rec withFactsW (i : Nat) (acc : Array Expr) (k : Array Expr → TermElabM Expr) :
                TermElabM Expr := do
              if h : i < factTypesB.size then
                withLocalDeclD ((`hw).appendIndexAfter i) factTypesB[i]
                    fun f => withFactsW (i+1) (acc.push f) k
              else k acc
            withFactsW 0 #[] fun fw => do
              let pa := specAt a fa
              let pw := specAt written fw
              let some (_, la, ra) := (← inferType pa).eq? | throwError "read-congr: spec instance"
              let some (_, lw, rw) := (← inferType pw).eq? | throwError "read-congr: spec instance"
              let ra ← reduceProjCtor ra
              let rw ← reduceProjCtor rw
              let pa ← mkExpectedTypeHint pa (← mkEq la ra)
              let pw ← mkExpectedTypeHint pw (← mkEq lw rw)
              let mut fwd : Array (Expr × Expr × Expr) := #[]
              let mut bwd : Array (Expr × Expr × Expr) := #[]
              for c in chains do
                let ca := c.replaceFVar s a
                let cw := c.replaceFVar s written
                let some p ← readEq? cw ca |
                  throwError "read-congr: {← ppExpr c} may be changed by the write to \
                      {← ppExpr reg}"
                fwd := fwd.push (cw, ca, p)
                bwd := bwd.push (ca, cw, ← mkEqSymm p)
              let p1 ← mkAppM ``okc_of_eq #[pw, pa, ← congrCore rw ra fwd]
              let p2 ← mkAppM ``okc_of_eq #[pa, pw, ← congrCore ra rw bwd]
              let both ← mkAppM ``And.intro #[p1, p2]
              let all := args ++ #[a, v] ++ fa ++ fw
              let okc ← mkAppM ``And #[← mkAppM ``OkCongr #[lw, la], ← mkAppM ``OkCongr #[la, lw]]
              let type ← mkForallFVars all okc
              let value ← instantiateMVars (← mkLambdaFVars all both)
              if value.hasMVar || value.hasFVar
                  then throwError "read-congr: incomplete or unclosed proof"
              addDecl (.thmDecl { name, levelParams := info.levelParams, type, value })
              -- the value corollary (`okVal (f .. s') = okVal (f .. s)`, i.e. `runVal` equality)
              let hb := mkAppN (mkConst name (info.levelParams.map mkLevelParam)) all
              let vproof ← mkAppM ``okVal_eq_of_okc
                             #[← mkAppM ``And.left #[hb], ← mkAppM ``And.right #[hb]]
              let vname := name.appendAfter "_val"
              let vtype ← mkForallFVars all (← inferType vproof)
              let vvalue ← instantiateMVars (← mkLambdaFVars all vproof)
              addDecl (.thmDecl
                  { name := vname, levelParams := info.levelParams,
                                                    type := vtype, value := vvalue })
              logInfo m!"read-congr {name}: read set {← chains.mapM fun c => ppExpr c}; all kept \
                  by the write"
              pure value
          let _ := value
          return
        let hypTypes ← chains.mapM fun c => mkEq (c.replaceFVar s a) (c.replaceFVar s b)
        let rec withHyps (i : Nat) (acc : Array Expr) (k : Array Expr → TermElabM Expr) : TermElabM
            Expr := do
          if h : i < hypTypes.size then
            withLocalDeclD ((`h).appendIndexAfter i) hypTypes[i]
                fun hv => withHyps (i+1) (acc.push hv) k
          else k acc
        let theoremValue ← withHyps 0 #[] fun hyps => withFacts 0 a #[]
                                                        fun fa => withFacts 0 b #[] fun fb => do
          let pa := specAt a fa
          let pb := specAt b fb
          let some (_, la, ra) := (← inferType pa).eq? | throwError "read-congr: spec instance"
          let some (_, lb, rb) := (← inferType pb).eq? | throwError "read-congr: spec instance"
          let ra ← reduceProjCtor ra
          let rb ← reduceProjCtor rb
          let pa ← mkExpectedTypeHint pa (← mkEq la ra)
          let pb ← mkExpectedTypeHint pb (← mkEq lb rb)
          -- rewrite the read fields of `a` to those of `b`, longest chains first
          let eqs := (Array.range chains.size).map fun i =>
            (chains[i]!.replaceFVar s a, chains[i]!.replaceFVar s b, hyps[i]!)
          let proof ← congrCore ra rb eqs dropChoice
          -- back to the actions
          let okc ← mkAppM ``OkCongr #[la, lb]
          let goalProof ← mkAppM ``okc_of_eq #[pa, pb, proof]
          let all := args ++ #[a, b] ++ hyps ++ fa ++ fb
          let type ← mkForallFVars all okc
          let value ← instantiateMVars (← mkLambdaFVars all goalProof)
          if value.hasMVar || value.hasFVar
              then throwError "read-congr: incomplete or unclosed proof"
          addDecl (.thmDecl { name, levelParams := info.levelParams, type, value })
          let oracleNote ← if dropChoice then do
              let os ← oracle.mapM fun c => ppExpr c
              pure m!"; oracle reads dead: {os}"
            else pure m!""
          logInfo m!"read-congr {name}: read set {← chains.mapM fun c => ppExpr c}{oracleNote}"
          pure value
        let _ := theoremValue
    pure ()

@[command_elab readCongrCmd]
meta def elabReadCongr : CommandElab := fun stx => do
  match stx with
  | `(read_congr $name:ident : $spec:ident writes $r:term) => elaborate name spec (some r)
  | `(read_congr $name:ident : $spec:ident dropping choice) => elaborate name spec none true
  | `(read_congr $name:ident : $spec:ident) => elaborate name spec
  | _ => throwUnsupportedSyntax

end IsaWitness.Std.Kit.Tools.ReadCongr
