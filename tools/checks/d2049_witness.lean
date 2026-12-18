/- SPDX-License-Identifier: Apache-2.0 -/
/-
tools/checks/d2049_witness.lean: Mechanical D2049 non-vacuity witness gate & ratchet (Doug D2189).

For every exported theorem in the target modules (including targets of `export` aliases via
`aliasExtension`), generates the canonical joint witness type from the claim's full kernel
telescope (explicit, implicit, instance, autoParam/optParam, section/`include`d binders):
  `∀ [allowlisted classes], ∃ (data binders), H1 ∧ ... ∧ Hn`
and checks that the single registered witness constant in the TSV registry:
  1. exists in the environment,
  2. has kernel type definitionally equal (`isDefEq`, with finite heartbeat budget caught via
     `tryCatchRuntimeEx`) to the generated joint type (never trusting an author-stated witness
     type; alpha-equivalent & def-unfolding via `isDefEq`, reordered binders/conjuncts fail), and
  3. depends only on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Ratchet & security invariants (burn-5-3007 audit + boss D2189 ratchet):
  - Registered witnesses are NEVER exempted from being checked as claims (H1): true witnesses
    are closed (`∃ ...` with no outer Prop hypotheses, or only allowlisted classes), and closed
    claims reject any registry row naming a witness.
  - `kind = open` rows require a Doug ruling id (`D<digits>`) in the note column (H2), emit
    `WARN OPEN` lines, and are counted in `SUMMARY open=N`.
  - `--baseline <tsv>` holds the checked-in shrink-only legacy baseline (`claim_key\tmod\tstatus`,
    where `status` is `legacy` or `known-vacuous`; shrink-only enforced by `isaw-admit.py`):
    * any theorem in BOTH `--baseline` and `--registry` FAILs (must remove from baseline once
      witnessed);
    * any `known-vacuous` theorem that is cited (via `claim@args` or `--cited-mods`) FAILs;
    * any new/changed theorem not in `--baseline` MUST have a verified joint witness.
  - Unused registry rows emit `WARN UNUSED <key>`.
  - OPEN (M1, tracked): automatic ingestion of downstream citations (CertiFFI `claims.tsv`);
    uncited generic witnesses emit `INFO generic` and are counted in `SUMMARY generic=N`.

Usage:
  lean --run tools/checks/d2049_witness.lean [--registry <tsv>] [--baseline <tsv>]
       [--cited-mods <m1,m2,...>] [--allowlist <c1,c2,...>] [--max-heartbeats <N>]
       [--scan] <module>...
-/
import Lean
open Lean Meta

def std3Axioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure RegRow where
  claimKey : String
  claimConst : Name
  citedArgs : List String
  witness : String
  kind : String
  note : String
  deriving Inhabited

def parseClaimKey (s : String) : Name × List String :=
  match s.splitOn "@" with
  | [c] => (c.toName, [])
  | c :: rest =>
    let argStr := "@".intercalate rest
    let args := if argStr.isEmpty then [] else argStr.splitOn ","
    (c.toName, args)
  | [] => (`_invalid, [])

/-- Check whether `note` contains a Doug ruling id matching `\bD[0-9]+\b`. -/
def hasRulingId (note : String) : Bool :=
  let cs := note.toList.toArray
  let n := cs.size
  Id.run do
    for i in [:n] do
      if cs[i]! == 'D' then
        let prevOk := i == 0 || !cs[i - 1]!.isAlphanum
        if prevOk && i + 1 < n && cs[i + 1]!.isDigit then
          let mut j := i + 1
          while j < n && cs[j]!.isDigit do
            j := j + 1
          let nextOk := j == n || !cs[j]!.isAlphanum
          if nextOk then return true
    return false

def parseRegistry (path : System.FilePath) : IO (Array RegRow × Array String) := do
  let text ← IO.FS.readFile path
  let mut rows := #[]
  let mut errs := #[]
  let mut seen : Std.HashSet String := {}
  let mut lineNo := 0
  for line in text.splitOn "\n" do
    lineNo := lineNo + 1
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty || trimmed.startsWith "#" then continue
    let cols := line.splitOn "\t"
    if cols.length < 3 then
      errs := errs.push s!"REGISTRY_ERR\t{path}:{lineNo}\tfewer than 3 tab-separated columns"
      continue
    let key := cols[0]!.trimAscii.toString
    let wit := cols[1]!.trimAscii.toString
    let kind := cols[2]!.trimAscii.toString
    let note := if cols.length ≥ 4 then cols[3]!.trimAscii.toString else ""
    if seen.contains key then
      errs := errs.push s!"FAIL\t{key}\tduplicate registry row (one witness must meet all premises jointly)"
      continue
    seen := seen.insert key
    let (cn, args) := parseClaimKey key
    rows := rows.push { claimKey := key, claimConst := cn, citedArgs := args, witness := wit, kind, note }
  return (rows, errs)

/-- Parse shrink-only baseline TSV: `claim_key\tmodule\tstatus` (`legacy` or `known-vacuous`). -/
def parseBaseline (path : System.FilePath) : IO (Std.HashMap String String × Array String) := do
  let text ← IO.FS.readFile path
  let mut m : Std.HashMap String String := {}
  let mut errs := #[]
  let mut lineNo := 0
  for line in text.splitOn "\n" do
    lineNo := lineNo + 1
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty || trimmed.startsWith "#" then continue
    let cols := line.splitOn "\t"
    if cols.length < 3 then
      errs := errs.push s!"BASELINE_ERR\t{path}:{lineNo}\tfewer than 3 tab-separated columns"
      continue
    let key := cols[0]!.trimAscii.toString
    let status := cols[2]!.trimAscii.toString
    if status != "legacy" && status != "known-vacuous" then
      errs := errs.push s!"BASELINE_ERR\t{path}:{lineNo}\tinvalid status '{status}' (expected legacy or known-vacuous)"
      continue
    m := m.insert key status
  return (m, errs)

/-- Unwrap `autoParam` / `optParam` on a binder type so `(h : P := by ...)` is seen as `P`. -/
def unwrapAutoOpt (e : Expr) : Expr :=
  e.consumeMData |> fun e =>
    if e.isAppOfArity ``autoParam 2 || e.isAppOfArity ``optParam 2 then
      e.appFn!.appArg!
    else e

/-- Head constant of a type expression (for checking class allowlist). -/
def typeHeadConst (ty : Expr) : Option Name :=
  (unwrapAutoOpt ty).getAppFn.constName?

/-- Instantiate leading binders of `claimType` with cited argument constant names (or `_` to keep). -/
partial def applyCitedArgs (claimType : Expr) (citedArgs : List String) : MetaM (Except String Expr) := do
  match citedArgs with
  | [] => return .ok claimType
  | argStr :: rest =>
    let ty ← whnf claimType
    match ty with
    | .forallE _ d b _ =>
      if argStr == "_" then
        withLocalDeclD `x d fun fvar => do
          let res ← applyCitedArgs (b.instantiate1 fvar) rest
          match res with
          | .error e => return .error e
          | .ok body => return .ok (← mkForallFVars #[fvar] body)
      else
        let argName := argStr.toName
        let env ← getEnv
        match env.find? argName with
        | none => return .error s!"cited argument constant '{argName}' not found"
        | some ci =>
          let lvls := ci.levelParams.map fun _ => Level.zero
          let argExpr := mkConst argName lvls
          let argTy ← inferType argExpr
          if !(← isDefEq argTy d) then
            return .error s!"cited argument '{argName}' has type {← ppExpr argTy}, expected {← ppExpr d}"
          applyCitedArgs (b.instantiate1 argExpr) rest
    | _ => return .error s!"too many cited arguments; remaining type is not a forall: {← ppExpr ty}"

/-- Generate the canonical joint witness type from a claim's type, closing the hoisted
(allowlisted) binder set under transitive type dependencies (R1-R4, boss 08:16Z):
  - R1: if the closure reaches any Prop binder, return `.error` (never hoist a Prop hypothesis).
  - R2: hoisted binders keep their original relative telescope order; non-hoisted binders stay `∃`.
  - R3: return `hoistedDataNames` so callers print `INFO hoisted`. -/
def generateWitnessType (claimType : Expr) (allowlist : List Name) :
    MetaM (Except String (Option Expr × Array Name × Array Name × Bool)) := do
  forallTelescope claimType fun fvars _ => do
    let mut allowSeed : Std.HashSet FVarId := {}
    let mut allowNames : Array Name := #[]
    for fv in fvars do
      let ldecl ← fv.fvarId!.getDecl
      let isAllow := ldecl.binderInfo == .instImplicit &&
        match typeHeadConst ldecl.type with
        | some cn => allowlist.contains cn
        | none => false
      if isAllow then
        allowSeed := allowSeed.insert fv.fvarId!
        if let some cn := typeHeadConst ldecl.type then
          allowNames := allowNames.push cn
    -- Backward transitive dependency closure over fvars (R1, R2)
    let mut hoistSet : Std.HashSet FVarId := allowSeed
    let mut needed : Std.HashSet FVarId := {}
    for fv in fvars.reverse do
      let id := fv.fvarId!
      if hoistSet.contains id || needed.contains id then
        let ldecl ← id.getDecl
        if needed.contains id && !hoistSet.contains id then
          if (← isProp (unwrapAutoOpt ldecl.type)) then
            return .error s!"allowlisted binder depends on hypothesis '{ldecl.userName}'; cannot hoist"
          hoistSet := hoistSet.insert id
        let deps := (collectFVars {} ldecl.type).fvarSet
        for d in deps.toList do
          needed := needed.insert d
    -- Partition preserving original telescope order (R2)
    let mut allowFVars : Array Expr := #[]
    let mut hoistedDataNames : Array Name := #[]
    let mut otherFVars : Array Expr := #[]
    for fv in fvars do
      if hoistSet.contains fv.fvarId! then
        allowFVars := allowFVars.push fv
        if !allowSeed.contains fv.fvarId! then
          let ldecl ← fv.fvarId!.getDecl
          hoistedDataNames := hoistedDataNames.push ldecl.userName
      else
        otherFVars := otherFVars.push fv
    let mut acc : Option Expr := none
    let mut hasData := false
    for fv in otherFVars.reverse do
      let ldecl ← fv.fvarId!.getDecl
      let cleanTy := unwrapAutoOpt ldecl.type
      if (← isProp cleanTy) then
        match acc with
        | none => acc := some cleanTy
        | some body =>
          if body.containsFVar fv.fvarId! then
            let lam ← mkLambdaFVars #[fv] body
            acc := some (← mkAppM ``Exists #[lam])
          else
            acc := some (mkApp2 (mkConst ``And) cleanTy body)
      else
        if let some body := acc then
          hasData := true
          let lam ← mkLambdaFVars #[fv] body
          acc := some (← mkAppM ``Exists #[lam])
    match acc with
    | none => return .ok (none, allowNames, hoistedDataNames, false)
    | some body =>
      let full ← mkForallFVars allowFVars body
      return .ok (some full, allowNames, hoistedDataNames, hasData)

def isEqnSuffix (s : String) : Bool :=
  s.startsWith "eq_" && s.length > 3 && (s.drop 3).all Char.isDigit

def isSparseCasesOnElseEq : Name → Bool
  | .str (.str _ comp) "else_eq" =>
    comp.startsWith "_sparseCasesOn_" && comp.length > 15 && (comp.drop 15).all Char.isDigit
  | _ => false

def isInternalDecl (env : Environment) (n : Name) : Bool :=
  isPrivateName n ||
  Lean.isAuxRecursor env n ||
  Lean.isNoConfusion env n ||
  Lean.Meta.isMatcherCore env n ||
  isSparseCasesOnElseEq n ||
  match n with
  | .str p s =>
    s.startsWith "_proof_" || s.startsWith "_match_" || s.startsWith "_eq_" ||
    isEqnSuffix s || s == "injEq" || s == "sizeOf_spec" || s == "noConfusion" ||
    ((s == "congr_simp" || s == "inj") && env.contains p)
  | _ => false

/-- Direct constant dependencies of `c` in `env`, matching Lean core `CollectAxioms.collect`. -/
def axiomDeps (env : Environment) (c : Name) : Array Name × Bool :=
  match env.find? c with
  | some (.axiomInfo v) => (v.type.getUsedConstants, true)
  | some (.defnInfo v) => (v.type.getUsedConstants ++ v.value.getUsedConstants, false)
  | some (.thmInfo v) => (v.type.getUsedConstants ++ v.value.getUsedConstants, false)
  | some (.opaqueInfo v) => (v.type.getUsedConstants ++ v.value.getUsedConstants, false)
  | some (.quotInfo _) => (#[], false)
  | some (.ctorInfo v) => (v.type.getUsedConstants.push v.induct, false)
  | some (.recInfo v) =>
    let base := v.type.getUsedConstants ++ v.all.toArray
    let withRules := v.rules.foldl (fun acc r => acc ++ r.rhs.getUsedConstants) base
    (withRules, false)
  | some (.inductInfo v) => (v.type.getUsedConstants ++ v.all.toArray ++ v.ctors.toArray, false)
  | none => (#[], false)

structure TarjanState where
  nextIdx : Nat := 0
  index : NameMap Nat := {}
  lowlink : NameMap Nat := {}
  onStack : NameSet := {}
  stack : Array Name := #[]
  sccAxs : NameMap NameSet := {}

/-- Axioms reachable from `c`, memoised in `cache` across all rows of one run via Tarjan's SCC
algorithm: linear O(V+E) and sound on mutual/inductive cycles (assuming a single fixed `Environment`
per run, never shared across environments; every node in an SCC receives the full union of axioms
reachable from the SCC before being cached). -/
partial def collectAxiomsTarjan (env : Environment) (cache : IO.Ref (NameMap (Array Name)))
    (stRef : IO.Ref TarjanState) (c : Name) : IO (Array Name) := do
  if let some axs := (← cache.get).find? c then
    return axs
  let st0 ← stRef.get
  if st0.index.contains c then
    return #[]
  let idx := st0.nextIdx
  let (deps, isAx) := axiomDeps env c
  let initAxs : NameSet := if isAx then ({} : NameSet).insert c else {}
  stRef.modify fun s => { s with
    nextIdx := idx + 1
    index := s.index.insert c idx
    lowlink := s.lowlink.insert c idx
    onStack := s.onStack.insert c
    stack := s.stack.push c
    sccAxs := s.sccAxs.insert c initAxs
  }
  let mut curAxs := initAxs
  for d in deps do
    if let some dAxs := (← cache.get).find? d then
      for ax in dAxs do curAxs := curAxs.insert ax
    else
      let st ← stRef.get
      if !st.index.contains d then
        let _ ← collectAxiomsTarjan env cache stRef d
        let st' ← stRef.get
        let lowC := st'.lowlink.find? c |>.getD idx
        let lowD := st'.lowlink.find? d |>.getD idx
        if lowD < lowC then
          stRef.modify fun s => { s with lowlink := s.lowlink.insert c lowD }
        if let some dAxs := (← cache.get).find? d then
          for ax in dAxs do curAxs := curAxs.insert ax
        else if let some dSet := st'.sccAxs.find? d then
          for ax in dSet do curAxs := curAxs.insert ax
      else if st.onStack.contains d then
        let lowC := st.lowlink.find? c |>.getD idx
        let idxD := st.index.find? d |>.getD idx
        if idxD < lowC then
          stRef.modify fun s => { s with lowlink := s.lowlink.insert c idxD }
  stRef.modify fun s =>
    let merged := match s.sccAxs.find? c with
      | some old => curAxs.foldl (fun acc x => acc.insert x) old
      | none => curAxs
    { s with sccAxs := s.sccAxs.insert c merged }
  let stEnd ← stRef.get
  let lowC := stEnd.lowlink.find? c |>.getD idx
  if lowC == idx then
    -- Pop the whole SCC, union all member axiom sets, and cache the full union for every member
    let mut members : Array Name := #[]
    let mut unionSet : NameSet := {}
    let mut stk := stEnd.stack
    let mut onStk := stEnd.onStack
    while !stk.isEmpty do
      let w := stk.back!
      stk := stk.pop
      onStk := onStk.erase w
      members := members.push w
      if let some wSet := stEnd.sccAxs.find? w then
        for ax in wSet do unionSet := unionSet.insert ax
      if w == c then break
    stRef.modify fun s => { s with stack := stk, onStack := onStk }
    let res := unionSet.toArray.qsort Name.lt
    cache.modify fun m => members.foldl (fun acc w => acc.insert w res) m
    return res
  return #[]

def checkAxiomsStd3 (cache : IO.Ref (NameMap (Array Name))) (c : Name) : CoreM (List Name) := do
  let stRef ← IO.mkRef ({} : TarjanState)
  let axs ← collectAxiomsTarjan (← getEnv) cache stRef c
  return axs.toList.filter fun ax => !std3Axioms.contains ax

/-- Run `isDefEq` under a finite heartbeat budget; catches runtime heartbeat exceptions via
`tryCatchRuntimeEx` so a heavy claim gives a per-claim FAIL without aborting the run (M2'). -/
def boundedIsDefEq (a b : Expr) (maxHB : Nat) : MetaM (Except String Bool) := do
  let startHB ← IO.getNumHeartbeats
  let budget := if maxHB == 0 then 0 else maxHB * 1000
  let action : MetaM (Except String Bool) := do
    withTheReader Core.Context
      (fun c => { c with initHeartbeats := startHB, maxHeartbeats := budget }) do
      match Lean.Kernel.isDefEq (← getEnv) (← getLCtx) a b with
      | .ok r =>
        let used := (← IO.getNumHeartbeats) - startHB
        if budget > 0 && used > budget then
          return .error s!"isDefEq heartbeat budget exhausted (undetermined: used {used} > {budget})"
        return .ok r
      | .error e =>
        let msg ← (e.toMessageData (← getOptions)).toString
        return .error s!"isDefEq heartbeat/kernel error (undetermined): {msg}"
  tryCatchRuntimeEx action fun e => do
    let msg ← e.toMessageData.toString
    return .error s!"isDefEq heartbeat budget exhausted (undetermined): {msg}"

inductive ClaimStatus where
  | ok
  | okGeneric
  | openDebt
  | baselineLegacy
  | fail

def checkOneClaim (axCache : IO.Ref (NameMap (Array Name)))
    (originMod : Name) (viaAlias : Option Name) (claimKey : String)
    (claimConst : Name) (citedArgs : List String) (regRow? : Option RegRow)
    (baselineStatus? : Option String) (isCitedMod : Bool)
    (citedLegacyAllow : List String)
    (allowlist : List Name) (maxHB : Nat) (scanMode : Bool) :
    MetaM (Array String × ClaimStatus) := do
  let mut logs : Array String := #[]
  let env ← getEnv
  let viaStr := match viaAlias with | some a => s!" (via export alias {a})" | none => ""
  let some ci := env.find? claimConst
    | return (#[s!"FAIL\t{originMod}\t{claimKey}{viaStr}\tclaim constant not found"], .fail)
  let claimTyInst ← match (← applyCitedArgs ci.type citedArgs) with
    | .error e =>
      return (#[s!"FAIL\t{originMod}\t{claimKey}{viaStr}\t{e}"], .fail)
    | .ok t => pure t
  let (genTy?, usedAllow, hoistedData, hasGenericData) ←
    match (← generateWitnessType claimTyInst allowlist) with
    | .error e =>
      return (#[s!"FAIL\t{originMod}\t{claimKey}{viaStr}\t{e}"], .fail)
    | .ok res => pure res
  for a in usedAllow do
    logs := logs.push s!"INFO\tallowlist\t{claimKey}\t{a}"
  if !hoistedData.isEmpty then
    let hStr := ", ".intercalate (hoistedData.toList.map Name.toString)
    logs := logs.push s!"INFO\thoisted\t{claimKey}\t{hStr}"
  match genTy? with
  | none =>
    match regRow? with
    | some row =>
      logs := logs.push s!"FAIL\t{originMod}\t{claimKey}{viaStr}\tclosed claim takes no witness row (got witness '{row.witness}')"
      return (logs, .fail)
    | none =>
      if !scanMode then
        logs := logs.push s!"OK\t{originMod}\t{claimKey}{viaStr}\tclosed (no Prop hypotheses)"
      return (logs, .ok)
  | some genTy =>
    if scanMode then
      logs := logs.push s!"NEEDS_WITNESS\t{originMod}\t{claimKey}{viaStr}"
      return (logs, .ok)
    -- Ratchet rule (3): KNOWN-VACUOUS may not be cited at all (either via citedArgs or citedMod)
    if baselineStatus? == some "known-vacuous" && (!citedArgs.isEmpty || isCitedMod) then
      logs := logs.push s!"FAIL\t{originMod}\t{claimKey}{viaStr}\tKNOWN-VACUOUS theorem may not be cited"
      return (logs, .fail)
    -- Ratchet rule (4, Doug D2274(4)): cited exports must have a joint witness; legacy baseline debt FAILs
    -- unless explicitly named in --cited-legacy-allow (single visible CallRule.callRule debt per boss 18:04Z).
    if baselineStatus? == some "legacy" && isCitedMod && !citedLegacyAllow.contains claimKey then
      logs := logs.push s!"FAIL\t{originMod}\t{claimKey}{viaStr}\tcited export may not use legacy baseline (D2274(4))"
      return (logs, .fail)
    -- Ratchet rule (2): a baseline theorem that has gained a witness MUST be removed from baseline
    if baselineStatus?.isSome && regRow?.isSome then
      logs := logs.push s!"FAIL\t{originMod}\t{claimKey}{viaStr}\tbaseline theorem has a registry row; must be removed from baseline"
      return (logs, .fail)
    match regRow? with
    | none =>
      match baselineStatus? with
      | some "legacy" =>
        if isCitedMod then
          logs := logs.push s!"WARN\tCITED_LEGACY\t{originMod}\t{claimKey}{viaStr}\tvisible cited-legacy baseline debt (D2274(4))"
        else
          logs := logs.push s!"WARN\tBASELINE\t{originMod}\t{claimKey}{viaStr}\tlegacy baseline debt"
        return (logs, .baselineLegacy)
      | some "known-vacuous" =>
        logs := logs.push s!"WARN\tKNOWN_VACUOUS\t{originMod}\t{claimKey}{viaStr}\tknown-vacuous baseline (uncited)"
        return (logs, .baselineLegacy)
      | _ =>
        logs := logs.push s!"FAIL\t{originMod}\t{claimKey}{viaStr}\tno witness registered"
        return (logs, .fail)
    | some row =>
      if row.kind == "open" then
        if !hasRulingId row.note then
          logs := logs.push s!"FAIL\t{originMod}\t{claimKey}{viaStr}\topen row requires Doug ruling id (D<digits>) in note (got '{row.note}')"
          return (logs, .fail)
        logs := logs.push s!"WARN\tOPEN\t{originMod}\t{claimKey}{viaStr}\t{row.note}"
        return (logs, .openDebt)
      let witName := row.witness.toName
      let some wci := env.find? witName
        | do
          logs := logs.push s!"FAIL\t{originMod}\t{claimKey}{viaStr}\twitness constant '{witName}' not found"
          return (logs, .fail)
      let wTy ←
        if wci.levelParams.length == ci.levelParams.length then
          pure (wci.type.instantiateLevelParams wci.levelParams (ci.levelParams.map Level.param))
        else
          logs := logs.push s!"INFO\tuniverse\t{claimKey}\twitness has {wci.levelParams.length} universe param(s), claim has {ci.levelParams.length}"
          pure wci.type
      match (← boundedIsDefEq wTy genTy maxHB) with
      | .error err =>
        logs := logs.push s!"FAIL\t{originMod}\t{claimKey}{viaStr}\t{err}"
        return (logs, .fail)
      | .ok false =>
        let wStr ← ppExpr wTy
        let gStr ← ppExpr genTy
        logs := logs.push s!"FAIL\t{originMod}\t{claimKey}{viaStr}\twitness '{witName}' type not defeq to generated joint type (reordered binders/conjuncts fail)\n  witness:   {wStr}\n  generated: {gStr}"
        return (logs, .fail)
      | .ok true =>
        let badAx ← checkAxiomsStd3 axCache witName
        if !badAx.isEmpty then
          logs := logs.push s!"FAIL\t{originMod}\t{claimKey}{viaStr}\twitness '{witName}' uses non-std3 axiom(s): {badAx}"
          return (logs, .fail)
        if citedArgs.isEmpty && hasGenericData then
          logs := logs.push s!"INFO\tgeneric\t{claimKey}\tgeneric witness; citations at a fixed instance need their own row"
          logs := logs.push s!"OK\t{originMod}\t{claimKey}{viaStr}\twitness={witName} std3"
          return (logs, .okGeneric)
        logs := logs.push s!"OK\t{originMod}\t{claimKey}{viaStr}\twitness={witName} std3"
        return (logs, .ok)


/-! D2438(3) (Doug, rule 4): per-row result cache. A row's result (`checkOneClaim`'s logs and status) is a
function of its arguments and of the constants it reads; those constants, their values (axiom scan) and the
data attached to them live in the import closures of the origin module, the claim's module and the witness's
module. The key is: the checker salt (sha256 of this file + toolchain, from rwcheck), every argument, and a
Merkle hash of `.olean`, `.olean.private` and `.olean.server` hashes over each of those closures. The full key
text is stored and compared on read. Not cached: cited rows (`claim@args`: Meta-level `isDefEq` in
applyCitedArgs), every FAIL, and anything mentioning heartbeats or an undetermined result. A miss runs the
check. `--cache-verify` re-checks every hit and FAILs on a mismatch (the cache's own non-vacuity test). -/

structure CacheCtx where
  dir : System.FilePath
  salt : String
  verify : Bool
  sampleK : Nat            -- boss D2445 (b): re-check the sampleK hits with the smallest hash(key ++ seed)
  seed : String
  pending : IO.Ref (Array (UInt64 × Name × String × Array String × String × MetaM (Array String × ClaimStatus)))
  verified : IO.Ref Nat
  mismatches : IO.Ref Nat
  memo : IO.Ref (NameMap (Option String))
  hits : IO.Ref Nat
  misses : IO.Ref Nat
  uncacheable : IO.Ref Nat

def statusStr : ClaimStatus → String
  | .ok => "ok" | .okGeneric => "okGeneric" | .openDebt => "openDebt"
  | .baselineLegacy => "baselineLegacy" | .fail => "fail"

def statusOf? : String → Option ClaimStatus
  | "ok" => some .ok | "okGeneric" => some .okGeneric | "openDebt" => some .openDebt
  | "baselineLegacy" => some .baselineLegacy | _ => none

def hash128 (s : String) : String :=
  let a := hash s
  let b := hash ("d2438#" ++ s)
  s!"{String.ofList (Nat.toDigits 16 a.toNat)}-{String.ofList (Nat.toDigits 16 b.toNat)}"

/-- Merkle hash of module `m`'s import closure: its own `.olean{,.private,.server}.hash` files (Lake's content
hashes) and the closure hashes of its imports. `none` (never cached) if the module or a `.olean.hash` is missing. -/
partial def closureHash (env : Environment) (memo : IO.Ref (NameMap (Option String))) (m : Name) :
    IO (Option String) := do
  if let some h := (← memo.get).find? m then return h
  let res ← (do
    let some idx := env.getModuleIdx? m | return none
    let olean ← findOLean m
    let sysroot ← findSysroot
    -- toolchain modules (Init, Std, Lean, Lake) carry no Lake .hash files; the salt names the toolchain
    if olean.toString.startsWith (sysroot / "lib" / "lean").toString then
      return some s!"toolchain:{m}"
    let mut own := ""
    for ext in [".hash", ".private.hash", ".server.hash"] do
      let p : System.FilePath := olean.toString ++ ext
      if ← p.pathExists then
        own := own ++ ext ++ "=" ++ (← IO.FS.readFile p).trimAscii.toString ++ ";"
      else if ext == ".hash" then
        return none
    let mut parts := #[own]
    for imp in env.header.moduleData[idx.toNat]!.imports do
      match ← closureHash env memo imp.module with
      | some h => parts := parts.push s!"{imp.module}:{h}"
      | none => return none
    return some (hash128 ("|".intercalate parts.toList)) : IO (Option String))
  memo.modify (·.insert m res)
  return res

def cacheable (logs : Array String) (st : ClaimStatus) : Bool :=
  (match st with | .fail => false | _ => true) && logs.all fun l => !(l.startsWith "FAIL") && !((l.splitOn "heartbeat").length > 1)
    && !((l.splitOn "undetermined").length > 1)

def checkOneClaimC (cc? : Option CacheCtx) (axCache : IO.Ref (NameMap (Array Name)))
    (originMod : Name) (viaAlias : Option Name) (claimKey : String)
    (claimConst : Name) (citedArgs : List String) (regRow? : Option RegRow)
    (baselineStatus? : Option String) (isCitedMod : Bool)
    (citedLegacyAllow : List String)
    (allowlist : List Name) (maxHB : Nat) (scanMode : Bool) :
    MetaM (Array String × ClaimStatus) := do
  let run := checkOneClaim axCache originMod viaAlias claimKey claimConst citedArgs regRow? baselineStatus?
    isCitedMod citedLegacyAllow allowlist maxHB scanMode
  let some cc := cc? | run
  if !citedArgs.isEmpty then
    cc.uncacheable.modify (· + 1); return (← run)
  let env ← getEnv
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
  let witMod? := regRow?.bind fun r => modOf r.witness.toName
  let mut envParts : Array String := #[]
  for (tag, m?) in [("origin", some originMod), ("claim", modOf claimConst), ("witness", witMod?)] do
    match m? with
    | none => envParts := envParts.push s!"{tag}=absent"
    | some m =>
      match ← closureHash env cc.memo m with
      | some h => envParts := envParts.push s!"{tag}={m}:{h}"
      | none => cc.uncacheable.modify (· + 1); return (← run)
  let rowStr := match regRow? with
    | some r => s!"{r.claimKey}\x1f{r.claimConst}\x1f{r.citedArgs}\x1f{r.witness}\x1f{r.kind}\x1f{r.note}"
    | none => "none"
  let key := "\x1e".intercalate [cc.salt, toString originMod, toString viaAlias, claimKey, toString claimConst,
    toString citedArgs, rowStr, toString baselineStatus?, toString isCitedMod, toString citedLegacyAllow,
    toString allowlist, toString maxHB, toString scanMode, "\x1f".intercalate envParts.toList]
  let file := cc.dir / s!"{hash128 key}.row"
  let cached? ← (do
    if !(← file.pathExists) then return none
    let parts := (← IO.FS.readFile file).splitOn "\x1d"
    match parts with
    | [k, st, ls] =>
      if k != key then return none
      let some s := statusOf? st | return none
      return some ((if ls.isEmpty then #[] else (ls.splitOn "\x1c").toArray), s)
    | _ => return none : IO (Option (Array String × ClaimStatus)))
  match cached? with
  | some (logs, st) =>
    cc.hits.modify (· + 1)
    if !cc.verify && cc.sampleK > 0 then
      cc.pending.modify (·.push (hash (key ++ cc.seed), originMod, claimKey, logs, statusStr st, run))
    if cc.verify then
      cc.verified.modify (· + 1)
      let (logs', st') ← run
      if logs' != logs || statusStr st' != statusStr st then
        cc.mismatches.modify (· + 1)
        return (logs' ++ #[s!"FAIL\t{originMod}\t{claimKey}\tD2438 cache mismatch (cached {statusStr st}, re-checked {statusStr st'})"], .fail)
    return (logs, st)
  | none =>
    cc.misses.modify (· + 1)
    let (logs, st) ← run
    if cacheable logs st then
      IO.FS.createDirAll cc.dir
      let tmp : System.FilePath := file.toString ++ s!".tmp{← IO.monoNanosNow}"
      IO.FS.writeFile tmp (key ++ "\x1d" ++ statusStr st ++ "\x1d" ++ "\x1c".intercalate logs.toList)
      IO.FS.rename tmp file
    return (logs, st)

/-- boss D2445 (b): at the end of a run, re-check the `sampleK` pending hits with the smallest seeded hash (an exact
random sample, re-drawn by the per-run seed); a mismatch is a FAIL that counts toward the verdict. -/
def cacheVerifySample (cc : CacheCtx) : MetaM (Array String × Nat) := do
  let pend := (← cc.pending.get).qsort (fun a b => a.1 < b.1)
  let mut out : Array String := #[]
  let mut bad := 0
  for (_, originMod, claimKey, logs, st, run) in pend.toList.take cc.sampleK do
    cc.verified.modify (· + 1)
    let (logs', st') ← run
    if logs' != logs || statusStr st' != st then
      cc.mismatches.modify (· + 1)
      bad := bad + 1
      out := out.push s!"FAIL\t{originMod}\t{claimKey}\tD2438 cache mismatch (sampled verify: cached {st}, re-checked {statusStr st'})"
  return (out, bad)

structure CliOpts where
  registry : Option System.FilePath := none
  baseline : Option System.FilePath := none
  citedMods : List Name := []
  citedLegacyAllow : List String := []
  allowlist : List Name := []
  maxHeartbeats : Nat := 400000
  scanMode : Bool := false
  checkAllRows : Bool := false
  checkKeys : List String := []
  mods : List String := []
  cacheDir : Option System.FilePath := none
  cacheSalt : String := ""
  cacheVerify : Bool := false
  cacheVerifySample : Nat := 0
  cacheSeed : String := ""

partial def parseArgs (args : List String) (o : CliOpts) : IO CliOpts := do
  match args with
  | [] => return o
  | "--registry" :: p :: rest => parseArgs rest { o with registry := some p }
  | "--baseline" :: p :: rest => parseArgs rest { o with baseline := some p }
  | "--cited-mods" :: s :: rest =>
    let ns := (s.splitOn ",").filter (!·.isEmpty) |>.map String.toName
    parseArgs rest { o with citedMods := o.citedMods ++ ns }
  | "--cited-legacy-allow" :: s :: rest =>
    let ks := (s.splitOn ",").filter (!·.isEmpty)
    parseArgs rest { o with citedLegacyAllow := o.citedLegacyAllow ++ ks }
  | "--allowlist" :: s :: rest =>
    let ns := (s.splitOn ",").filter (!·.isEmpty) |>.map String.toName
    parseArgs rest { o with allowlist := o.allowlist ++ ns }
  | "--max-heartbeats" :: n :: rest =>
    parseArgs rest { o with maxHeartbeats := n.toNat?.getD 400000 }
  | "--scan" :: rest => parseArgs rest { o with scanMode := true }
  | "--cache" :: d :: rest => parseArgs rest { o with cacheDir := some d }
  | "--cache-salt" :: s :: rest => parseArgs rest { o with cacheSalt := s }
  | "--cache-verify" :: rest => parseArgs rest { o with cacheVerify := true }
  | "--cache-verify-sample" :: n :: rest => parseArgs rest { o with cacheVerifySample := n.toNat?.getD 5 }
  | "--cache-seed" :: x :: rest => parseArgs rest { o with cacheSeed := x }
  | "--check-all-rows" :: rest => parseArgs rest { o with checkAllRows := true }
  | "--check-keys" :: s :: rest =>
    let ks := (s.splitOn ",").filter (!·.isEmpty)
    parseArgs rest { o with checkKeys := o.checkKeys ++ ks }
  | m :: rest => parseArgs rest { o with mods := o.mods ++ [m] }

def main (args : List String) : IO UInt32 := do
  let opts ← parseArgs args {}
  if opts.mods.isEmpty then
    IO.eprintln "Usage: d2049_witness.lean [--registry <tsv>] [--baseline <tsv>] [--cited-mods m1,m2] [--allowlist c1,c2] [--max-heartbeats N] [--scan] <mod>..."
    return 2
  let mut regRows : Array RegRow := #[]
  let mut regErrs : Array String := #[]
  if let some regPath := opts.registry then
    let (rs, es) ← parseRegistry regPath
    regRows := rs
    regErrs := es
  let mut baseMap : Std.HashMap String String := {}
  let mut baseErrs : Array String := #[]
  if let some basePath := opts.baseline then
    let (bm, be) ← parseBaseline basePath
    baseMap := bm
    baseErrs := be
  for e in regErrs do IO.println e
  for e in baseErrs do IO.println e
  let mut byKey : Std.HashMap String RegRow := {}
  let mut citedRows : Array RegRow := #[]
  for r in regRows do
    byKey := byKey.insert r.claimKey r
    if !r.citedArgs.isEmpty then
      citedRows := citedRows.push r
  initSearchPath (← findSysroot)
  let modNames := opts.mods.map String.toName
  let env ← importModules (modNames.map ({ module := · })).toArray {} (loadExts := false)
  let axCache ← IO.mkRef ({} : NameMap (Array Name))
  let cc? : Option CacheCtx ← match opts.cacheDir with
    | some d =>
      if opts.cacheSalt.isEmpty then
        throw (IO.userError "--cache needs --cache-salt")
      pure (some { dir := d, salt := opts.cacheSalt, verify := opts.cacheVerify,
                   sampleK := opts.cacheVerifySample, seed := opts.cacheSeed, pending := ← IO.mkRef #[],
                   verified := ← IO.mkRef 0, mismatches := ← IO.mkRef 0, memo := ← IO.mkRef {},
                   hits := ← IO.mkRef 0, misses := ← IO.mkRef 0, uncacheable := ← IO.mkRef 0 })
    | none => pure none
  let ctx : Core.Context := { fileName := "<d2049_witness>", fileMap := default, maxHeartbeats := 0 }
  let act : MetaM (Nat × Nat × Nat × Nat × Nat × Array String) := do
    let mut allLogs : Array String := #[]
    let mut checked := 0
    let mut openCnt := 0
    let mut baseCnt := 0
    let mut genCnt := 0
    let mut failed := 0
    let mut visited : Std.HashSet Name := {}
    let mut usedKeys : Std.HashSet String := {}
    let env ← getEnv
    let bump := fun (st : ClaimStatus) (o b g f : Nat) =>
      match st with
      | .ok => (o, b, g, f)
      | .okGeneric => (o, b, g + 1, f)
      | .openDebt => (o + 1, b, g, f)
      | .baselineLegacy => (o, b + 1, g, f)
      | .fail => (o, b, g, f + 1)
    -- 1. Check ALL exported theorems declared directly in target modules (H1: never skip witnesses!)
    for m in modNames do
      let some idx := env.getModuleIdx? m | continue
      let mdata := env.header.moduleData[idx.toNat]!
      let isCited := opts.citedMods.contains m
      for c in mdata.constNames do
        if isInternalDecl env c then continue
        let some ci := env.find? c | continue
        let isThm ← match ci with
          | .thmInfo _ => pure true
          | .defnInfo d => isProp d.type
          | _ => pure false
        unless isThm do continue
        visited := visited.insert c
        checked := checked + 1
        let key := c.toString
        if byKey.contains key then usedKeys := usedKeys.insert key
        let (logs, st) ← checkOneClaimC cc? axCache m none key c [] (byKey.get? key) (baseMap.get? key)
          isCited opts.citedLegacyAllow opts.allowlist opts.maxHeartbeats opts.scanMode
        allLogs := allLogs ++ logs
        let (o, b, g, f) := bump st openCnt baseCnt genCnt failed
        openCnt := o; baseCnt := b; genCnt := g; failed := f
    -- 2. Resolve `export` aliases in target modules (pExportAlias)
    for m in modNames do
      let some idx := env.getModuleIdx? m | continue
      let entries := aliasExtension.getModuleEntries env idx
      let isCited := opts.citedMods.contains m
      for (aliasName, targetName) in entries do
        if visited.contains targetName then continue
        let some ci := env.find? targetName | continue
        let isThm ← match ci with
          | .thmInfo _ => pure true
          | .defnInfo d => isProp d.type
          | _ => pure false
        unless isThm do continue
        visited := visited.insert targetName
        checked := checked + 1
        let key := targetName.toString
        if byKey.contains key then usedKeys := usedKeys.insert key
        let (logs, st) ← checkOneClaimC cc? axCache m (some aliasName) key targetName [] (byKey.get? key)
          (baseMap.get? key) isCited opts.citedLegacyAllow opts.allowlist opts.maxHeartbeats opts.scanMode
        allLogs := allLogs ++ logs
        let (o, b, g, f) := bump st openCnt baseCnt genCnt failed
        openCnt := o; baseCnt := b; genCnt := g; failed := f
    -- 3. Check cited-instance rows (`claim@arg1,...`) and, when --check-all-rows is set,
    -- every plain registry row not yet checked in Loops 1-2 (resolves namespace != module, T2).
    for r in regRows do
      let shouldCheck := !r.citedArgs.isEmpty || ((opts.checkAllRows || opts.checkKeys.contains r.claimKey) && !usedKeys.contains r.claimKey)
      if !shouldCheck then continue
      checked := checked + 1
      usedKeys := usedKeys.insert r.claimKey
      let m := match env.getModuleIdxFor? r.claimConst with
        | some idx => env.header.moduleNames[idx.toNat]!
        | none => `_unknown
      let isCited := !r.citedArgs.isEmpty || opts.citedMods.contains m
      let (logs, st) ← checkOneClaimC cc? axCache m none r.claimKey r.claimConst r.citedArgs (some r)
        (baseMap.get? r.claimConst.toString) isCited opts.citedLegacyAllow opts.allowlist opts.maxHeartbeats opts.scanMode
      allLogs := allLogs ++ logs
      let (o, b, g, f) := bump st openCnt baseCnt genCnt failed
      openCnt := o; baseCnt := b; genCnt := g; failed := f
    -- LOW: warn on unused registry rows
    if opts.checkKeys.isEmpty then
      for r in regRows do
        if !usedKeys.contains r.claimKey then
          allLogs := allLogs.push s!"WARN\tUNUSED\t{r.claimKey}\tunused registry row"
    if let some cc := cc? then
      let (vl, vf) ← cacheVerifySample cc
      allLogs := allLogs ++ vl
      failed := failed + vf
    return (checked, openCnt, baseCnt, genCnt, failed, allLogs)
  let ((checked, openCnt, baseCnt, genCnt, failed, logs), _) ← (act.run' {} {}).toIO ctx { env }
  for l in logs do IO.println l
  let totalFailed := failed + regErrs.size + baseErrs.size
  IO.println s!"SUMMARY\tchecked={checked}\topen={openCnt}\tbaseline={baseCnt}\tgeneric={genCnt}\tfailed={totalFailed}"
  if let some cc := cc? then   -- stderr: stdout stays byte-identical to an uncached run
    IO.eprintln s!"CACHE\thits={← cc.hits.get}\tmisses={← cc.misses.get}\tuncacheable={← cc.uncacheable.get}\tverified={← cc.verified.get}\tmismatches={← cc.mismatches.get}"
  return if totalFailed == 0 then 0 else 1
