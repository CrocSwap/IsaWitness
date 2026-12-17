/- SPDX-License-Identifier: Apache-2.0 -/
/-
tools/checks/d2049_witness.lean: Mechanical D2049 non-vacuity witness gate (Doug D2189).

For every exported theorem in the target modules (including targets of `export` aliases via
`aliasExtension`), generates the canonical joint witness type from the claim's full kernel
telescope (explicit, implicit, instance, autoParam/optParam, section/`include`d binders):
  `∀ [allowlisted classes], ∃ (data binders), H1 ∧ ... ∧ Hn`
and checks that the single registered witness constant in the TSV registry:
  1. exists in the environment,
  2. has kernel type definitionally equal (`isDefEq`, with finite heartbeat budget) to the
     generated joint type (never trusting an author-stated witness type; alpha-equivalent &
     def-unfolding via `isDefEq`, reordered binders/conjuncts fail), and
  3. depends only on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Security invariants (burn-5-3007 audit):
  - Registered witnesses are NEVER exempted from being checked as claims (H1): true witnesses
    are closed (`∃ ...` with no outer Prop hypotheses, or only allowlisted classes), and closed
    claims reject any registry row naming a witness.
  - `kind = open` rows require a Doug ruling id (`D<digits>`) in the note column (H2), emit
    `WARN OPEN` lines, and are counted in `SUMMARY open=N`.
  - OPEN (M1, tracked for Piece 3): downstream cited instances (`claim@args`) are checked when
    registered, but automatic ingestion of downstream citations (e.g. CertiFFI `claims.tsv`) is
    wired in Piece 3; uncited generic witnesses emit `INFO generic` and are counted in
    `SUMMARY generic=N`.

Usage:
  lean --run tools/checks/d2049_witness.lean [--registry <tsv>] [--allowlist <c1,c2,...>]
       [--max-heartbeats <N>] [--scan] <module>...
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

/-- Generate the canonical joint witness type from a claim's type:
  - Allowlisted `[C]` (`instImplicit` whose head is in `allowlist`) stay outer `∀ [C], ...`
  - All other binders (explicit, implicit, non-allowlisted instance, autoParam, section/include)
    are folded right-to-left: Prop binders become `H_i ∧ ...` (or `∃ (_ : H_i), ...` if dependent),
    non-Prop binders become `∃ x, ...` once any Prop hypothesis exists.
  Returns `(genType?, usedAllowlist, hasGenericDataBinder)`. -/
def generateWitnessType (claimType : Expr) (allowlist : List Name) :
    MetaM (Option Expr × Array Name × Bool) := do
  forallTelescope claimType fun fvars _ => do
    let mut allowFVars : Array Expr := #[]
    let mut allowNames : Array Name := #[]
    let mut otherFVars : Array Expr := #[]
    for fv in fvars do
      let ldecl ← fv.fvarId!.getDecl
      let isAllow := ldecl.binderInfo == .instImplicit &&
        match typeHeadConst ldecl.type with
        | some cn => allowlist.contains cn
        | none => false
      if isAllow then
        allowFVars := allowFVars.push fv
        if let some cn := typeHeadConst ldecl.type then
          allowNames := allowNames.push cn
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
    | none => return (none, allowNames, false)
    | some body =>
      let full ← mkForallFVars allowFVars body
      return (some full, allowNames, hasData)

def isEqnSuffix (s : String) : Bool :=
  s.startsWith "eq_" && s.length > 3 && (s.drop 3).all Char.isDigit

def isInternalDecl (env : Environment) (n : Name) : Bool :=
  isPrivateName n ||
  Lean.isAuxRecursor env n ||
  Lean.isNoConfusion env n ||
  Lean.Meta.isMatcherCore env n ||
  match n with
  | .str _ s =>
    s.startsWith "_proof_" || s.startsWith "_match_" || s.startsWith "_eq_" ||
    isEqnSuffix s || s == "injEq" || s == "sizeOf_spec" || s == "noConfusion"
  | _ => false

def checkAxiomsStd3 (c : Name) : CoreM (List Name) := do
  let axs ← Lean.collectAxioms c
  return axs.toList.filter fun ax => !std3Axioms.contains ax

/-- Run `isDefEq` under a finite heartbeat budget; exhaustion returns `.error`. -/
def boundedIsDefEq (a b : Expr) (maxHB : Nat) : MetaM (Except String Bool) := do
  let startHB ← IO.getNumHeartbeats
  let ctx ← readThe Core.Context
  let budget := if maxHB == 0 then 0 else maxHB * 1000
  try
    let res ← withTheReader Core.Context
      (fun c => { c with initHeartbeats := startHB, maxHeartbeats := budget })
      (isDefEq a b)
    return .ok res
  catch e =>
    let msg ← e.toMessageData.toString
    return .error s!"isDefEq heartbeat/error budget exhausted (undetermined): {msg}"

inductive ClaimStatus where
  | ok
  | okGeneric
  | openDebt
  | fail

def checkOneClaim (originMod : Name) (viaAlias : Option Name) (claimKey : String)
    (claimConst : Name) (citedArgs : List String) (regRow? : Option RegRow)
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
  let (genTy?, usedAllow, hasGenericData) ← generateWitnessType claimTyInst allowlist
  for a in usedAllow do
    logs := logs.push s!"INFO\tallowlist\t{claimKey}\t{a}"
  match genTy? with
  | none =>
    -- H1(ii): closed claims take NO witness row (prevents witness-shielding attack).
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
    match regRow? with
    | none =>
      logs := logs.push s!"FAIL\t{originMod}\t{claimKey}{viaStr}\tno witness registered"
      return (logs, .fail)
    | some row =>
      -- H2: open rows require a Doug ruling id (D<digits>) and emit WARN OPEN.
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
        let badAx ← checkAxiomsStd3 witName
        if !badAx.isEmpty then
          logs := logs.push s!"FAIL\t{originMod}\t{claimKey}{viaStr}\twitness '{witName}' uses non-std3 axiom(s): {badAx}"
          return (logs, .fail)
        if citedArgs.isEmpty && hasGenericData then
          logs := logs.push s!"INFO\tgeneric\t{claimKey}\tgeneric witness; citations at a fixed instance need their own row"
          logs := logs.push s!"OK\t{originMod}\t{claimKey}{viaStr}\twitness={witName} std3"
          return (logs, .okGeneric)
        logs := logs.push s!"OK\t{originMod}\t{claimKey}{viaStr}\twitness={witName} std3"
        return (logs, .ok)

structure CliOpts where
  registry : Option System.FilePath := none
  allowlist : List Name := []
  maxHeartbeats : Nat := 400000
  scanMode : Bool := false
  mods : List String := []

partial def parseArgs (args : List String) (o : CliOpts) : IO CliOpts := do
  match args with
  | [] => return o
  | "--registry" :: p :: rest => parseArgs rest { o with registry := some p }
  | "--allowlist" :: s :: rest =>
    let ns := (s.splitOn ",").filter (!·.isEmpty) |>.map String.toName
    parseArgs rest { o with allowlist := o.allowlist ++ ns }
  | "--max-heartbeats" :: n :: rest =>
    parseArgs rest { o with maxHeartbeats := n.toNat?.getD 400000 }
  | "--scan" :: rest => parseArgs rest { o with scanMode := true }
  | m :: rest => parseArgs rest { o with mods := o.mods ++ [m] }

unsafe def main (args : List String) : IO UInt32 := do
  let opts ← parseArgs args {}
  if opts.mods.isEmpty then
    IO.eprintln "Usage: d2049_witness.lean [--registry <tsv>] [--allowlist c1,c2] [--max-heartbeats N] [--scan] <mod>..."
    return 2
  let mut regRows : Array RegRow := #[]
  let mut regErrs : Array String := #[]
  if let some regPath := opts.registry then
    let (rs, es) ← parseRegistry regPath
    regRows := rs
    regErrs := es
  for e in regErrs do IO.println e
  let mut byKey : Std.HashMap String RegRow := {}
  let mut citedRows : Array RegRow := #[]
  for r in regRows do
    byKey := byKey.insert r.claimKey r
    if !r.citedArgs.isEmpty then
      citedRows := citedRows.push r
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let modNames := opts.mods.map String.toName
  let env ← importModules (modNames.map ({ module := · })).toArray {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<d2049_witness>", fileMap := default, maxHeartbeats := 0 }
  let act : MetaM (Nat × Nat × Nat × Nat × Array String) := do
    let mut allLogs : Array String := #[]
    let mut checked := 0
    let mut openCnt := 0
    let mut genCnt := 0
    let mut failed := 0
    let mut visited : Std.HashSet Name := {}
    let env ← getEnv
    let bump := fun (st : ClaimStatus) (o g f : Nat) =>
      match st with
      | .ok => (o, g, f)
      | .okGeneric => (o, g + 1, f)
      | .openDebt => (o + 1, g, f)
      | .fail => (o, g, f + 1)
    -- 1. Check ALL exported theorems declared directly in target modules (H1: never skip witnesses!)
    for m in modNames do
      let some idx := env.getModuleIdx? m | continue
      let mdata := env.header.moduleData[idx.toNat]!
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
        let (logs, st) ← checkOneClaim m none key c [] (byKey.get? key) opts.allowlist
          opts.maxHeartbeats opts.scanMode
        allLogs := allLogs ++ logs
        let (o, g, f) := bump st openCnt genCnt failed
        openCnt := o; genCnt := g; failed := f
    -- 2. Resolve `export` aliases in target modules (pExportAlias; H1: never skip witnesses!)
    for m in modNames do
      let some idx := env.getModuleIdx? m | continue
      let entries := aliasExtension.getModuleEntries env idx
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
        let (logs, st) ← checkOneClaim m (some aliasName) key targetName [] (byKey.get? key)
          opts.allowlist opts.maxHeartbeats opts.scanMode
        allLogs := allLogs ++ logs
        let (o, g, f) := bump st openCnt genCnt failed
        openCnt := o; genCnt := g; failed := f
    -- 3. Check cited-instance rows (`claim@arg1,...`)
    for r in citedRows do
      checked := checked + 1
      let m := match env.getModuleIdxFor? r.claimConst with
        | some idx => env.header.moduleNames[idx.toNat]!
        | none => `_unknown
      let (logs, st) ← checkOneClaim m none r.claimKey r.claimConst r.citedArgs (some r)
        opts.allowlist opts.maxHeartbeats opts.scanMode
      allLogs := allLogs ++ logs
      let (o, g, f) := bump st openCnt genCnt failed
      openCnt := o; genCnt := g; failed := f
    return (checked, openCnt, genCnt, failed, allLogs)
  let ((checked, openCnt, genCnt, failed, logs), _) ← (act.run' {} {}).toIO ctx { env }
  for l in logs do IO.println l
  let totalFailed := failed + regErrs.size
  IO.println s!"SUMMARY\tchecked={checked}\topen={openCnt}\tgeneric={genCnt}\tfailed={totalFailed}"
  return if totalFailed == 0 then 0 else 1
