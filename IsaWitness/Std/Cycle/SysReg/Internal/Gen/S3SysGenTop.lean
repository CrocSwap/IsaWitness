module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.AutoGen
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Bind
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Bind
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.NoOkW
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.NoOkW
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPmuMask
public meta import Lean

/-!
`#sys_gen_top f`: the generator's terminal-mode (`okT`) root statement for `f` with three extra binders, the dispatcher
premises `ctx : SysRegCtx W sX`, `hOpen : OpenRootsOK W sX`, `hUnalloc : UnallocOK W sX` (decision 142), so the
dispatcher lemma `okT.AArch64_AutoGen_SysReg{Read,Write}` applies by `g_known okT` with its side goals closed by
assumption. A copy of `sysStmt` / `sysAttempt` (S3SysGenProbe) with that statement; callees use the stock driver.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Lean Elab Term Meta in
/-- The mode-`mode` statement of `f`: `∀ W sX [hWd] [hW] xs, G Pre Is (ExecW sX) (ExcTakenDone W sX) (f xs)`.
Modes 0 (strong) and 1 (terminal) take `hWd : W.Pairwise Disj` and, given a write list `U`,
`hW : ∀ l ∈ U, l ∈ W`. -/
meta def sysStmtTop (mode : Nat) (f : Expr) (U? : Option (List Expr)) (UE? : Option Expr := none) : TermElabM Expr := do
  withLocalDeclD `W (Lean.mkConst ``Footprint) fun W => withLocalDeclD `sX (Lean.mkConst ``State) fun sX => do
    let mut hs : Array (Name × Expr) := #[]
    let fpTy ← elabTerm (← `(WriteFpOK $(← exprToSyntax W))) none
    let a64Ty ← elabTerm (← `(($(← exprToSyntax sX) : State).regs.PSTATE.nRW = 0#1)) none
    synthesizeSyntheticMVarsNoPostponing
    hs := hs.push (`hFp, ← instantiateMVars fpTy)
    hs := hs.push (`ha64, ← instantiateMVars a64Ty)
    if mode < 2 then
      hs := hs.push (`hWd, ← mkAppM ``List.Pairwise #[Lean.mkConst ``Exception.Disj, W])
      let UL? ← match UE?, U? with
        | some ue, _ => pure (some ue)
        | none, some U => pure (some (← mkListLit (Lean.mkConst ``Loc) U))
        | none, none => pure none
      if let some UL := UL? then
        let ty ← elabTerm (← `(∀ l ∈ $(← exprToSyntax UL), l ∈ $(← exprToSyntax W))) none
        synthesizeSyntheticMVarsNoPostponing
        hs := hs.push (`hW, ← instantiateMVars ty)
      if (← sysHasEL3Trap f) && (← getEnv).contains `IsaWitness.Std.Cycle.Proof.SysGen.EL3SysTrapsAt then
        hs := hs.push (`hT, ← mkAppM `IsaWitness.Std.Cycle.Proof.SysGen.EL3SysTrapsAt #[W, sX])
      if (← sysHasPmuRead f) && (← getEnv).contains `IsaWitness.Std.Cycle.Proof.SysGen.PerfOffAt then
        hs := hs.push (`hP, ← mkAppM `IsaWitness.Std.Cycle.Proof.SysGen.PerfOffAt #[W, sX])
      if (← sysHasSpmTest f) && (← getEnv).contains `IsaWitness.Std.Cycle.Proof.SysGen.SpmOffAt then
        hs := hs.push (`hS, ← mkAppM `IsaWitness.Std.Cycle.Proof.SysGen.SpmOffAt #[W, sX])
      if (← sysHasMdselr f) && (← getEnv).contains `IsaWitness.Std.Cycle.Proof.dbgCfgLocs then
        let dTy ← elabTerm (← `(IsaWitness.Std.DebugResourcesWellFormed ($(← exprToSyntax sX) : State).regs)) none
        let dcl ← exprToSyntax (Lean.mkConst `IsaWitness.Std.Cycle.Proof.dbgCfgLocs)
        let dwTy ← elabTerm (← `(∀ k ∈ ($dcl : List Loc), ∀ l ∈ $(← exprToSyntax W),
          IsaWitness.Std.UserView.LocAlg.overlap k l = false)) none
        synthesizeSyntheticMVarsNoPostponing
        hs := hs.push (`hD, ← instantiateMVars dTy)
        hs := hs.push (`hDW, ← instantiateMVars dwTy)
    hs := hs.push (`ctx, ← mkAppM ``IsaWitness.Std.Cycle.Proof.SysGen.SysRegCtx #[W, sX])
    hs := hs.push (`hOpen, ← mkAppM ``IsaWitness.Std.Cycle.Proof.SysGen.OpenRootsOK #[W, sX])
    hs := hs.push (`hUnalloc, ← mkAppM ``IsaWitness.Std.Cycle.Proof.SysGen.UnallocOK #[W, sX])
    withLocalDeclsDND hs fun hv => do
      forallTelescope (← inferType f) fun xs _ => do
        let inv ← mkAppM ``ExecInvW #[W, sX]
        let ew ← mkAppM ``ExecW #[sX]
        let e ← mkAppM ``ExcTakenDone #[W, sX]
        let (pre, is) := match mode with | 0 => (inv, inv) | 1 => (inv, ew) | _ => (ew, ew)
        let body ← mkAppM ``G #[pre, is, ew, e, mkAppN f xs]
        -- Per-register system-register functions: the transfer register index `t : Int` is an argument
        -- precondition `0 ≤ t ∧ t ≤ 31` (boss 22:46Z; the dispatcher passes `UInt` of the 5-bit `Rt`).
        let fs := (f.constName?.getD .anonymous).toString
        let isPerReg := true
        let tIdx? ← xs.findIdxM? fun x => do
          return (← x.fvarId!.getUserName) == `t && (← isDefEq (← inferType x) (Lean.mkConst ``Int))
        match isPerReg, tIdx? with
        | true, some i =>
          let t := xs[i]!
          let ty ← elabTerm (← `(0 ≤ $(← exprToSyntax t) ∧ $(← exprToSyntax t) ≤ 31)) none
          synthesizeSyntheticMVarsNoPostponing
          withLocalDeclD `ht (← instantiateMVars ty) fun ht =>
            mkForallFVars (#[W, sX] ++ hv ++ xs ++ #[ht]) body
        | _, _ => mkForallFVars (#[W, sX] ++ hv ++ xs) body


open Lean Elab Term Meta in
/-- Try the mode-`mode` lemma `pfx.n` (strong/terminal: harvest pass then proof pass). -/
meta def sysAttemptTop (n : Name) (mode : Nat) (pfx : Name) (hb : Nat) : TermElabM (Bool × List (Lean.Name × Nat) × Bool × String) := do
  let lem := nsG ++ pfx ++ n
  if (← getEnv).contains lem then return (true, [], false, "")
  let saved ← saveState
  let f ← mkConstWithFreshMVarLevels n
  let fail (a : (Bool × List (Lean.Name × Nat) × Bool × String)) : TermElabM (Bool × List (Lean.Name × Nat) × Bool × String) := do
    if (← IO.getEnv "SYS_GEN_DEBUG").isSome then IO.eprintln s!"[sys_gen] {n} m{mode}: {a.2.2.2}"
    saved.restore
    return a
  let classify (gs : List MVarId) : TermElabM (Bool × List (Lean.Name × Nat) × Bool × String) :=
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 2000000 * 1000 }) <| Core.withCurrHeartbeats do
    let mut miss : List (Lean.Name × Nat) := []
    for g in gs do
      if let some m ← missingCallee? g then
        unless miss.contains m do miss := miss ++ [m]
    unless miss.isEmpty do
      return (false, miss, false, s!"needs {miss.length}: {miss.head!.1} m{miss.head!.2}")
    let w ← gs.anyM (fun g => (writeGoal g : MetaM Bool))
    let mut why := ""
    for g in gs do
      if (← g.withContext do memGoalList? (← instantiateMVars (← g.getType))).isNone then
        why := ← goalStr g; break
    return (false, [], w, s!"open: {why}")
  let mut U? : Option (List Expr) := none
  -- Single pass: `hW` over a write list held as an opaque metavariable (nothing in the pass can assign it); the
  -- collected writes are filled in afterwards and the membership side goals closed. Any mismatch: two passes.
  if mode < 2 && (← IO.getEnv "SYS_GEN_TWOPASS").isNone then
    let Umv ← mkFreshExprMVar (mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``Loc)) .syntheticOpaque
    let stmt1 ← sysStmtTop mode f none (some Umv)
    let r1 ← sysRun n stmt1 mode true hb
    if let some (mv1, gs) := r1 then
      let mut U : Array Expr := #[]
      let mut mems : List MVarId := []
      let mut open_ : List MVarId := []
      let mut bad := false
      for g in gs do
        match ← g.withContext do memGoalList? (← instantiateMVars (← g.getType)) with
        | some es =>
          mems := mems ++ [g]
          for e in es do
            let e ← instantiateMVars e
            if e.hasFVar || e.hasMVar then bad := true
            unless U.contains e do U := U.push e
        | none => open_ := open_ ++ [g]
      if !open_.isEmpty then return ← fail (← classify open_)
      if !bad then
        -- callee `hW` applications may already have unified the list (it is then one of the lists the two-pass
        -- run would union, so the hypothesis is no larger); otherwise fill in the collected writes
        unless ← Umv.mvarId!.isAssigned do
          Umv.mvarId!.assign (← mkListLit (Lean.mkConst ``Loc) U.toList)
        let closeT ← `(tactic| first | sys_le | (sys_side; assumption) | (sys_side; sys_mem) | (sys_side; sys_el_eq))
        let mut allClosed := true
        for g in mems do
          let rest ← tryCatchRuntimeEx (do
              withTheReader Core.Context (fun c => { c with maxHeartbeats := 2000000 * 1000 }) <| Core.withCurrHeartbeats <|
                Lean.Elab.Tactic.run g (Lean.Elab.Tactic.evalTactic closeT))
            (fun _ => pure [g])
          unless rest.isEmpty do allClosed := false
        if allClosed then
          let v ← instantiateMVars mv1
          let stmt ← instantiateMVars stmt1
          if !(v.hasMVar || v.hasSorry || stmt.hasMVar || stmt.hasLevelMVar || v.hasLevelMVar) then
            let lvls := (collectLevelParams {} stmt).params.toList
            let okAdd ← try
                addDecl (Declaration.thmDecl { name := lem, levelParams := lvls, type := stmt, value := v }); pure true
              catch _ => pure false
            if okAdd then
              let ax ← Lean.collectAxioms lem
              if ax.any (fun x => !([``propext, ``Classical.choice, ``Quot.sound].contains x)) then
                return ← fail (false, [], false, "axioms")
              if let some p ← IO.getEnv "SYS_GEN_STATS" then
                let h ← IO.FS.Handle.mk p .append
                h.putStrLn s!"{n}\tsingle-pass OK"
              return (true, [], false, "")
    if let some p ← IO.getEnv "SYS_GEN_STATS" then
      let h ← IO.FS.Handle.mk p .append
      let why ← match r1 with
        | none => pure "run error"
        | some (mv1, gs) => do
          let v ← instantiateMVars mv1
          pure s!"gs={gs.length} Uassigned={← Umv.mvarId!.isAssigned} vMVar={v.hasMVar} vSorry={v.hasSorry} U={(← instantiateMVars Umv).approxDepth}"
      h.putStrLn s!"{n}\tsingle-pass FALLBACK {why}"
    saved.restore
  if mode < 2 then
    let stmt1 ← sysStmtTop mode f none
    sysRecRef.set #[]; sysModeRef.set 1
    let r1 ← sysRun n stmt1 mode false hb
    sysModeRef.set 0
    let some (_, gs) := r1 | return ← fail (false, [], false, "pass 1 error")
    let mut U : Array Expr := #[]
    let mut open_ : List MVarId := []
    for g in gs do
      match ← g.withContext do memGoalList? (← instantiateMVars (← g.getType)) with
      | some es => for e in es do
          let e ← instantiateMVars e
          if e.hasFVar || e.hasMVar then return ← fail (false, [], false, "write location depends on a local")
          unless U.contains e do U := U.push e
      | none => open_ := open_ ++ [g]
    unless open_.isEmpty do return ← fail (← classify open_)
    saved.restore
    U? := some U.toList
  let stmt ← sysStmtTop mode f U?
  if U?.isSome && (← IO.getEnv "SYS_GEN_NOREPLAY").isNone then
    sysCurRef.set 0; sysModeRef.set 2
  let r2 ← sysRun n stmt mode U?.isSome hb
  sysModeRef.set 0
  let some (mv, gs) := r2 | return ← fail (false, [], false, "pass 2 error")
  unless gs.isEmpty do return ← fail (← classify gs)
  let v ← instantiateMVars mv
  let stmt ← instantiateMVars stmt
  if v.hasMVar || v.hasSorry || stmt.hasMVar || stmt.hasLevelMVar || v.hasLevelMVar then
    return ← fail (false, [], false, "unassigned metavariables or sorry")
  let lvls := (collectLevelParams {} stmt).params.toList
  try
    addDecl (Declaration.thmDecl { name := lem, levelParams := lvls, type := stmt, value := v })
  catch ex => return ← fail (false, [], false, s!"kernel: {(← ex.toMessageData.toString).take 300}")
  let ax ← Lean.collectAxioms lem
  if ax.any (fun x => !([``propext, ``Classical.choice, ``Quot.sound].contains x)) then
    return ← fail (false, [], false, "axioms")
  return (true, [], false, "")


open Lean Elab Tactic Meta in
/-- Cheap guard: the goal's program is a bind whose head (under `liftM`/`monadLift`) mentions the dispatcher. -/
elab "sys_autogen_head" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some p := t.getAppArgs.back? | throwError "no program"
  let p := p.consumeMData
  unless p.isAppOfArity ``Bind.bind 6 do throwError "not a bind"
  let x := (p.getArg! 4).consumeMData
  let hit := (x.find? fun e => e.isConstOf ``ArmFull.Functions.AArch64_AutoGen_SysRegRead ||
    e.isConstOf ``ArmFull.Functions.AArch64_AutoGen_SysRegWrite).isSome
  unless hit && IsaWitness.Std.Kit.Closure.sizeUpTo 400 x < 400 do throwError "head is not the dispatcher"

open Lean Elab Tactic Meta in
/-- Decision 142/146: the dispatcher call inside `AArch64_SysRegRead` / `AArch64_SysRegWrite` switches to weak
mode through pipeline's terminal bind rules; their premises are in the top statement (by assumption). -/
elab "sys_autogen_apply" : tactic => do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let isRead := (t.getAppArgs.back!.find? fun e => e.isConstOf ``ArmFull.Functions.AArch64_AutoGen_SysRegRead).isSome
  -- pick the lemma by head: trying the other dispatcher's lemma would whnf-unfold both dispatchers
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 400000 * 1000 }) <| Core.withCurrHeartbeats <| do
    if isRead then
      evalTactic (← `(tactic| (try unfold liftM);
        refine ge_sysRegRead_autoGen_bind_cc (by assumption) (by assumption) (by assumption) _ _ _ _ _ _ _
          (by assumption) (fun _ _ => ?_)))
    else
      evalTactic (← `(tactic| (try unfold liftM);
        refine ge_sysRegWrite_autoGen_bind_rmr (by assumption) (by assumption) (by assumption) _ _ _ _ _ _ _
          (by assumption) (fun _ _ => ?_)))

macro_rules
  | `(tactic| sys_step) => `(tactic| sys_autogen_head; sys_autogen_apply)

/-- Decision 152: the CCSIDR suffix branch after the Read dispatcher is cut by `hcc` (pipeline's `_cc` rule). -/
macro_rules
  | `(tactic| sys_step) => `(tactic| first
      | refine ge_ite_neg (by assumption) ?_
      | refine g_ite_neg (by assumption) ?_
      | (refine ge_ite_neg (fun h => ?_) ?_; focus (rw [Bool.and_eq_true] at h; exact absurd h.1 (by assumption))))

open Lean Elab Command Meta in
/-- Closure of `n` in mode `mode` (0 strong `okS`, 1 terminal `okT`, 2 weak `okW`) with the top statement; callees
generated on demand by the stock driver. -/
meta def topRun (n : Name) (mode : Nat) (pfx : Name) (hb : Nat) : TermElabM Bool := do
  let t0 ← IO.monoMsNow
  let mut tried : List (Name × Nat) := []
  for _ in [0:40] do
    let a ← (do
      let saved ← saveState
      tryCatchRuntimeEx
        (withTheReader Core.Context (fun c => { c with maxHeartbeats := 4000000 * 1000 }) <|
          Core.withCurrHeartbeats <| sysAttemptTop n mode pfx hb)
        (fun ex => do saved.restore; return (false, [], false, s!"escaped: {((← ex.toMessageData.toString).take 200)}")))
    logLine s!"{n}\tm{mode}\t{if a.1 then "OK" else "--"}\t{(← IO.monoMsNow) - t0}\t{a.2.2.2}"
    if a.1 then return true
    let fresh := a.2.1.filter (fun m => !tried.contains m)
    if fresh.isEmpty then return false
    for (g, gm) in fresh do
      tried := (g, gm) :: tried
      discard <| sysEnsure g gm hb [n]
  return false

open Lean Elab Command Meta in
meta def topCmd (roots : Array (TSyntax `ident)) (mode : Nat) (pfx : Name) : CommandElabM Unit := do
  let hb := min 4000000 ((← IO.getEnv "SYS_GEN_HB").bind String.toNat? |>.getD 400000)
  for r in roots do
    let t0 ← IO.monoMsNow
    let ok ← liftTermElabM <| topRun r.getId mode pfx hb
    logInfo m!"#sys_gen_top m{mode} {r.getId}: {if ok then "OK" else "FAIL"} ({(← IO.monoMsNow) - t0} ms)"

/-- Terminal mode (`okT`). -/
elab "#sys_gen_top " roots:ident* : command => topCmd roots 1 `okT
/-- Strong mode (`okS`). -/
elab "#sys_gen_top_s " roots:ident* : command => topCmd roots 0 `okS
/-- Weak mode (`okW`, `ExecW → ExecW`). -/
elab "#sys_gen_top_w " roots:ident* : command => topCmd roots 2 `okW

end IsaWitness.Std.Cycle.Proof.SysGen
