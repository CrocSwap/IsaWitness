module
public import IsaWitness.ModelIface.Core.Interface.Laws
public meta import Lean
@[expose] public section
/-!
# ModelIface G: summary data (private)

`#g_sigs [f, ...]` computes, callees first, the summary of each listed monadic model function from
its body and
adds `IsaWitness.ModelIface.Summary.sig.f : FnSummary` with an exposed body (importers reduce it)
and `IsaWitness.ModelIface.Summary.wf.f : (sig.f).WF`. The masks are `maskOf` of the lists, so `WF`
is `rfl`.

The walk is today's SummaryAuto summary pass (written locations, raise kinds, model-error sources,
memory writes,
callee summaries) plus the read set and the `choice` flag (only the unlabelled `PreSail.choose`
changes
`choiceState`), which F's `FnSummary` adds.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace IsaWitness.ModelIface.Summary
set_option autoImplicit false
open IsaWitness.Std IsaWitness.ModelIface
open Lean Meta Elab Term Command

/-- A summary under construction. -/
structure SumData where
  writes : Array Expr := #[]
  reads : Array Expr := #[]
  elChange : Bool := false
  raises : Array Expr := #[]
  calls : Array Expr := #[]
  mayFail : Bool := false
  choice : Bool := false
  deriving Inhabited

meta def addUniq (acc es : Array Expr) : Array Expr :=
  es.foldl (fun a e => if a.contains e then a else a.push e) acc

meta def SumData.join (d e : SumData) : SumData :=
  { writes := addUniq d.writes e.writes, reads := addUniq d.reads e.reads,
    elChange := d.elChange || e.elChange, raises := addUniq d.raises e.raises,
    calls := addUniq d.calls e.calls, mayFail := d.mayFail || e.mayFail,
    choice := d.choice || e.choice }

meta def allRaiseKinds : Array Name :=
  #[``RaiseKind.undefined, ``RaiseKind.see, ``RaiseKind.implDef, ``RaiseKind.reservedEncoding,
    ``RaiseKind.exceptionTaken, ``RaiseKind.unpredictable, ``RaiseKind.constrainedUnpredictable,
    ``RaiseKind.sError]

meta def raiseKindOf? (c : Name) : Option Name :=
  match c with
  | ``ArmFull.exception.Error_Undefined => some ``RaiseKind.undefined
  | ``ArmFull.exception.Error_See => some ``RaiseKind.see
  | ``ArmFull.exception.Error_ImplementationDefined => some ``RaiseKind.implDef
  | ``ArmFull.exception.Error_ReservedEncoding => some ``RaiseKind.reservedEncoding
  | ``ArmFull.exception.Error_ExceptionTaken => some ``RaiseKind.exceptionTaken
  | ``ArmFull.exception.Error_Unpredictable => some ``RaiseKind.unpredictable
  | ``ArmFull.exception.Error_ConstrainedUnpredictable => some ``RaiseKind.constrainedUnpredictable
  | ``ArmFull.exception.Error_SError => some ``RaiseKind.sError
  | _ => none

/-- Constants whose presence means a model error may occur. -/
meta def failConsts : NameSet := NameSet.empty
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.assert |>.insert ``ArmFull.assert
  |>.insert ``ArmFull.loopFuelExhausted |>.insert ``ArmFull.recursionFuelExhausted
  |>.insert ``ArmFull.sailWhileFuelM |>.insert ``ArmFull.sailUntilFuelM
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at |>.insert ``ArmFull.sqrt_real
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.readByte
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.readBytes
  |>.insert `ArmFull.internal_pick_at |>.insert `ArmFull.internal_pick
  |>.insert `ArmFull.undefined_range_at
  |>.insert `ArmFull.undefined_range |>.insert `ArmFull.ConcurrencyInterfaceV1.sail_mem_read
  |>.insert `ArmFull.ConcurrencyInterfaceV1.read_ram
  |>.insert `Sail.ConcurrencyInterfaceV1.PreSail.internal_pick
  |>.insert `Sail.ConcurrencyInterfaceV1.PreSail.undefined_range
  |>.insert `Sail.ConcurrencyInterfaceV1.PreSail.read_ram
  |>.insert ``Sail.Error.Exit |>.insert ``Sail.Error.Unreachable
  |>.insert ``Sail.Error.InfiniteNondeterminisim |>.insert ``Sail.Error.OutOfMemoryRange
  |>.insert ``Sail.Error.Assertion |>.insert ``Sail.Error.FuelExhausted
  |>.insert ``Sail.Error.RealInexact

/-- Early-return blocks (v1: every raise kind and model errors). -/
meta def meConsts : NameSet := NameSet.empty
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run |>.insert ``ArmFull.SailME.run

meta def memWriteConsts : NameSet := NameSet.empty
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.writeByte
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.writeBytes
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_write
  |>.insert `ArmFull.ConcurrencyInterfaceV1.sail_mem_write
  |>.insert `ArmFull.ConcurrencyInterfaceV1.write_ram
  |>.insert `Sail.ConcurrencyInterfaceV1.PreSail.write_ram

meta def pstateFields : Array Name :=
  #[``PField.D, ``PField.A, ``PField.I, ``PField.F, ``PField.EXLOCK, ``PField.PAN, ``PField.UAO,
    ``PField.DIT, ``PField.TCO, ``PField.PM, ``PField.PPEND, ``PField.BTYPE, ``PField.ZA,
        ``PField.SM,
    ``PField.ALLINT, ``PField.SS, ``PField.IL, ``PField.EL, ``PField.nRW, ``PField.SP, ``PField.Q,
    ``PField.GE, ``PField.SSBS, ``PField.IT, ``PField.J, ``PField.T, ``PField.E, ``PField.M]

meta def finLit (n i : Nat) : MetaM Expr :=
  mkAppOptM ``OfNat.ofNat #[some (mkApp (Lean.mkConst ``Fin) (mkRawNatLit n)), some (
      mkRawNatLit i), none]

/-- The canonical locations of register reference `r` (whole-register granularity). -/
meta def regLocs (r : Expr) : MetaM (Array Expr) := do
  let r ← whnfR (← instantiateMVars r)
  let some c :=
      r.getAppFn.constName? | throwError "regLocs: register reference is not a constant: {r}"
  let args := r.getAppArgs
  if c == ``ArmFull.Regs.ref_gpr then
    let some k := (← whnf args[0]!).rawNatLit? | throwError "regLocs: non-literal GPR index"
    return #[mkApp (Lean.mkConst ``Loc.gpr) (← mkAppOptM ``Fin.mk #[mkRawNatLit 31, mkRawNatLit k,
        args[1]!])]
  let s := c.getString!
  if c.getPrefix == ``ArmFull.Regs && s.startsWith "ref_" then
    let locC := Name.str ``Loc ("b" ++ (s.drop 4).toString)
    unless (← getEnv).contains locC do throwError "regLocs: no location constructor {locC} for {c}"
    return #[mkApp (Lean.mkConst locC) args[0]!]
  if c == ``ArmFull.Register.PSTATE then
    return #[Lean.mkConst ``Loc.nzcv] ++ pstateFields.map fun f => mkApp (
        Lean.mkConst ``Loc.pstate) (Lean.mkConst f)
  if c == ``ArmFull.Register._Z then
    return ← (List.range 32).toArray.mapM fun i => return mkApp (Lean.mkConst ``Loc.z) (
        ← finLit 32 i)
  if c == ``ArmFull.Register._P then
    return ← (List.range 16).toArray.mapM fun i => return mkApp (Lean.mkConst ``Loc.p) (
        ← finLit 16 i)
  if c.getPrefix == `ArmFull.Register then
    let f := Name.str ``RField s
    if (← getEnv).contains f then return #[mkApp (Lean.mkConst ``Loc.field) (Lean.mkConst f)]
  throwError "regLocs: unknown register reference {c}"

/-- A function taking a register reference (a field setter, inlined at its calls). -/
meta def takesRegRef (n : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? n | return false
  forallTelescope ci.type fun xs _ => do
    for x in xs do
      let t ← whnfR (← inferType x)
      if t.getAppFn.constName? == some ``Sail.ConcurrencyInterfaceV1.RegisterRef then return true
    return false

meta def writeHeads : NameSet := NameSet.empty
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.writeReg
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.writeRegRef
  |>.insert ``ArmFull.writeReg |>.insert ``ArmFull.writeRegRef

meta def readHeads : NameSet := NameSet.empty
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.readReg
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.readRegRef
  |>.insert ``ArmFull.readReg |>.insert ``ArmFull.readRegRef

meta def sigName (f : Name) : Name := `IsaWitness.ModelIface.Summary.sig ++ f
meta def wfName (f : Name) : Name := `IsaWitness.ModelIface.Summary.wf ++ f

/-- Read a generated summary literal back. -/
meta def readSig (n : Name) : MetaM SumData := do
  let some (.defnInfo d) := (← getEnv).find? n | throwError "readSig: no definition {n}"
  let v ← whnfR d.value
  let #[ws, _, rs, _, e, xs, cs, m, ch] :=
      v.getAppArgs | throwError "readSig: not an FnSummary literal: {n}"
  let list (l : Expr) : MetaM (Array Expr) := do
    let some ys := l.listLit? | throwError "readSig: not a list literal in {n}"
    return ys.2.toArray
  return { writes := ← list ws, reads := ← list rs, elChange := e.isConstOf ``Bool.true,
           raises := ← list xs, calls := ← list cs, mayFail := m.isConstOf ``Bool.true,
           choice := ch.isConstOf ``Bool.true }

/-- The summary of `e` (a function body, or an inlined setter instantiated at its call). -/
meta partial def summarize (self : Name) (e : Expr) (depth : Nat := 0) : MetaM SumData := do
  let mut d : SumData := {}
  for c in e.getUsedConstants do
    if failConsts.contains c then d := { d with mayFail := true }
    if meConsts.contains c then
      d := { d with raises := addUniq d.raises (allRaiseKinds.map Lean.mkConst), mayFail := true }
    if c == ``Sail.ConcurrencyInterfaceV1.PreSail.choose then d := { d with choice := true }
    if memWriteConsts.contains c then d := { d with calls := addUniq d.calls #[
        Lean.mkConst ``CallKind.write] }
    if let some k := raiseKindOf? c then d := { d with raises := addUniq d.raises #[
        Lean.mkConst k] }
    if c != self && (`ArmFull.Functions).isPrefixOf c && (← getEnv).contains (sigName c) then
      d := d.join (← readSig (sigName c))
  let apps ← IO.mkRef (#[] : Array Expr)
  let env ← getEnv
  let arity (h : Name) : Nat := match env.find? h with
    | some ci => ci.type.getForallBinderNames.length
    | none => 0
  e.forEach fun x => if x.isApp then
      match x.getAppFn.constName? with
      | some h =>
        if (writeHeads.contains h || readHeads.contains h || (`ArmFull.Functions).isPrefixOf h) &&
            x.getAppNumArgs == arity h then
          apps.modify (·.push x)
        else pure ()
      | none => pure ()
    else pure ()
  for x in ← apps.get do
    let h := x.getAppFn.constName!
    let args := x.getAppArgs
    if writeHeads.contains h then
      let r := args[args.size - 2]!
      if r.hasLooseBVars then
        if depth == 0 then throwError "summarize: register write with a bound reference in {self}"
        else continue
      let ls ← regLocs r
      d := { d with writes := addUniq d.writes ls }
      if ls.contains (mkApp (Lean.mkConst ``Loc.pstate) (Lean.mkConst ``PField.EL)) then
        d := { d with elChange := true }
    else if readHeads.contains h then
      let r := args[args.size - 1]!
      if r.hasLooseBVars then
        if depth == 0 then throwError "summarize: register read with a bound reference in {self}"
        else continue
      d := { d with reads := addUniq d.reads (← regLocs r) }
    else if h != self && (← takesRegRef h) && !(← getEnv).contains (
        sigName h) && !x.hasLooseBVars then
      let some (.defnInfo hd) := (← getEnv).find? h | continue
      if depth < 4 then
        let body := (
            hd.value.instantiateLevelParams hd.levelParams x.getAppFn.constLevels!).beta args
        d := d.join (← summarize h body (depth + 1))
  return d

meta def SumData.toExpr (d : SumData) : MetaM Expr := do
  let ws ← mkListLit (Lean.mkConst ``Loc) d.writes.toList
  let rs ← mkListLit (Lean.mkConst ``Loc) d.reads.toList
  let xs ← mkListLit (Lean.mkConst ``RaiseKind) d.raises.toList
  let cs ← mkListLit (Lean.mkConst ``CallKind) d.calls.toList
  let b (x : Bool) := if x then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  return mkAppN (Lean.mkConst ``FnSummary.mk)
    #[ws, mkApp (Lean.mkConst ``maskOf) ws, rs, mkApp (Lean.mkConst ``maskOf) rs, b d.elChange, xs,
        cs,
      b d.mayFail, b d.choice]

/-- Is `n` a monadic model function (its result type is an `EStateM`)? -/
meta def isMonadicFn (n : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? n | return false
  forallTelescope ci.type fun _ r => do
    let r ← whnfR r
    return r.getAppFn.constName? == some ``EStateM

/-- `#g_sigs [f, ...]`: the summaries of the listed functions, in the order given (callees first).
-/
elab "#g_sigs " "[" fs:ident,* "]" : command => do
  for f in fs.getElems do
    let n := f.getId
    let some (.defnInfo d) := (← getEnv).find? n | throwError "g_sigs: {n} is not a definition"
    let sd ← liftTermElabM (summarize n d.value)
    let sigE ← liftTermElabM sd.toExpr
    let sn := sigName n
    liftCoreM <| addDecl (forceExpose := true) <| Declaration.defnDecl
      { name := sn, levelParams := [], type := Lean.mkConst ``FnSummary, value := sigE,
        hints := .abbrev, safety := .safe }
    let wfT := mkApp (Lean.mkConst ``FnSummary.WF) (Lean.mkConst sn)
    let wfV ← liftTermElabM do
      let w ← mkEqRefl (mkApp (Lean.mkConst ``maskOf) (mkApp (Lean.mkConst ``FnSummary.writes) (
          Lean.mkConst sn)))
      let r ← mkEqRefl (mkApp (Lean.mkConst ``maskOf) (mkApp (Lean.mkConst ``FnSummary.reads) (
          Lean.mkConst sn)))
      mkAppM ``And.intro #[w, r]
    liftCoreM <| addDecl <| Declaration.thmDecl
      { name := wfName n, levelParams := [], type := wfT, value := wfV }

end IsaWitness.ModelIface.Summary
