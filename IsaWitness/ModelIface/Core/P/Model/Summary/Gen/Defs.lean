/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
public import IsaWitness.ModelIface.Core.P.Model.Closure.Core
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Copy
public meta import Lean

@[expose] public noncomputable section

/-!
# Effect summaries (S2): the generator

`#sum_gen root` proves, for every monadic `ArmFull.Functions` definition `f` reachable from `root`
(callees first,
the order of `#prop_gen`), a summary `Auto.sig.f : Summary` and a lemma `Auto.ok.f : ∀ xs, RespectsP
sig.f (f xs)`.

* **Summary pass** (meta, no proof): `sig.f` is computed from `f`'s body: the locations of every
register write,
  the exception kinds it names, model-error sources, memory writes, and the summaries of its
  callees.
* **Proof pass**: the closure rules below, one per construct the translation emits. A site rule's
side condition
  (a membership in `sig.f`'s lists or a callee's `Le`) is closed by `decide`. A callee is closed by
  its own lemma
  and `Le`, never by its body.
* Functions that take a register reference as an argument (the field setters `_set_*`) get no lemma.
They are
  inlined at each call, where the reference is a concrete register.

Early-return blocks (`PreSailME.run`) are v1-conservative: their target allows every raise kind and
model errors.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option Elab.async false

namespace IsaWitness.Std.SummaryPhase0.Gen
set_option autoImplicit false

open IsaWitness.Std IsaWitness.Std.SummaryPhase0
open IsaWitness.Std.Kit.Closure (St M)

/-- A `Sail.Error` that a run within `τ` may end in. -/
def Admissible (τ : Summary) : Sail.Error ArmFull.exception → Prop
  | .User u => RaiseKind.of u ∈ τ.raises
  | _ => τ.mayFail = true

section Rules
variable {τ : Summary}

end Rules

/-! ## Summary pass (meta) -/

open Lean Meta Elab Term Command Tactic

/-- A summary under construction: canonical-location terms, flags, raise-kind and call-kind terms.
  -/
structure SumData where
  writes : Array Expr := #[]
  elChange : Bool := false
  raises : Array Expr := #[]
  calls : Array Expr := #[]
  mayFail : Bool := false
  deriving Inhabited

meta def SumData.addW (d : SumData) (es : Array Expr) : SumData :=
  { d with writes := es.foldl (fun acc e => if acc.contains e then acc else acc.push e) d.writes }
meta def SumData.addR (d : SumData) (e : Expr) : SumData :=
  { d with raises := if d.raises.contains e then d.raises else d.raises.push e }
meta def SumData.addC (d : SumData) (e : Expr) : SumData :=
  { d with calls := if d.calls.contains e then d.calls else d.calls.push e }
meta def SumData.join (d e : SumData) : SumData :=
  let d := d.addW e.writes
  let d := e.raises.foldl SumData.addR d
  let d := e.calls.foldl SumData.addC d
  { d with elChange := d.elChange || e.elChange, mayFail := d.mayFail || e.mayFail }

meta def allRaiseKinds : Array Name :=
  #[``RaiseKind.undefined, ``RaiseKind.see, ``RaiseKind.implDef, ``RaiseKind.reservedEncoding,
    ``RaiseKind.exceptionTaken, ``RaiseKind.unpredictable, ``RaiseKind.constrainedUnpredictable,
        ``RaiseKind.sError]

meta def SumData.allRaises (d : SumData) : SumData :=
  (allRaiseKinds.foldl (fun d n => d.addR (Lean.mkConst n)) d)

/-- The raise kind named by an `ArmFull.exception` constructor. -/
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
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.readByte |>.insert
      ``Sail.ConcurrencyInterfaceV1.PreSail.readBytes
  -- the `ArmFull` specialisation wrappers (abbrevs) of the same primitives
  |>.insert `ArmFull.internal_pick_at |>.insert `ArmFull.internal_pick |>.insert
      `ArmFull.undefined_range_at
  |>.insert `ArmFull.undefined_range |>.insert `ArmFull.ConcurrencyInterfaceV1.sail_mem_read
  |>.insert `ArmFull.ConcurrencyInterfaceV1.read_ram
  |>.insert `Sail.ConcurrencyInterfaceV1.PreSail.internal_pick |>.insert
      `Sail.ConcurrencyInterfaceV1.PreSail.undefined_range
  |>.insert `Sail.ConcurrencyInterfaceV1.PreSail.read_ram
  -- non-`User` model errors thrown directly (`throw Error.Exit`, `throw (Error.Assertion _)`, ...)
  |>.insert ``Sail.Error.Exit |>.insert ``Sail.Error.Unreachable |>.insert
      ``Sail.Error.InfiniteNondeterminisim
  |>.insert ``Sail.Error.OutOfMemoryRange |>.insert ``Sail.Error.Assertion |>.insert
      ``Sail.Error.FuelExhausted
  |>.insert ``Sail.Error.RealInexact

/-- Constants whose presence means an early-return block (v1: every raise kind and model errors). -/
meta def meConsts : NameSet := NameSet.empty
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run |>.insert ``ArmFull.SailME.run

meta def memWriteConsts : NameSet := NameSet.empty
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.writeByte |>.insert
      ``Sail.ConcurrencyInterfaceV1.PreSail.writeBytes
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_write
  |>.insert `ArmFull.ConcurrencyInterfaceV1.sail_mem_write |>.insert
      `ArmFull.ConcurrencyInterfaceV1.write_ram
  |>.insert `Sail.ConcurrencyInterfaceV1.PreSail.write_ram

meta def pstateFields : Array Name :=
  #[``PField.D, ``PField.A, ``PField.I, ``PField.F, ``PField.EXLOCK, ``PField.PAN, ``PField.UAO,
      ``PField.DIT,
    ``PField.TCO, ``PField.PM, ``PField.PPEND, ``PField.BTYPE, ``PField.ZA, ``PField.SM,
        ``PField.ALLINT,
    ``PField.SS, ``PField.IL, ``PField.EL, ``PField.nRW, ``PField.SP, ``PField.Q, ``PField.GE,
        ``PField.SSBS,
    ``PField.IT, ``PField.J, ``PField.T, ``PField.E, ``PField.M]

meta def finLit (n i : Nat) : MetaM Expr :=
  mkAppOptM ``OfNat.ofNat #[some (mkApp (Lean.mkConst ``Fin) (mkRawNatLit n)), some (mkRawNatLit i),
      none]

/-- The canonical locations written by a write to register reference `r` (whole-register
  granularity). -/
meta def regLocs (r : Expr) : MetaM (Array Expr) := do
  let r ← whnfR (← instantiateMVars r)
  let some c :=
      r.getAppFn.constName? | throwError "regLocs: register reference is not a constant: {r}"
  let args := r.getAppArgs
  if c == ``ArmFull.Regs.ref_gpr then
    let i := args[0]!
    let some k := (← whnf i).rawNatLit? | throwError "regLocs: non-literal GPR index {i}"
    return #[mkApp (Lean.mkConst ``Loc.gpr) (← mkAppOptM ``Fin.mk #[mkRawNatLit 31, mkRawNatLit k,
        args[1]!])]
  let s := c.getString!
  if c.getPrefix == ``ArmFull.Regs && s.startsWith "ref_" then
    let ty := (s.drop 4).toString
    let locC := Name.str ``Loc ("b" ++ ty)
    unless (← getEnv).contains locC do throwError "regLocs: no location constructor {locC} for {c}"
    return #[mkApp (Lean.mkConst locC) args[0]!]
  if c == ``ArmFull.Register.PSTATE then
    return #[Lean.mkConst ``Loc.nzcv] ++ pstateFields.map fun f =>
        mkApp (Lean.mkConst ``Loc.pstate) (Lean.mkConst f)
  if c == ``ArmFull.Register._Z then
    return ← (List.range 32).toArray.mapM fun i =>
        return mkApp (Lean.mkConst ``Loc.z) (← finLit 32 i)
  if c == ``ArmFull.Register._P then
    return ← (List.range 16).toArray.mapM fun i =>
        return mkApp (Lean.mkConst ``Loc.p) (← finLit 16 i)
  if c.getPrefix == `ArmFull.Register then
    let f := Name.str ``RField s
    if (← getEnv).contains f then return #[mkApp (Lean.mkConst ``Loc.field) (Lean.mkConst f)]
  throwError "regLocs: unknown register reference {c}"

/-- Is `n` a function taking a register reference as an argument (a field setter, inlined at its
  calls)? -/
meta def takesRegRef (n : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? n | return false
  forallTelescope ci.type fun xs _ => do
    for x in xs do
      let t ← whnfR (← inferType x)
      if t.getAppFn.constName? == some ``Sail.ConcurrencyInterfaceV1.RegisterRef then return true
    return false

meta def writeHeads : NameSet := NameSet.empty
  |>.insert ``Sail.ConcurrencyInterfaceV1.PreSail.writeReg |>.insert
      ``Sail.ConcurrencyInterfaceV1.PreSail.writeRegRef
  |>.insert ``ArmFull.writeReg |>.insert ``ArmFull.writeRegRef

/-- Read a generated summary literal `⟨ws, e, rs, cs, m⟩` back into `SumData`. -/
meta def readSig (n : Name) : MetaM SumData := do
  let some (.defnInfo d) := (← getEnv).find? n | throwError "readSig: no definition {n}"
  let v ← whnfR d.value
  let #[ws, e, rs, cs, m] := v.getAppArgs | throwError "readSig: not a Summary literal: {n}"
  let list (l : Expr) : MetaM (Array Expr) := do
    let some xs := l.listLit? | throwError "readSig: not a list literal in {n}"
    return xs.2.toArray
  return { writes := ← list ws, elChange := e.isConstOf ``Bool.true, raises := ← list rs, calls := ←
             list cs,
           mayFail := m.isConstOf ``Bool.true }

meta def sigName (pfx f : Name) : Name := pfx ++ `sig ++ f
meta def okName (pfx f : Name) : Name := pfx ++ `ok ++ f

/-- The summary of an expression `e` (a function body, or an inlined setter instantiated at its
  call). -/
meta partial def summarize (pfx : Name) (self : Name) (e : Expr) (depth : Nat := 0) : MetaM SumData
    := do
  let mut d : SumData := {}
  for c in e.getUsedConstants do
    if failConsts.contains c then d := { d with mayFail := true }
    if meConsts.contains c then d := { d.allRaises with mayFail := true }
    if memWriteConsts.contains c then d := d.addC (Lean.mkConst ``CallKind.write)
    if let some k := raiseKindOf? c then d := d.addR (Lean.mkConst k)
    if c != self && (`ArmFull.Functions).isPrefixOf c && (← getEnv).contains (sigName pfx c) then
      d := d.join (← readSig (sigName pfx c))
  -- register writes, and inlined setters, found by traversing the applications of the body
  let apps ← IO.mkRef (#[] : Array Expr)
  let env ← getEnv
  let arity (h : Name) : Nat := match env.find? h with
    | some ci => ci.type.getForallBinderNames.length
    | none => 0
  e.forEach fun x => if x.isApp then
      match x.getAppFn.constName? with
      | some h =>
        -- full applications only: `forEach` also visits every partial prefix `f a₁ … aₖ`
        if (writeHeads.contains h || (`ArmFull.Functions).isPrefixOf h) && x.getAppNumArgs == arity
            h then
          apps.modify (·.push x)
        else pure ()
      | none => pure ()
    else pure ()
  for x in ← apps.get do
    let h := x.getAppFn.constName!
    if writeHeads.contains h then
      let args := x.getAppArgs
      -- the register reference is the second-to-last argument (`writeReg r v`)
      let r := args[args.size - 2]!
      if r.hasLooseBVars then
        if depth == 0 then throwError "summarize: register write with a bound reference in {self}"
        else continue
      let ls ← regLocs r
      d := d.addW ls
      if ls.contains (mkApp (Lean.mkConst ``Loc.pstate) (Lean.mkConst ``PField.EL)) then
          d := { d with elChange := true }
    else if h != self && (← takesRegRef h) && !(← getEnv).contains (sigName pfx h) &&
           !x.hasLooseBVars then
      let some (.defnInfo hd) := (← getEnv).find? h | continue
      if depth < 4 then
        let body := (hd.value.instantiateLevelParams hd.levelParams x.getAppFn.constLevels!).beta
            x.getAppArgs
        d := d.join (← summarize pfx h body (depth + 1))
  return d

meta def SumData.toExpr (d : SumData) : MetaM Expr := do
  let ws ← mkListLit (Lean.mkConst ``Loc) d.writes.toList
  let rs ← mkListLit (Lean.mkConst ``RaiseKind) d.raises.toList
  let cs ← mkListLit (Lean.mkConst ``CallKind) d.calls.toList
  let b (x : Bool) := if x then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  return mkAppN (Lean.mkConst ``Summary.mk) #[ws, b d.elChange, rs, cs, b d.mayFail]

/-! ## Proof pass (tactics) -/

meta def autoPfx : Name := `IsaWitness.Std.SummaryAuto

/-- The monadic `ArmFull.Functions` constants `n` calls, through its non-monadic `ArmFull.Functions`
helpers
(matchers, structural or well-founded recursion bodies). -/
meta def monadicCallees (n : Name) : CommandElabM (Array Name) := do
  let env ← getEnv
  let some ci := env.find? n | return #[]
  let mut acc : NameSet := {}
  let mut seen : NameSet := {}
  let mut st : Array Name := ci.value!.getUsedConstants
  while h : st.size > 0 do
    let c := st.back
    st := st.pop
    if seen.contains c || c == n then continue
    seen := seen.insert c
    unless (`ArmFull.Functions).isPrefixOf c do continue
    if ← IsaWitness.Std.Kit.Closure.isMonadicFn c then acc := acc.insert c
    else if let some ci' := env.find? c then
      if let some v := ci'.value? then st := st ++ v.getUsedConstants
  return acc.toArray

end IsaWitness.Std.SummaryPhase0.Gen
