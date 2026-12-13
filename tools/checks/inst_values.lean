/-
tools/checks/inst_values.lean: the Lean half of C12-instance (D602/D604), run by `rwcheck land` after the build:
  lake env lean --run tools/checks/inst_values.lean <instance module>...
For every definition (not theorem) declared in those modules, its value must be literal data: literals,
constructor applications, numeral/bitvector/char/array literal encodings, and names of constants used without
value arguments (only type, instance or proof arguments). A constant applied to a value argument (`f 3`), a lambda,
a let, a projection or a local is rejected. Prints one tab-separated line per violation: module, constant, reason;
then `ok <n>` with the number of definitions checked.
-/
import Lean
open Lean Meta

/-- Functions that only encode literals. -/
def literalHeads : List Name :=
  [``OfNat.ofNat, ``instOfNatNat, ``instOfNat, ``BitVec.ofNat, ``Char.ofNat, ``List.toArray, ``Neg.neg,
   ``Int.instNegInt, ``String.mk, ``Array.mk]

/-- An argument that carries no data: a type, a proof, or an instance. -/
def nonValue (a : Expr) : MetaM Bool := do
  if (← isType a) || (← isProof a) then return true
  return (← isClass? (← inferType a)).isSome

partial def why (e : Expr) : MetaM (Option String) := do
  let e := e.consumeMData
  if (← isType e) || (← isProof e) then return none
  match e with
  | .lit _ => return none
  | .lam .. => return some "a function (fun), not data"
  | .letE .. => return some "a let, not data"
  | .proj .. => return some "a projection, not data"
  | .app .. | .const .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let .const c _ := f | return some "an application whose head is not a constant"
    let env ← getEnv
    let ctor := match env.find? c with | some (.ctorInfo _) => true | _ => false
    let encoding := literalHeads.contains c || (← isInstance c)
    if !(ctor || encoding) then
      for a in args do
        unless (← nonValue a) do
          return some s!"{c} applied to a value argument: only constructors and literals are data"
      return none
    for a in args do
      if let some r ← why a then return some r
    return none
  | _ => return some s!"not data ({e.ctorName})"

unsafe def main (mods : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let names := mods.map String.toName
  let env ← importModules (names.map ({ module := · })).toArray {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<inst_values>", fileMap := default, maxHeartbeats := 0 }
  let act : MetaM (Nat × Array String) := do
    let mut bad := #[]
    let mut n := 0
    for (c, ci) in (← getEnv).constants.toList do
      let some idx := (← getEnv).getModuleIdxFor? c | continue
      let m := (← getEnv).header.moduleNames[idx.toNat]!
      unless names.contains m do continue
      let .defnInfo d := ci | continue
      if (← isProp d.type) then continue
      n := n + 1
      if let some r ← why d.value then
        bad := bad.push s!"{m}\t{c}\t{r}"
    return (n, bad)
  let ((n, bad), _) ← (act.run' {} {}).toIO ctx { env }
  for b in bad do IO.println b
  IO.println s!"ok {n}"
  return if bad.isEmpty then 0 else 1
