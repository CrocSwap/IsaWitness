/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormValid
public meta import Lean

/-!
# `enc_valid`: fast kernel-pure tactic for `encode_mask`, `encode_inj`, `encode_onto` (D909)

Proves `encode_mask`, `encode_inj`, and `encode_onto` for any `FormData` whose `encode` is a
constant `BitVec 32` or a `BitVec.append` (`+++`) chain of constants and `BitVec w` structure
fields, using `append_and`, `append_inj`, `extract_append_extract`, `extract_full`, and
`extract_of_and` (zero `bv_decide`, zero `omega` per bit).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Kit.Encode
open IsaWitness.Std

public structure EncValid {f : Form} (d : FormData f) : Prop where
  encode_mask : ∀ x, d.encode x &&& f.mask = f.value
  encode_inj : Function.Injective d.encode
  encode_onto : ∀ w, w &&& f.mask = f.value → (∀ c ∈ f.reserved, w &&& c.1 ≠ c.2) →
    ∃ x, d.encode x = w

public section

theorem append_and {m n : Nat} (a c : BitVec m) (b d : BitVec n) :
    (a +++ b) &&& (c +++ d) = (a &&& c) +++ (b &&& d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
  split <;> rfl

theorem append_inj {m n : Nat} {a a' : BitVec m} {b b' : BitVec n}
    (h : a +++ b = a' +++ b') : a = a' ∧ b = b' := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · have h1 := congrArg (·.getLsbD (n + i)) h
    simp only [BitVec.getLsbD_append, show ¬(n + i < n) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left] at h1
    exact h1
  · have h1 := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_append, hi, ↓reduceIte] at h1
    exact h1

theorem extract_append_extract {N lo m n : Nat} (w : BitVec N) :
    w.extractLsb' (lo + n) m +++ w.extractLsb' lo n = w.extractLsb' lo (m + n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h : i < n
  · simp only [BitVec.getLsbD_append, h, ↓reduceIte, BitVec.getLsbD_extractLsb',
      decide_true, decide_eq_true hi, Bool.true_and]
  · simp only [BitVec.getLsbD_append, h, ↓reduceIte, BitVec.getLsbD_extractLsb',
      decide_eq_true (show i - n < m by omega), decide_eq_true hi, Bool.true_and,
      show lo + n + (i - n) = lo + i by omega]

theorem extract_full (w : BitVec 32) : w.extractLsb' 0 32 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, Nat.zero_add]

theorem extract_of_and {n lo len : Nat} {w mask val : BitVec n}
    (hw : w &&& mask = val) (hm : mask.extractLsb' lo len = BitVec.allOnes len) :
    w.extractLsb' lo len = val.extractLsb' lo len := by
  have h1 := congrArg (·.extractLsb' lo len) hw
  have h2 : (w &&& mask).extractLsb' lo len =
      w.extractLsb' lo len &&& mask.extractLsb' lo len := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, decide_eq_true hi, Bool.true_and]
  rw [h2, hm, BitVec.and_allOnes] at h1
  exact h1

theorem append_congr {m n : Nat} {a a' : BitVec m} {b b' : BitVec n}
    (ha : a = a') (hb : b = b') : a +++ b = a' +++ b' :=
  ha ▸ hb ▸ rfl

theorem bitvec_and_zero {n : Nat} (a : BitVec n) : a &&& 0#n = 0#n :=
  BitVec.and_zero

theorem ne_of_eq_of_ne {α : Type} {a b c : α} (h1 : a = b) (h2 : b ≠ c) : a ≠ c :=
  h1 ▸ h2

end

/-! ## Metaprogramming engine for `BitVec.append` (`+++`) chains -/

open Lean Meta Elab Tactic

meta partial def unfoldToAppend (e : Expr) : MetaM Expr := do
  let e ← whnfCore e
  if e.isAppOfArity ``HAppend.hAppend 6 || e.isAppOfArity ``BitVec.append 4 then
    return e
  if e.isAppOf ``OfNat.ofNat || e.isAppOf ``BitVec.ofNat ||
      e.isAppOf ``BitVec.extractLsb' || e.isFVar then
    return e
  if let .proj nm idx obj := e then
    let s' ← unfoldToAppend obj
    let e1 := Expr.proj nm idx s'
    if let some e' ← reduceProj? e1 then
      return ← unfoldToAppend e'
    return e1
  if e.isApp && e.getAppFn.isProj then
    if let some fn' ← reduceProj? e.getAppFn then
      return ← unfoldToAppend (fn'.beta e.getAppArgs)
  if let some e' ← unfoldDefinition? e then
    unfoldToAppend e'
  else
    return e

meta def bitVecWidth (ty : Expr) : MetaM Nat := do
  let ty ← whnf ty
  if ty.isAppOfArity ``BitVec 1 then
    let some n ← getNatValue? (← whnf ty.appArg!) | throwError "non-literal BitVec width: {ty}"
    return n
  throwError "expected BitVec n, got {ty}"

meta def matchAppend? (e : Expr) : MetaM (Option (Nat × Nat × Expr × Expr)) := do
  let e ← unfoldToAppend e
  if e.isAppOfArity ``HAppend.hAppend 6 then
    let a := e.getArg! 4
    let b := e.getArg! 5
    let m ← bitVecWidth (← inferType a)
    let n ← bitVecWidth (← inferType b)
    return some (m, n, a, b)
  if e.isAppOfArity ``BitVec.append 4 then
    let a := e.getArg! 2
    let b := e.getArg! 3
    let m ← bitVecWidth (← inferType a)
    let n ← bitVecWidth (← inferType b)
    return some (m, n, a, b)
  return none

meta def evalBitVecNat (e : Expr) : MetaM (Nat × Nat) := do
  let w ← bitVecWidth (← inferType e)
  let e' ← whnf e
  let toNatExpr := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) e'
  let some v ← getNatValue? (← reduce toNatExpr)
    | throwError "could not reduce BitVec to Nat: {e}"
  return (w, v)

meta def mkBitVecLit (w v : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit v)

meta def mkBitVecAnd (w : Nat) (a b : Expr) : MetaM Expr := do
  let bv := mkApp (mkConst ``BitVec) (mkNatLit w)
  let inst ← synthInstance (mkApp3 (mkConst ``HAnd [0, 0, 0]) bv bv bv)
  return mkApp6 (mkConst ``HAnd.hAnd [0, 0, 0]) bv bv bv inst a b

/-- Build a proof of `e &&& maskLit = valLit` recursively over an append tree `e`. -/
meta partial def proveAndEq (e : Expr) (w mask val : Nat) : MetaM Expr := do
  if let some (m, n, a, b) ← matchAppend? e then
    let maskLo := mask % (1 <<< n)
    let maskHi := mask >>> n
    let valLo := val % (1 <<< n)
    let valHi := val >>> n
    let pa ← proveAndEq a m maskHi valHi
    let pb ← proveAndEq b n maskLo valLo
    let cHi := mkBitVecLit m maskHi
    let cLo := mkBitVecLit n maskLo
    let step1 := mkApp6 (mkConst ``append_and) (mkNatLit m) (mkNatLit n) a cHi b cLo
    let andA ← mkBitVecAnd m a cHi
    let andB ← mkBitVecAnd n b cLo
    let step2 := mkApp8 (mkConst ``append_congr) (mkNatLit m) (mkNatLit n)
      andA (mkBitVecLit m valHi) andB (mkBitVecLit n valLo) pa pb
    mkEqTrans step1 step2
  else if mask == 0 && val == 0 then
    return mkApp2 (mkConst ``bitvec_and_zero) (mkNatLit w) e
  else
    let lhs ← mkBitVecAnd w e (mkBitVecLit w mask)
    let rhs := mkBitVecLit w val
    let eqTy ← mkEq lhs rhs
    let decInst ← synthInstance (mkApp (mkConst ``Decidable) eqTy)
    return mkApp3 (mkConst ``of_decide_eq_true) eqTy decInst (← mkEqRefl (mkConst ``Bool.true))

/-- Collect `(fvarId, lo, width)` for all free variables in an append tree `e` at offset `lo`. -/
meta partial def collectVars (e : Expr) (lo : Nat) :
    MetaM (Array (FVarId × Nat × Nat)) := do
  let e ← unfoldToAppend e
  if let some (_m, n, a, b) ← matchAppend? e then
    let rb ← collectVars b lo
    let ra ← collectVars a (lo + n)
    return rb ++ ra
  else match e with
  | .fvar fid =>
    let w ← bitVecWidth (← inferType e)
    return #[(fid, lo, w)]
  | _ => return #[]

/-- Peel `h : e1 = e2` over matching append trees, recording `fvar1 = fvar2` proofs. -/
meta partial def peelAppendEq (e1 e2 h : Expr) :
    MetaM (Array (FVarId × FVarId × Expr)) := do
  let e1 ← unfoldToAppend e1
  let e2 ← unfoldToAppend e2
  match (← matchAppend? e1), (← matchAppend? e2) with
  | some (m, n, a1, b1), some (_, _, a2, b2) =>
    let pair := mkApp7 (mkConst ``append_inj) (mkNatLit m) (mkNatLit n) a1 a2 b1 b2 h
    let ha := mkApp3 (mkConst ``And.left) (← mkEq a1 a2) (← mkEq b1 b2) pair
    let hb := mkApp3 (mkConst ``And.right) (← mkEq a1 a2) (← mkEq b1 b2) pair
    return (← peelAppendEq a1 a2 ha) ++ (← peelAppendEq b1 b2 hb)
  | _, _ =>
    match e1, e2 with
    | .fvar f1, .fvar f2 => return #[(f1, f2, h)]
    | _, _ => return #[]

/-- Build a proof of `e = wExpr.extractLsb' lo w` using `extract_append_extract`. -/
meta partial def proveOntoSlice (e wExpr hw maskExpr valExpr : Expr)
    (lo w : Nat) : MetaM Expr := do
  let e ← unfoldToAppend e
  if let some (m, n, a, b) ← matchAppend? e then
    let pa ← proveOntoSlice a wExpr hw maskExpr valExpr (lo + n) m
    let pb ← proveOntoSlice b wExpr hw maskExpr valExpr lo n
    let wHi := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit 32)
      (mkNatLit (lo + n)) (mkNatLit m) wExpr
    let wLo := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit 32) (mkNatLit lo) (mkNatLit n) wExpr
    let cong := mkApp8 (mkConst ``append_congr) (mkNatLit m) (mkNatLit n) a wHi b wLo pa pb
    let join := mkApp5 (mkConst ``extract_append_extract) (mkNatLit 32) (mkNatLit lo)
      (mkNatLit m) (mkNatLit n) wExpr
    mkEqTrans cong join
  else if e.isAppOf ``BitVec.extractLsb' then
    mkEqRefl e
  else
    let h := mkApp7 (mkConst ``extract_of_and) (mkNatLit 32) (mkNatLit lo) (mkNatLit w)
      wExpr maskExpr valExpr hw
    let h := mkApp h (← mkEqRefl (mkApp (mkConst ``BitVec.allOnes) (mkNatLit w)))
    mkEqSymm h

/-- `enc_mask`: proves `∀ x, d.encode x &&& f.mask = f.value`. -/
elab "enc_mask" : tactic => do
  let g ← getMainGoal
  let (_xFVar, g) ← g.intro1
  g.withContext do
    let tgt ← g.getType
    let some (_, lhs, rhs) := tgt.eq? | throwError "enc_mask: expected equality, got {tgt}"
    let lhs ← whnfCore lhs
    let some (andL, maskExpr) :=
      if lhs.isAppOfArity ``HAnd.hAnd 6 then some (lhs.getArg! 4, lhs.getArg! 5) else none
      | throwError "enc_mask: expected `&&&` on LHS, got {lhs}"
    let (_, maskVal) ← evalBitVecNat maskExpr
    let (_, valVal) ← evalBitVecNat rhs
    let enc ← unfoldToAppend andL
    let pf ← proveAndEq enc 32 maskVal valVal
    g.assign pf

/-- `enc_inj`: proves `Function.Injective d.encode` for a structure (or Subtype) of BitVecs. -/
elab "enc_inj" : tactic => do
  let g ← getMainGoal
  let (xs, g) ← g.introN 3
  let xId := xs[0]!
  let yId := xs[1]!
  let hId := xs[2]!
  let hExpr := mkFVar hId
  -- Unwrap Subtype if needed
  let (xId, yId, g, hExpr) ← do
    let isSub ← g.withContext do
      let ty ← whnf (← inferType (mkFVar xId))
      return ty.isAppOf ``Subtype
    if isSub then
      let #[sg1] ← g.cases xId | throwError "enc_inj: cases x"
      let g := sg1.mvarId
      let x' := sg1.fields[0]!.fvarId!
      let hExpr := sg1.subst.apply hExpr
      let yId := (sg1.subst.apply (mkFVar yId)).fvarId!
      let #[sg2] ← g.cases yId | throwError "enc_inj: cases y"
      let g := sg2.mvarId
      let y' := sg2.fields[0]!.fvarId!
      let x' := (sg2.subst.apply (mkFVar x')).fvarId!
      let hExpr := sg2.subst.apply hExpr
      let [g] ← g.apply (mkConst ``Subtype.ext [1]) | throwError "enc_inj: Subtype.ext failed"
      pure (x', y', g, hExpr)
    else
      pure (xId, yId, g, hExpr)
  -- Destructure both structures (unless bare BitVec n)
  let isBV ← g.withContext do
    let ty ← whnf (← inferType (mkFVar xId))
    return ty.isAppOf ``BitVec
  let (g, fields1, hExpr) ← if isBV then
    pure (g, #[xId], hExpr)
  else do
    let #[sg1] ← g.cases xId | throwError "enc_inj: cases x"
    let g := sg1.mvarId
    let fields1 := sg1.fields.map (·.fvarId!)
    let yId := (sg1.subst.apply (mkFVar yId)).fvarId!
    let hExpr := sg1.subst.apply hExpr
    let #[sg2] ← g.cases yId | throwError "enc_inj: cases y"
    let g := sg2.mvarId
    let hExpr := sg2.subst.apply hExpr
    pure (g, fields1, hExpr)
  g.withContext do
    if fields1.isEmpty then
      g.assign (← mkEqRefl (← g.getType).eq?.get!.2.1)
      return
    let hTy ← inferType hExpr
    let some (_, lhs, rhs) := hTy.eq? | throwError "enc_inj: expected eq hyp"
    let eqs ← peelAppendEq lhs rhs hExpr
    let mut g := g
    for (_, _, peq) in eqs do
      let g' ← g.assert `heq (← g.withContext (inferType peq)) peq
      let (_, g') ← g'.intro1
      g := g'
    -- Now `subst` all field equalities and close by `rfl`
    setGoals [g]
    evalTactic (← `(tactic| subst_vars; rfl))

/-- `enc_onto`: proves `∀ w, w &&& f.mask = f.value → ... → ∃ x, d.encode x = w` for non-Subtype
structures of BitVec fields (or 0-field structures). -/
meta def mkRawWitness (rawTy : Expr) (encOfRaw : Expr → MetaM Expr)
    (wId hwId : FVarId) (maskExpr valExpr : Expr) :
    MetaM (Expr × Expr × Array MVarId) := do
  let rawTy ← whnf rawTy
  if rawTy.isAppOfArity ``BitVec 1 then
    return ← withLocalDeclD `v rawTy fun v => do
      let encExpr ← encOfRaw v
      let vars ← collectVars encExpr 0
      let some (_, lo, width) := vars.find? (fun (id, _, _) => id == v.fvarId!)
        | throwError "enc_onto: BitVec var not found in {encExpr}"
      let witness := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit 32)
        (mkNatLit lo) (mkNatLit width) (mkFVar wId)
      let encExpr' ← encOfRaw witness
      let pfSlice ← proveOntoSlice encExpr' (mkFVar wId) (mkFVar hwId) maskExpr valExpr 0 32
      let pfEq ← mkEqTrans pfSlice (mkApp (mkConst ``extract_full) (mkFVar wId))
      return (witness, pfEq, #[])
  let some structName := rawTy.getAppFn.constName?
    | throwError "enc_onto: expected structure Fields, got {rawTy}"
  let env ← getEnv
  let some (.inductInfo ind) := env.find? structName
    | throwError "enc_onto: not an inductive: {structName}"
  let ctorName := ind.ctors[0]!
  let ctorInfo ← getConstInfoCtor ctorName
  forallTelescopeReducing ctorInfo.type fun params _ => do
    let fieldParams := params.extract ctorInfo.numParams params.size
    let lvls := rawTy.getAppFn.constLevels!
    let structVal := mkAppN (mkConst ctorName lvls) fieldParams
    let encExpr ← encOfRaw structVal
    let vars ← collectVars encExpr 0
    let mut argExprs : Array Expr := #[]
    let mut propMVars : Array MVarId := #[]
    let mut substMap : Array (Expr × Expr) := #[]
    for fp in fieldParams do
      let fid := fp.fvarId!
      let fpTy ← inferType fp
      if ← isProp fpTy then
        let mut pTy := fpTy
        for (oldE, newE) in substMap do
          pTy := pTy.replaceFVar oldE newE
        let mv ← mkFreshExprMVar pTy
        argExprs := argExprs.push mv
        propMVars := propMVars.push mv.mvarId!
      else
        let some (_, lo, width) := vars.find? (fun (id, _, _) => id == fid)
          | throwError "enc_onto: field {fp} not found in encode {encExpr}"
        let ext := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit 32)
          (mkNatLit lo) (mkNatLit width) (mkFVar wId)
        argExprs := argExprs.push ext
        substMap := substMap.push (fp, ext)
    let witness := mkAppN (mkConst ctorName lvls) argExprs
    let encExpr' ← encOfRaw witness
    let pfSlice ← proveOntoSlice encExpr' (mkFVar wId) (mkFVar hwId) maskExpr valExpr 0 32
    let pfEq ← mkEqTrans pfSlice (mkApp (mkConst ``extract_full) (mkFVar wId))
    return (witness, pfEq, propMVars)

meta def proveReservedNotEq (propTy pfEq : Expr) (hresId : FVarId) : MetaM (Option Expr) := do
  let pTy ← whnf propTy
  let .forallE _ inner _ _ := pTy | return none
  let some (_, eqLhs, eqRhs) := inner.eq? | return none
  unless eqLhs.isAppOfArity ``HAnd.hAnd 6 do return none
  let mExpr := eqLhs.getArg! 5
  let hresTy ← inferType (mkFVar hresId)
  let .forallE _ _ (.forallE _ memTy _ _) _ := hresTy | return none
  let pair ← mkAppM ``Prod.mk #[mExpr, eqRhs]
  let memProp := memTy.instantiate1 pair
  let decInst ← synthInstance (mkApp (mkConst ``Decidable) memProp)
  let decEq := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
    (mkApp2 (mkConst ``decide) memProp decInst) (mkConst ``Bool.true)
  let hmem := mkApp3 (mkConst ``of_decide_eq_true) memProp decInst
    (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) decEq)
  let hneW := mkApp2 (mkFVar hresId) pair hmem
  let bv32 := mkApp (mkConst ``BitVec) (mkNatLit 32)
  let hEqAnd ← mkAppM ``congrArg #[
    Expr.lam `x bv32 (mkApp6 (mkConst ``HAnd.hAnd [0, 0, 0]) bv32 bv32 bv32
      (eqLhs.getArg! 3) (mkBVar 0) mExpr) .default,
    pfEq]
  let pf ← mkAppM ``ne_of_eq_of_ne #[hEqAnd, hneW]
  return some pf

meta partial def stripProj (e : Expr) : MetaM Expr := do
  let e ← unfoldToAppend e
  if e.isAppOfArity ``HAppend.hAppend 6 then
    let a ← stripProj (e.getArg! 4)
    let b ← stripProj (e.getArg! 5)
    return mkApp6 e.getAppFn (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) (e.getArg! 3) a b
  else if e.isAppOfArity ``BitVec.append 4 then
    let a ← stripProj (e.getArg! 2)
    let b ← stripProj (e.getArg! 3)
    return mkApp4 e.getAppFn (e.getArg! 0) (e.getArg! 1) a b
  else
    return e

elab "enc_onto" : tactic => do
  let g ← getMainGoal
  let (ws, g) ← g.introN 3
  let wId := ws[0]!
  let hwId := ws[1]!
  let hresId := ws[2]!
  g.withContext do
    let tgt ← g.getType
    let some (fieldsTy, bodyLam) :=
      if tgt.isAppOfArity ``Exists 2 then some (tgt.getArg! 0, tgt.getArg! 1) else none
      | throwError "enc_onto: expected Exists, got {tgt}"
    let fieldsTy ← whnf fieldsTy
    let hwTy ← inferType (mkFVar hwId)
    let some (_, hwLhs, valExpr) := hwTy.eq? | throwError "enc_onto: bad hw"
    let hwLhs ← whnfCore hwLhs
    let maskExpr := hwLhs.getArg! 5
    if fieldsTy.isAppOfArity ``Subtype 2 then
      let rawTy := fieldsTy.getArg! 0
      let pred := fieldsTy.getArg! 1
      let encOfRaw : Expr → MetaM Expr := fun rv => do
        withLocalDeclD `hp (pred.beta #[rv]) fun hp => do
          let sv := mkApp4 (mkConst ``Subtype.mk [1]) rawTy pred rv hp
          let eqProp := bodyLam.beta #[sv]
          let some (_, encE, _) := eqProp.eq? | throwError "enc_onto: expected eq in Exists"
          stripProj encE
      let (rawWit, pfEq, _) ← mkRawWitness rawTy encOfRaw wId hwId maskExpr valExpr
      let propTy := pred.beta #[rawWit]
      if let some propPf ← proveReservedNotEq propTy pfEq hresId then
        let witness := mkApp4 (mkConst ``Subtype.mk [1]) rawTy pred rawWit propPf
        let exPf := mkApp4 (mkConst ``Exists.intro [1]) fieldsTy bodyLam witness pfEq
        g.assign exPf
      else
        let propMVar ← mkFreshExprMVar propTy
        let witness := mkApp4 (mkConst ``Subtype.mk [1]) rawTy pred rawWit propMVar
        let exPf := mkApp4 (mkConst ``Exists.intro [1]) fieldsTy bodyLam witness pfEq
        g.assign exPf
        setGoals [propMVar.mvarId!]
    else
      let encOfRaw : Expr → MetaM Expr := fun rv => do
        let eqProp := bodyLam.beta #[rv]
        let some (_, encE, _) := eqProp.eq? | throwError "enc_onto: expected eq in Exists"
        unfoldToAppend encE
      let (witness, pfEq, propMVars) ← mkRawWitness fieldsTy encOfRaw wId hwId maskExpr valExpr
      let exPf := mkApp4 (mkConst ``Exists.intro [1]) fieldsTy bodyLam witness pfEq
      g.assign exPf
      if !propMVars.isEmpty then
        let mut outGoals : List MVarId := []
        for mv in propMVars do
          let mv ← mv.rename wId `w
          let mv ← mv.rename hwId `hw
          let mv ← mv.rename hresId `hres
          outGoals := outGoals ++ [mv]
        setGoals outGoals

/-- `enc_valid`: proves `EncValid d` (all 3 encoding fields at once). -/
macro "enc_valid" : tactic =>
  `(tactic| exact ⟨by enc_mask, by enc_inj, by enc_onto⟩)

end IsaWitness.Forms.Kit.Encode
