/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.ErrElBase
public meta import Lean

/-!
# `MemReadOk.ErrElTactic`: lightweight tactic for `ExcNonEl0` and `ExcNonEl0E`

Recursively discharges `ExcNonEl0 P m` and `ExcNonEl0E P m` over Sail monadic terms (`bind`,
`pure`, `map`, `ite`, `dite`, `match`, `SailME.run`, `IntRange.forIn'`, `readReg`, `occLabel`,
`assert`, `undefined_*`) using user-supplied `ExcNonEl0` facts and join-point sharing.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.Mem.MemReadOk
set_option autoImplicit false

namespace ExcNonEl0

theorem get_exc (P : State → Prop) : ExcNonEl0 P (EStateM.get : SailM State) :=
  fun _ hs => hs

theorem sailME_throw_excE {ρ α : Type} (P : State → Prop) (e : ρ) :
    ExcNonEl0E P (SailME.throw e : SailME ρ α) :=
  throw_ret_excE P e

theorem ite_excE {ρ α : Type} {P : State → Prop} (c : Prop) [Decidable c]
    {a b : SailME ρ α} (ha : ExcNonEl0E P a) (hb : ExcNonEl0E P b) :
    ExcNonEl0E P (if c then a else b) := by
  split <;> assumption

theorem dite_excE {ρ α : Type} {P : State → Prop} (c : Prop) [Decidable c]
    {a : c → SailME ρ α} {b : ¬c → SailME ρ α}
    (ha : ∀ h, ExcNonEl0E P (a h)) (hb : ∀ h, ExcNonEl0E P (b h)) :
    ExcNonEl0E P (if h : c then a h else b h) := by
  split
  · exact ha _
  · exact hb _

theorem undef_bv_exc {P : State → Prop} (l : ChoiceLabel) (n : Nat) :
    ExcNonEl0 P (undefined_bitvector_at l n : SailM (BitVec n)) := by
  intro s hs
  unfold undefined_bitvector_at PreSail.undefined_bitvector_at PreSail.chooseAt
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  exact hs

theorem unknown_bits_postEl (n : Nat) :
    ExcNonEl0 PostEl (__UNKNOWN_bits n : SailM (BitVec n)) := by
  intro s hs
  unfold __UNKNOWN_bits undefined_bitvector_at PreSail.undefined_bitvector_at PreSail.chooseAt
  simp only [bind, EStateM.bind, occLabel, PreSail.occLabel, Functor.map, EStateM.map, get, getThe,
    MonadStateOf.get, EStateM.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure,
    EStateM.pure]
  exact hs

theorem unknown_bits_tme (n : Nat) :
    ExcNonEl0 TmeOk (__UNKNOWN_bits n : SailM (BitVec n)) := by
  intro s hs
  unfold __UNKNOWN_bits undefined_bitvector_at PreSail.undefined_bitvector_at PreSail.chooseAt
  simp only [bind, EStateM.bind, occLabel, PreSail.occLabel, Functor.map, EStateM.map, get, getThe,
    MonadStateOf.get, EStateM.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure,
    EStateM.pure]
  exact hs

theorem unknown_bits_errCtx (n : Nat) :
    ExcNonEl0 ErrCtx (__UNKNOWN_bits n : SailM (BitVec n)) := by
  intro s hs
  unfold __UNKNOWN_bits undefined_bitvector_at PreSail.undefined_bitvector_at PreSail.chooseAt
  simp only [bind, EStateM.bind, occLabel, PreSail.occLabel, Functor.map, EStateM.map, get, getThe,
    MonadStateOf.get, EStateM.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure,
    EStateM.pure]
  exact hs

theorem undef_bool_exc {P : State → Prop} (l : ChoiceLabel) :
    ExcNonEl0 P (undefined_bool_at l () : SailM Bool) := by
  intro s hs
  unfold undefined_bool_at PreSail.undefined_bool_at PreSail.chooseAt
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  exact hs

theorem undef_int_exc {P : State → Prop} (l : ChoiceLabel) :
    ExcNonEl0 P (undefined_int_at l () : SailM Int) := by
  intro s hs
  unfold undefined_int_at PreSail.undefined_int_at PreSail.chooseAt
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  exact hs

theorem undef_pmrs_exc {P : State → Prop} (l : ChoiceLabel) :
    ExcNonEl0 P (undefined_PhysMemRetStatus l () : SailM PhysMemRetStatus) := by
  intro s hs
  unfold undefined_PhysMemRetStatus undefined_Fault undefined_bitvector_at
    PreSail.undefined_bitvector_at PreSail.chooseAt
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  exact hs

theorem occLabel_tme_exc (k : Nat) : ExcNonEl0 TmeOk (occLabel k : SailM ChoiceLabel) := by
  intro s hs; exact hs

theorem occLabel_postEl_exc (k : Nat) : ExcNonEl0 PostEl (occLabel k : SailM ChoiceLabel) := by
  intro s hs; exact hs

theorem occLabel_errCtx_exc (k : Nat) : ExcNonEl0 ErrCtx (occLabel k : SailM ChoiceLabel) := by
  intro s hs; exact hs

theorem int_range_forIn'_exc {β : Type} {P : State → Prop} (range : IntRange) (init : β)
    (body : (index : Int) → index ∈ range → β → SailM (ForInStep β))
    (hbody : ∀ index member value, ExcNonEl0 P (body index member value)) :
    ExcNonEl0 P (IntRange.forIn' (m := SailM) range init body) :=
  int_range_loop_exc range body hbody init range.start (by simp)

theorem int_range_forIn'_excE {ρ β : Type} {P : State → Prop} (range : IntRange) (init : β)
    (body : (index : Int) → index ∈ range → β → SailME ρ (ForInStep β))
    (hbody : ∀ index member value, ExcNonEl0E P (body index member value)) :
    ExcNonEl0E P (IntRange.forIn' (m := SailME ρ) range init body) :=
  int_range_loop_excE range body hbody init range.start (by simp)

theorem bind_pstate_upd_postEl {β : Type} (upd : ProcState → ProcState)
    (hEL : ∀ p, (upd p).EL = p.EL) (f : PUnit → SailM β) (hf : ExcNonEl0 PostEl (f ())) :
    ExcNonEl0 PostEl (EStateM.bind (readReg Register.PSTATE) fun w =>
      EStateM.bind (writeReg Register.PSTATE (upd w)) f) := by
  intro s ⟨hel, htme⟩
  simp only [bind, EStateM.bind, readReg, PreSail.readReg, writeReg, PreSail.writeReg, get, getThe,
    MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    pure, EStateM.pure, Register.PSTATE]
  exact hf _ ⟨by rw [hEL]; exact hel, htme⟩

theorem throw_exit_exc (P : State → Prop) {α : Type} :
    ExcNonEl0 P (fun s => (EStateM.Result.error Sail.Error.Exit s
      : EStateM.Result (Sail.Error ArmFull.exception) State α)) := by
  intro s _ h; cases h

theorem throw_assert_exc (P : State → Prop) {α : Type} (msg : String) :
    ExcNonEl0 P (fun s => (EStateM.Result.error (Sail.Error.Assertion msg) s
      : EStateM.Result (Sail.Error ArmFull.exception) State α)) := by
  intro s _ h; cases h


theorem pstate_upd_postEl (upd : ProcState → ProcState) (hEL : ∀ p, (upd p).EL = p.EL) :
    ExcNonEl0 PostEl (EStateM.bind (readReg Register.PSTATE) fun w =>
      writeReg Register.PSTATE (upd w)) := by
  intro s ⟨hel, htme⟩
  simp only [bind, EStateM.bind, readReg, PreSail.readReg, writeReg, PreSail.writeReg, get, getThe,
    MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    pure, EStateM.pure, Register.PSTATE]
  exact ⟨by rw [hEL]; exact hel, htme⟩

theorem ite_false_exc {P : State → Prop} {α : Type} {a b : SailM α} (hb : ExcNonEl0 P b) :
    ExcNonEl0 P (if (false = true) then a else b) := by
  simpa using hb

theorem ite_false_excE {ρ α : Type} {P : State → Prop} {a b : SailME ρ α} (hb : ExcNonEl0E P b) :
    ExcNonEl0E P (if (false = true) then a else b) := by
  simpa using hb

theorem haveTme_depth_false' {s : State} (htme : TmeOk s) :
    (EStateM.bind (HaveTME ()) fun b =>
      if b = true then EStateM.bind (readReg Register.TSTATE) fun w => pure (w.depth >b 0)
      else pure false) s = .ok false s := by
  unfold HaveTME IsFeatureImplemented
  simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    EStateM.get, pure, EStateM.pure]
  rcases htme with hno | hz
  · have hf : (s.regs.FeatureImpl)[Int.toNatChecked (num_of_Feature Feature.FEAT_TME)]! = false :=
      hno
    simp [Register.FeatureImpl, hf, EStateM.pure]
  · cases hb : (s.regs.FeatureImpl)[Int.toNatChecked (num_of_Feature Feature.FEAT_TME)]!
    · simp [Register.FeatureImpl, hb, EStateM.pure]
    · simp [Register.FeatureImpl, Register.TSTATE, hb, hz, EStateM.bind, EStateM.get, EStateM.pure]

theorem skip_tme_bind_tme {α : Type} (f : Bool → SailM α) (hf : ExcNonEl0 TmeOk (f false)) :
    ExcNonEl0 TmeOk (EStateM.bind
      (EStateM.bind (HaveTME ()) fun b =>
        if b = true then EStateM.bind (readReg Register.TSTATE) fun w => pure (w.depth >b 0)
        else pure false) f) := by
  intro s hs
  have h := haveTme_depth_false' hs
  rw [EStateM.bind, h]
  exact hf s hs

theorem skip_tme_bind_errCtx {α : Type} (f : Bool → SailM α) (hf : ExcNonEl0 ErrCtx (f false)) :
    ExcNonEl0 ErrCtx (EStateM.bind
      (EStateM.bind (HaveTME ()) fun b =>
        if b = true then EStateM.bind (readReg Register.TSTATE) fun w => pure (w.depth >b 0)
        else pure false) f) := by
  intro s hs
  have h := haveTme_depth_false' hs.1
  rw [EStateM.bind, h]
  exact hf s hs

theorem vbar0_bind_exc {P : State → Prop} {β : Type} (f : BitVec 64 → SailM β) :
    ExcNonEl0 P (EStateM.bind (VBAR_read 0#2) f) := by
  intro s _
  unfold VBAR_read EL1 EL2 EL3 Unreachable undefined_bitvector_at PreSail.undefined_bitvector_at
    PreSail.chooseAt ArmFull.assert PreSail.assert
  simp only [bind, EStateM.bind, occLabel, PreSail.occLabel, get, getThe, MonadStateOf.get,
    EStateM.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure,
    beq_iff_eq, BitVec.reduceEq, ↓reduceIte, Bool.false_eq_true, throw]
  intro h; cases h

theorem bind_elrSet1_tme_of {β : Type} (v : BitVec 64)
    (hnu : IsaWitness.Std.Kit.Tools.NoUser.NoUser (ELR_set__1 v))
    (hpr : IsaWitness.Std.Kit.Core.SuccessFrame.Preserves elTmeProj (ELR_set__1 v))
    (f : PUnit → SailM β) (hf : ExcNonEl0 PostEl (f ())) :
    ExcNonEl0 TmeOk (Bind.bind (m := SailM) (ELR_set__1 v) f) := by
  intro s htme
  change (match EStateM.bind (ELR_set__1 v) f s with
    | .ok _ t => TmeOk t
    | .error e t => e = .User (.Error_ExceptionTaken ()) → t.regs.PSTATE.EL ≠ 0#2)
  rw [EStateM.bind]
  by_cases h0 : s.regs.PSTATE.EL = 0#2
  · have ha :
        ELR_set__1 v s = .error (.Assertion "sail-inputs/03-v8_base.sail:9425.27-9425.28") s := by
      unfold ELR_set__1 EL0 ArmFull.assert PreSail.assert
      simp only [bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
        EStateM.get, pure, EStateM.pure, Register.PSTATE, h0, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, throw, throwThe, MonadExceptOf.throw, EStateM.throw]
    rw [ha]; intro h; cases h
  · cases hm : ELR_set__1 v s with
    | error e t =>
      intro he; subst he; exact (hnu s (.Error_ExceptionTaken ()) t hm).elim
    | ok a t =>
      have heq := hpr s a t hm
      have h0' : t.regs.PSTATE.EL = s.regs.PSTATE.EL := congrArg (fun p => p.1) heq
      have h1 : t.regs.FeatureImpl = s.regs.FeatureImpl := congrArg (fun p => p.2.1) heq
      have h2 : t.regs.TSTATE = s.regs.TSTATE := congrArg (fun p => p.2.2) heq
      have hpost : PostEl t := ⟨by rw [h0']; exact h0, by
        rcases htme with hno | hz
        · exact .inl (by unfold featureAt at hno ⊢; rw [h1]; exact hno)
        · exact .inr (by rw [h2]; exact hz)⟩
      cases a
      have h1' := hf t hpost
      cases hf' : f () t with
      | ok b u => rw [hf'] at h1'; simp only [hf']; exact h1'.2
      | error e u => rw [hf'] at h1'; simp only [hf']; exact h1'

theorem bind_setEL_tme {β : Type} {target_el : BitVec 2} (hne : target_el ≠ 0#2)
    (f : PUnit → SailM β) (hf : ExcNonEl0 PostEl (f ())) :
    ExcNonEl0 TmeOk (EStateM.bind (readReg Register.PSTATE) fun w =>
      EStateM.bind (writeReg Register.PSTATE { w with EL := target_el }) f) := by
  intro s htme
  simp only [bind, EStateM.bind, readReg, PreSail.readReg, writeReg, PreSail.writeReg, get, getThe,
    MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    pure, EStateM.pure, Register.PSTATE]
  have h1 := hf { s with regs := { s.regs with PSTATE := { s.regs.PSTATE with EL := target_el } } }
    ⟨hne, htme⟩
  cases h
    : f () { s with regs := { s.regs with PSTATE := { s.regs.PSTATE with EL := target_el } } } with
  | ok a t => rw [h] at h1; exact h1.2
  | error e t => rw [h] at h1; exact h1

theorem bind_pstate_mid_upd_postEl {α : Type} (m : SailM α)
    (hnu : IsaWitness.Std.Kit.Tools.NoUser.NoUser m) (hpr
      : IsaWitness.Std.Kit.Core.SuccessFrame.Preserves elTmeProj m)
    (upd : ProcState → α → ProcState) (hEL : ∀ p a, (upd p a).EL = p.EL) :
    ExcNonEl0 PostEl (do
      let w ← ((do readReg Register.PSTATE) : SailM ProcState)
      let a ← ((do m) : SailM α)
      writeReg Register.PSTATE (upd w a)) := by
  intro s ⟨hel, htme⟩
  simp only [bind, EStateM.bind, readReg, PreSail.readReg, writeReg, PreSail.writeReg, get, getThe,
    MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    pure, EStateM.pure, Register.PSTATE]
  cases hm : m s with
  | error e t =>
    intro he; subst he; exact (hnu s (.Error_ExceptionTaken ()) t hm).elim
  | ok a t =>
    have heq := hpr s a t hm
    have h1 : t.regs.FeatureImpl = s.regs.FeatureImpl := congrArg (fun p => p.2.1) heq
    have h2 : t.regs.TSTATE = s.regs.TSTATE := congrArg (fun p => p.2.2) heq
    refine ⟨by rw [hEL]; exact hel, ?_⟩
    rcases htme with hno | hz
    · exact .inl (by unfold featureAt at hno ⊢; rw [h1]; exact hno)
    · exact .inr (by rw [h2]; exact hz)

end ExcNonEl0

meta section
open Lean Meta Elab Tactic

def tryApplyConst (g : MVarId) (nm : Name) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  try
    let c ← mkConstWithFreshMVarLevels nm
    let sub ← g.apply c
    return some sub
  catch _ =>
    restoreState s
    return none

def tryApplyExpr (g : MVarId) (e : Expr) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  try
    let sub ← g.apply e
    return some sub
  catch _ =>
    restoreState s
    return none

partial def introForalls (g : MVarId) : MetaM MVarId := do
  let ty ← instantiateMVars (← g.getType)
  if ty.isForall then
    let (_, next) ← g.intro1
    introForalls next
  else
    return g

def isMonadicType (t : Expr) : MetaM Bool := do
  let (_, _, body) ← forallMetaTelescope t
  let fn := body.getAppFn
  return fn.isConstOf ``EStateM || fn.isConstOf ``ExceptT || fn.isConstOf ``SailM ||
    fn.isConstOf ``SailME

partial def solveExc (facts : Array Expr) (g : MVarId) (depth : Nat := 0) :
    TacticM Unit := do
  if depth > 600 then throwError "exc_el: depth limit reached at {g}"
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    if (← try g.assumption; pure true catch _ => pure false) then return
    let isE := tgt.isAppOfArity ``ExcNonEl0E 4
    let isM := tgt.isAppOfArity ``ExcNonEl0 3
    if !isE && !isM then
      if let some inst ← synthInstance? tgt then
        g.assign inst; return
      throwError "exc_el: non-ExcNonEl0 goal\n{tgt}"
    let P := tgt.appFn!.appArg!
    let m := tgt.appArg!.consumeMData
    if let .letE n t v b _ := m then
      if (← isMonadicType t) then
        let mkInv (act : Expr) : MetaM Expr := do
          let ty ← inferType act
          let isActE := ty.getAppFn.isConstOf ``SailME || ty.getAppFn.isConstOf ``ExceptT
          if isActE then mkAppM ``ExcNonEl0E #[P, act] else mkAppM ``ExcNonEl0 #[P, act]
        let jpGoal ← forallTelescope t fun xs _ => do
          mkForallFVars xs (← mkInv (mkAppN v xs))
        let jpMVar ← mkFreshExprSyntheticOpaqueMVar jpGoal
        let jpBody ← introForalls jpMVar.mvarId!
        solveExc facts jpBody (depth + 1)
        let jpProof ← instantiateMVars jpMVar
        let forallTy ← withLocalDeclD n t fun x => do
          let hjpTy ← forallTelescope t fun ys _ => do
            mkForallFVars ys (← mkInv (mkAppN x ys))
          let bodyGoal := tgt.appFn!.app (b.instantiate1 x)
          mkForallFVars #[x] (mkForall `_hjp .default hjpTy bodyGoal)
        let sub ← mkFreshExprSyntheticOpaqueMVar forallTy
        g.assign (mkApp2 sub v jpProof)
        let (_, sg1) ← sub.mvarId!.intro1
        let (hjpFvar, sg2) ← sg1.intro1
        solveExc (facts.push (.fvar hjpFvar)) sg2 (depth + 1)
        return
      else
        let forallTy := mkForall n .default t (tgt.appFn!.app b)
        let sub ← mkFreshExprSyntheticOpaqueMVar forallTy
        g.assign (mkApp sub v)
        let (_, sg) ← sub.mvarId!.intro1
        solveExc facts sg (depth + 1)
        return
    let m ← if m.getAppFn.isProj then whnfI m else pure m.headBeta
    if m != tgt.appArg! then
      let g' ← g.change (tgt.appFn!.app m)
      solveExc facts g' (depth + 1)
      return
    let fn := m.getAppFn
    let matchHeadOf (cand : Expr) : Bool :=
      let cf := cand.getAppFn
      (cf.isConst && fn.isConst && cf.constName! == fn.constName!) ||
      (cf.isFVar && fn.isFVar && cf.fvarId! == fn.fvarId!)
    let isBindHead := fn.isConst && (fn.constName! == ``EStateM.bind ||
      fn.constName! == ``Bind.bind)
    let allowFacts := !isBindHead || (m.getAppArgs.size == 6 &&
      let blhs := m.getAppArgs[4]!.consumeMData
      (blhs.isAppOf ``readReg || blhs.isAppOf ``PreSail.readReg) &&
      blhs.getAppArgs.any (·.isConstOf ``Register.PSTATE)) ||
        (m.getAppArgs.size == 6 &&
        (let bl := m.getAppArgs[4]!.consumeMData; bl.isAppOf ``ELR_set__1 ||
        bl.isAppOf ``UsingAArch32 || bl.isAppOf ``HaltOnBreakpointOrWatchpoint ||
        bl.isAppOf ``HaveTME || m.getAppArgs[0]!.isAppOf ``SailME ||
        m.getAppArgs[0]!.isAppOf ``ExceptT))
    if allowFacts then
      for f in facts do
        let fty ← inferType f
        let (_, _, fbody) ← forallMetaTelescope fty
        if fbody.isAppOfArity ``ExcNonEl0 3 || fbody.isAppOfArity ``ExcNonEl0E 4 then
          if matchHeadOf fbody.appArg! then
            if let some subs ← tryApplyExpr g f then
              for sg in subs do
                if !(← sg.isAssigned) then
                  if (← try sg.assumption; pure true catch _ => pure false) then continue
                  solveExc facts sg (depth + 1)
              return
    let applyOne (lem : Name) : TacticM Bool := do
      if let some subs ← tryApplyConst g lem then
        for sg in subs do
          if !(← sg.isAssigned) then
            let sg' ← introForalls sg
            solveExc facts sg' (depth + 1)
        return true
      return false
    if m.isLambda then
      if ← applyOne ``ExcNonEl0.throw_exit_exc then return
      if ← applyOne ``ExcNonEl0.throw_assert_exc then return
    if fn.isConst then
      let c := fn.constName!
      if c == ``EStateM.bind || c == ``Bind.bind then
        let bargs := m.getAppArgs
        if bargs.size == 6 then
          let blhs := bargs[4]!.consumeMData
          if blhs.isAppOf ``VBAR_read then
            if let some [] ← tryApplyConst g ``ExcNonEl0.vbar0_bind_exc then return
          let isHaveTmeBind := (blhs.isAppOf ``EStateM.bind || blhs.isAppOf ``Bind.bind) &&
            blhs.getAppArgs.size == 6 && blhs.getAppArgs[4]!.consumeMData.isAppOf ``HaveTME
          if P.isConstOf ``TmeOk || P.eta.isConstOf ``TmeOk then
            if isHaveTmeBind then
              if let some [sub] ← tryApplyConst g ``ExcNonEl0.skip_tme_bind_tme then
                solveExc facts (← introForalls sub) (depth + 1); return
            if (blhs.isAppOf ``readReg || blhs.isAppOf ``PreSail.readReg) &&
                blhs.getAppArgs.any (·.isConstOf ``Register.PSTATE) then
              let brhs := bargs[5]!.consumeMData
              if let .lam _ wt wb _ := brhs then
                let wb' := wb.consumeMData
                if (wb'.isAppOf ``EStateM.bind || wb'.isAppOf ``Bind.bind) &&
                    wb'.getAppArgs.size == 6 then
                  let wr := wb'.getAppArgs[4]!.consumeMData
                  let cont := wb'.getAppArgs[5]!.consumeMData
                  if (wr.isAppOf ``writeReg || wr.isAppOf ``PreSail.writeReg) &&
                      wr.getAppArgs.any (·.isConstOf ``Register.PSTATE) then
                    let newVal := wr.getAppArgs.back!
                    -- Check if newVal.EL is NOT p.EL (i.e. it actually sets EL := target_el!)
                    let setsEL ← withLocalDeclD `p wt fun p => do
                      let lhsEL ← mkProjection (newVal.instantiate1 p) `EL
                      let rhsEL ← mkProjection p `EL
                      return !(← isDefEq lhsEL rhsEL)
                    if setsEL && !cont.hasLooseBVar 0 then
                      let st ← saveState
                      if let some [subNe, subF] ← tryApplyConst g ``ExcNonEl0.bind_setEL_tme then
                        if (← try subNe.assumption; pure true catch _ => pure false) then
                          solveExc facts (← introForalls subF) (depth + 1); return
                      restoreState st
          if P.isConstOf ``ErrCtx || P.eta.isConstOf ``ErrCtx then
            if isHaveTmeBind then
              if let some [sub] ← tryApplyConst g ``ExcNonEl0.skip_tme_bind_errCtx then
                solveExc facts (← introForalls sub) (depth + 1); return
        if P.isConstOf ``PostEl || P.eta.isConstOf ``PostEl then
          let args := m.getAppArgs
          let (lhs?, rhs?) :=
            if c == ``EStateM.bind && args.size == 6 then (some args[4]!, some args[5]!)
            else if c == ``Bind.bind && args.size == 6 then (some args[4]!, some args[5]!)
            else (none, none)
          if let (some lhs, some rhs) := (lhs?, rhs?) then
            let lhs := lhs.consumeMData
            let rhs := rhs.consumeMData
            if (lhs.isAppOf ``readReg || lhs.isAppOf ``PreSail.readReg) &&
                lhs.getAppArgs.any (·.isConstOf ``Register.PSTATE) then
              if let .lam wn wt wb bi := rhs then
                let wb' := wb.consumeMData
                let (wr?, cont?) :=
                  if (wb'.isAppOf ``EStateM.bind ||
                    wb'.isAppOf ``Bind.bind) && wb'.getAppArgs.size == 6 then
                    (some wb'.getAppArgs[4]!, some wb'.getAppArgs[5]!)
                  else if wb'.isAppOf ``writeReg || wb'.isAppOf ``PreSail.writeReg then
                    (some wb', none)
                  else (none, none)
                if let (some mMid, some _) := (wr?, cont?) then
                  if mMid.consumeMData.isAppOf ``SCTLR_read__1 then
                    for f in facts do
                      let (_, _, fb) ← forallMetaTelescope (← inferType f)
                      if fb.isAppOfArity ``ExcNonEl0 3 &&
                          (fb.appArg!.getAppFn.isConstOf ``EStateM.bind ||
                           fb.appArg!.getAppFn.isConstOf ``Bind.bind) then
                        if let some [] ← withReducible (tryApplyExpr g f) then return
                if let some wr := wr? then
                  let wr := wr.consumeMData
                  if (wr.isAppOf ``writeReg || wr.isAppOf ``PreSail.writeReg) &&
                      wr.getAppArgs.any (·.isConstOf ``Register.PSTATE) then
                    let newVal := wr.getAppArgs.back!
                    let upd := Expr.lam wn wt newVal bi
                    let hEL? ← withLocalDeclD `p wt fun p => do
                      let lhsEL ← mkProjection (newVal.instantiate1 p) `EL
                      let rhsEL ← mkProjection p `EL
                      if ← isDefEq lhsEL rhsEL then
                        let pf ← mkEqRefl rhsEL
                        return some (← mkLambdaFVars #[p] pf)
                      else return none
                    if let some hEL := hEL? then
                      if let some cont := cont? then
                        if !cont.hasLooseBVar 0 then
                          let cont' := cont.lowerLooseBVars 1 1
                          let subTy ← mkAppM ``ExcNonEl0 #[mkConst ``PostEl,
                            cont'.app (mkConst ``PUnit.unit [Level.one])]
                          let subM ← mkFreshExprSyntheticOpaqueMVar subTy
                          let pf ← mkAppM ``ExcNonEl0.bind_pstate_upd_postEl #[upd, hEL, cont',
                            subM]
                          if ← withTransparency .instances (isDefEq (← inferType pf) tgt) then
                            g.assign pf
                            solveExc facts subM.mvarId! (depth + 1)
                            return
                      else
                        let pf ← mkAppM ``ExcNonEl0.pstate_upd_postEl #[upd, hEL]
                        g.assign pf
                        return
        if ← applyOne ``ExcNonEl0.bind_exc then return
      if c == ``EStateM.pure then if ← applyOne ``ExcNonEl0.pure_exc then return
      if c == ``EStateM.map then if ← applyOne ``ExcNonEl0.map_exc then return
      if c == ``EStateM.get then if ← applyOne ``ExcNonEl0.get_exc then return
      if c == ``ExceptT.bind then if ← applyOne ``ExcNonEl0.except_bind_exc then return
      if c == ``ExceptT.pure then if ← applyOne ``ExcNonEl0.pure_excE then return
      if c == ``ExceptT.lift then if ← applyOne ``ExcNonEl0.except_lift_exc then return
      if c == ``ExceptT.map then if ← applyOne ``ExcNonEl0.except_map_exc then return
      if c == ``SailME.run then if ← applyOne ``ExcNonEl0.sailME_run_exc then return
      if c == ``SailME.throw then if ← applyOne ``ExcNonEl0.sailME_throw_excE then return
      if c == ``ite then
        if m.getAppArgs.size >= 5 then
          let cond := m.getAppArgs[1]!.consumeMData
          if cond.isAppOf ``Eq && cond.getAppArgs.size == 3 &&
              cond.getAppArgs[1]!.isConstOf ``Bool.false &&
              cond.getAppArgs[2]!.isConstOf ``Bool.true then
            if ← applyOne (if isE then ``ExcNonEl0.ite_false_excE else ``ExcNonEl0.ite_false_exc)
              then return
        if ← applyOne (if isE then ``ExcNonEl0.ite_excE else ``ExcNonEl0.ite_exc) then return
      if c == ``dite then
        if ← applyOne (if isE then ``ExcNonEl0.dite_excE else ``ExcNonEl0.dite_exc) then return
      if c == ``ArmFull.assert ||
        c == ``PreSail.assert then if ← applyOne ``ExcNonEl0.assert_exc then return
      if c == ``readReg || c == ``PreSail.readReg then
        if ← applyOne ``ExcNonEl0.readReg_exc then return
      if c == ``IntRange.forIn' then
        if ← applyOne (if isE then ``ExcNonEl0.int_range_forIn'_excE
          else ``ExcNonEl0.int_range_forIn'_exc) then return
      if c == ``occLabel || c == ``PreSail.occLabel then
        if ← applyOne ``ExcNonEl0.occLabel_errCtx_exc then return
        if ← applyOne ``ExcNonEl0.occLabel_postEl_exc then return
        if ← applyOne ``ExcNonEl0.occLabel_tme_exc then return
      if c == ``__UNKNOWN_bits then
        if ← applyOne ``ExcNonEl0.unknown_bits_errCtx then return
        if ← applyOne ``ExcNonEl0.unknown_bits_postEl then return
        if ← applyOne ``ExcNonEl0.unknown_bits_tme then return
      if c == ``undefined_bitvector_at ||
        c == ``PreSail.undefined_bitvector_at then if ← applyOne ``ExcNonEl0.undef_bv_exc then
        return
      if c == ``undefined_bool_at then if ← applyOne ``ExcNonEl0.undef_bool_exc then return
      if c == ``undefined_int_at then if ← applyOne ``ExcNonEl0.undef_int_exc then return
      if c == ``undefined_PhysMemRetStatus then if ← applyOne ``ExcNonEl0.undef_pmrs_exc then return
      if c == ``Bind.bind || c == ``Pure.pure || c == ``Seq.seq || c == ``SeqLeft.seqLeft ||
          c == ``SeqRight.seqRight || c == ``Functor.map || c == ``MonadLift.monadLift ||
          c == ``MonadLiftT.monadLift || c == ``liftM || c == ``ForIn.forIn ||
            c == ``ForIn'.forIn' ||
          c == ``get || c == ``getThe || c == ``MonadStateOf.get then
        if let some m' ← unfoldDefinition? m then
          let g' ← g.change (tgt.appFn!.app m'.headBeta)
          solveExc facts g' (depth + 1)
          return
      if c.getString! == "casesOn" || c.getString! == "rec" ||
          (isMatcherCore (← getEnv) c) then
        let args := m.getAppArgs
        let discr? : Option Expr :=
          if c == ``Bool.casesOn || c == ``Bool.rec then args[1]?
          else if c == ``Option.casesOn || c == ``Option.rec then args[2]?
          else if c == ``Prod.casesOn || c == ``Prod.rec then args[3]?
          else args.back?
        if let some d := discr? then
          if d.isFVar then
            let subgoals ← g.cases d.fvarId!
            for sg in subgoals do
              solveExc facts sg.mvarId (depth + 1)
            return
          else
            if let .reduced mRed ← reduceMatcher? m then
              let g' ← g.change (tgt.appFn!.app mRed.headBeta)
              solveExc facts g' (depth + 1)
              return
            let (_, g1) ← g.generalize #[{ expr := d }]
            let (fv, g2) ← g1.intro1
            let subgoals ← g2.cases fv
            for sg in subgoals do
              solveExc facts sg.mvarId (depth + 1)
            return
    throwError "exc_el: cannot discharge\n{tgt}"

syntax "exc_el" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| exc_el [$fs,*]) => do
    let facts ← fs.getElems.mapM fun t => elabTerm t none
    let g ← getMainGoal
    solveExc facts g

end
end IsaWitness.Std.Mem.MemReadOk
