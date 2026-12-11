/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
public import IsaWitness.Std.Cycle.Proof.S3El3Traps
public import IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Kit.LoadStore.Sequence
public import IsaWitness.Std.Model.AlwaysErr
public import IsaWitness.Std.Kit.LoadStore.Align
public import IsaWitness.Std.Forms.System.HaltControl
public import IsaWitness.Std.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.Std.Kit.LoadStore.SIMDFP
public import IsaWitness.Std.Kit.LoadStore.LS64
public import IsaWitness.Std.Kit.LoadStore.LS64V
public import IsaWitness.Std.Kit.LoadStore.LS64V0
public import IsaWitness.Std.Kit.LoadStore.LS64Store
public import IsaWitness.Std.Forms.ScalarFP.FmovGenValue
import all IsaWitness.Std.Kit.LoadStore.Sequence
public import IsaWitness.Std.Kit.VectorEnable
public import IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Std.Forms.ScalarFP.Effects
public import IsaWitness.Std.Kit.UserView.ExclusiveEffectsAuto
public import IsaWitness.Std.Kit.LoadStore.RangeTransfer
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public meta import IsaWitness.Std.Kit.LiftableCheck
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Arch.Exception.Internal.Entry

/-!
# S3 (c): generic rules for `Prog.CallArgs`

Guard weakening (`ca_mono`), register tests that record their outcome on the registers (`ca_testRegs`), and the
EL2 query (`ca_askEL2`), whose branches know `el2At`. Independent of the call condition `Q`.
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

variable {Q : ∀ {α : Type}, State → Call α → Prop}

/-- A stronger guard keeps the call condition. -/
public theorem ca_mono (p : Prog) : ∀ {G G' : Regs → Prop}, (∀ r, G' r → G r) →
    p.CallArgs Q G → p.CallArgs Q G' := fun hG h => Prog.CallArgs.mono hG h

/-- The peeked value lies in the peeked function's range. A plain def, so the hypothesis splitter leaves it alone
until the descriptor pass (`ca_mem`) unfolds it after the guard's own equations are substituted. -/
@[expose] public def PeekRange {α : Type} (f : Regs → α) (v : α) : Prop := ∃ r, f r = v

/-- An unsatisfiable guard meets every call condition. -/
public theorem ca_false (p : Prog) : p.CallArgs Q (fun _ => False) := by
  induction p with
  | done => exact .done
  | setRegs g fp fr k ih => exact .setRegs (Prog.CallArgs.mono (fun _ ⟨_, hs, _⟩ => hs) ih)
  | bump _ k ih => exact .bump ih
  | skip _ k ih => exact .skip ih
  | peek f k ih => exact .peek fun v => Prog.CallArgs.mono (fun _ h => h.1) (ih v)
  | choose _ _ k ih => exact .choose fun v => ih v
  | test c t e iht ihe => exact .test (Prog.CallArgs.mono (fun _ h => h.1) iht) (Prog.CallArgs.mono (fun _ h => h.1) ihe)
  | call c k ih => exact .call (fun _ hs => hs.elim) (fun v => Prog.CallArgs.mono (fun _ ⟨_, _, hs, _⟩ => hs) (ih v))
  | raise e => exact .raise

/-- **Peek with its range.** The peeked value is in the range of the peeked function: a pure fact that, unlike
the guard, survives guard resets (loops, continuations started from `True`). -/
public theorem ca_peekR {α : Type} {G : Regs → Prop} {f : Regs → α} {k : α → Prog}
    (h : ∀ v, PeekRange f v → (k v).CallArgs Q (fun r => G r ∧ f r = v)) : (Prog.peek f k).CallArgs Q G := by
  refine .peek fun v => ?_
  by_cases hv : ∃ r, f r = v
  · exact h v hv
  · exact Prog.CallArgs.mono (fun r hr => hv ⟨r, hr.2⟩) (ca_false _)

/-- A register test records its outcome on the registers. -/
public theorem ca_testRegs {G : Regs → Prop} (c : Regs → Bool) {yes no : Prog}
    (hy : yes.CallArgs Q (fun r => G r ∧ c r = true)) (hn : no.CallArgs Q (fun r => G r ∧ c r = false)) :
    (testRegs c yes no).CallArgs Q G := by
  unfold testRegs
  refine .test (ca_mono _ ?_ hy) (ca_mono _ ?_ hn)
  · rintro r ⟨hG, s, rfl, hc⟩; exact ⟨hG, hc⟩
  · rintro r ⟨hG, s, rfl, hc⟩; exact ⟨hG, hc⟩

public theorem ca_bumps {G : Regs → Prop} (sites : List Nat) {p : Prog} (h : p.CallArgs Q G) :
    (sites.foldr Prog.bump p).CallArgs Q G := by
  induction sites with
  | nil => exact h
  | cons s ss ih => exact .bump ih

/-- Sequencing: the second program starts with no path facts. -/
public theorem ca_then (p q : Prog) (hq : q.CallArgs Q (fun _ => True)) :
    ∀ {G : Regs → Prop}, p.CallArgs Q G → (p.thenProg q).CallArgs Q G := by
  induction p with
  | done => intro G _; exact ca_mono _ (fun _ _ => trivial) hq
  | setRegs g fp fr k ih => intro G h; simp only [Prog.thenProg, Prog.CallArgs] at h ⊢; exact ih h
  | bump site k ih => intro G h; simp only [Prog.thenProg, Prog.CallArgs] at h ⊢; exact ih h
  | skip ks k ih => intro G h; simp only [Prog.thenProg, Prog.CallArgs] at h ⊢; exact ih h
  | peek f k ih => intro G h; simp only [Prog.thenProg, Prog.CallArgs] at h ⊢; exact fun v => ih v (h v)
  | choose site u k ih => intro G h; simp only [Prog.thenProg, Prog.CallArgs] at h ⊢; exact fun v => ih v (h v)
  | test c t e iht ihe => intro G h; simp only [Prog.thenProg, Prog.CallArgs] at h ⊢; exact ⟨iht h.1, ihe h.2⟩
  | call c k ih => intro G h; simp only [Prog.thenProg, Prog.CallArgs] at h ⊢; exact ⟨h.1, fun v => ih v (h.2 v)⟩
  | raise e => intro G _; exact .raise

public theorem ca_thenProg {G : Regs → Prop} {p q : Prog} (hp : p.CallArgs Q G) (hq : q.CallArgs Q (fun _ => True)) :
    (p.thenProg q).CallArgs Q G := ca_then p q hq hp

/-- **The EL2 query.** Each branch knows the value of `el2At`. -/
public theorem ca_askEL2 {G : Regs → Prop} {k : Bool → Prog}
    (h : ∀ b, (k b).CallArgs Q (fun r => G r ∧ el2At r = b)) : (askEL2 k).CallArgs Q G := by
  unfold askEL2
  refine ca_testRegs _ (ca_testRegs _ (.bump (ca_testRegs _ ?_ (ca_testRegs _ (ca_bumps _ (ca_testRegs _ ?_ ?_)) ?_)))
    ?_) ?_ <;> refine ca_mono _ ?_ (h _) <;> intro r hr <;>
    refine ⟨?_, ?_⟩ <;>
    first
      | (iterate 7 (try (obtain ⟨hr, -⟩ := hr))); exact hr
      | (simp only [el2At] at hr ⊢; simp_all)

end IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

/-! ## The S3 call condition -/

namespace IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

open ArmFull.Functions IsaWitness.Std.Forms.Branch

/-- Exception level a trap may target on its path: EL1, or EL2 with EL2 enabled. -/
public def TargetOK (r : Regs) (el : BitVec 2) : Prop := el = 1#2 ∨ (el = 2#2 ∧ el2At r = true)

/-- The kinds the (widened) entry transports take (l6-2's `EntryLivenessKindExt`, main bed68c58). -/
public def KindOK (k : Exception) : Prop :=
  IsaWitness.Std.Exception.EntryLivenessKind k ∨ k = .Exception_SVEAccessTrap ∨ k = .Exception_SMEAccessTrap ∨
    k = .Exception_LDST64BTrap

/-- The LS64 trap targets EL1, or EL2 only with EL2 enabled. -/
public theorem ls64El_ok (r : Regs) : TargetOK r (LdstKit.ls64El r) := by
  unfold LdstKit.ls64El TargetOK
  by_cases h1 : LdstKit.ls64Hcrx r = true
  · simp only [h1, if_true]
    simp only [LdstKit.ls64Hcrx, Bool.and_eq_true] at h1
    exact Or.inr ⟨rfl, h1.1.2⟩
  · simp only [h1, Bool.false_eq_true, if_false]
    by_cases h2 : hostAt r = true
    · simp only [h2, if_true]
      simp only [hostAt, Bool.and_eq_true] at h2
      exact Or.inr ⟨rfl, h2.1.2⟩
    · simp only [h2, Bool.false_eq_true, if_false]
      by_cases h3 : (el2At r && hcrTge r) = true
      · simp only [h3, if_true]
        simp only [Bool.and_eq_true] at h3
        exact Or.inr ⟨rfl, h3.1⟩
      · simp only [h3, Bool.false_eq_true, if_false]
        exact Or.inl rfl

/-- The LS64 (ST64BV/ST64BV0) trap targets EL1, or EL2 only with EL2 enabled. -/
public theorem lsvEl_ok (r : Regs) : TargetOK r (LdstKit.lsvEl r) := by
  unfold LdstKit.lsvEl TargetOK
  by_cases h1 : LdstKit.lsvHcrx r = true
  · simp only [h1, if_true]
    simp only [LdstKit.lsvHcrx, Bool.and_eq_true] at h1
    exact Or.inr ⟨rfl, h1.1.2⟩
  · simp only [h1, Bool.false_eq_true, if_false]
    by_cases h2 : hostAt r = true
    · simp only [h2, if_true]
      simp only [hostAt, Bool.and_eq_true] at h2
      exact Or.inr ⟨rfl, h2.1.2⟩
    · simp only [h2, Bool.false_eq_true, if_false]
      by_cases h3 : (el2At r && hcrTge r) = true
      · simp only [h3, if_true]
        simp only [Bool.and_eq_true] at h3
        exact Or.inr ⟨rfl, h3.1⟩
      · simp only [h3, Bool.false_eq_true, if_false]
        exact Or.inl rfl

/-- The ST64BV0 trap target, under `lsoTrap`: EL1, or EL2 with EL2 enabled, or EL3 on the `EnAS0` leg. -/
public theorem lsoEl_ok (r : Regs) (h : LdstKit.lsoTrap r = true) :
    TargetOK r (LdstKit.lsoEl r) ∨ (LdstKit.lsoEl r = 3#2 ∧ EL3As0Trap r) := by
  unfold LdstKit.lsoEl
  by_cases hb : LdstKit.lsoTrapB r = true
  · simp only [hb, if_true]
    left
    unfold LdstKit.lsoElB TargetOK
    by_cases h1 : LdstKit.lsoHcrx r = true
    · simp only [h1, if_true]
      simp only [LdstKit.lsoHcrx, Bool.and_eq_true] at h1
      exact Or.inr ⟨rfl, h1.1.2⟩
    · simp only [h1, Bool.false_eq_true, if_false]
      by_cases h2 : hostAt r = true
      · simp only [h2, if_true]
        simp only [hostAt, Bool.and_eq_true] at h2
        exact Or.inr ⟨rfl, h2.1.2⟩
      · simp only [h2, Bool.false_eq_true, if_false]
        by_cases h3 : (el2At r && hcrTge r) = true
        · simp only [h3, if_true]
          simp only [Bool.and_eq_true] at h3
          exact Or.inr ⟨rfl, h3.1⟩
        · simp only [h3, Bool.false_eq_true, if_false]
          exact Or.inl rfl
  · simp only [hb, Bool.false_eq_true, if_false]
    right
    refine ⟨rfl, ?_⟩
    unfold LdstKit.lsoTrap at h
    simp only [hb, Bool.false_or] at h
    exact el3As0Trap_iff.2 h

/-- Exception kinds whose record leaves FAR unreported (`Exception.reportsFar = false`). -/
public def NoFarKinds : List Exception :=
  [.Exception_SupervisorCall, .Exception_Uncategorized, .Exception_SError, .Exception_BranchTarget,
   .Exception_SPAlignment, .Exception_AdvSIMDFPAccessTrap, .Exception_FPTrappedException,
   .Exception_SVEAccessTrap, .Exception_SMEAccessTrap, .Exception_LDST64BTrap, .Exception_IRQ, .Exception_FIQ,
   .Exception_SoftwareBreakpoint, .Exception_SystemRegisterTrap, .Exception_IllegalState]

public theorem reportsFar_false_of {k : Exception} (h : k ∈ NoFarKinds) : Exception.reportsFar k = false := by
  simp only [NoFarKinds, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

/-- **Per-exception argument condition**: `PartTakenQ`'s exception clause in the program's own vocabulary
(`el2At`), with the EL3 trap residue (`S3El3Traps.EL3TrapCall`) as explicit disjuncts. -/
public def ExcOK (r : Regs) : Exc → Prop
  | .fpAccessTrap el => TargetOK r el ∨ (el = 3#2 ∧ (hasEL3 r && el3TrapEnabled r) = true)
  | .systemAccessTrap el ec => (ec = 0 ∨ ec = 7 ∨ ec = 24) ∧ TargetOK r el
  | .takeException el rec _ _ =>
      (TargetOK r el ∨ (el = 3#2 ∧ EL3VecTrap r) ∨ (el = 3#2 ∧ EL3As0Trap r)) ∧ KindOK rec.exceptype ∧ rec.pavalid = false ∧
        Exception.reportsFar rec.exceptype = false ∧ (ExceptionClass.ofException rec.exceptype).writesFar = false
  | .alignmentAbort _ acc => acc.ls64 = false ∧ (acc.acctype == .AccessType_IFETCH) = false
  | _ => True

/-- **The census call condition**: `PartTakenQ`'s clauses (S3PartTaken), with the exception clause as `ExcOK`. -/
public def ExcArgsOK : ∀ {α : Type}, State → Call α → Prop
  | _, s, .exc e => ExcOK s.regs e
  | _, _, .mem (.read _ n acc) =>
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) ∧ acc.write = false ∧ acc.read = true ∧
    acc.atomicop = false ∧ acc.rcw = false
  | _, _, .mem (.readP _ n acc pair) =>
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    (pair = true → n = 8 ∨ n = 16) ∧
    Mem.Store.DataLoadAcc acc ∧
    (acc.acctype = .AccessType_GPR → (acc.acqsc || acc.acqpc || acc.relsc) = false)
  | _, _, .mem (.write _ n acc _) =>
    (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) ∧ acc.write = true ∧ acc.read = false ∧
    acc.atomicop = false ∧ acc.rcw = false ∧ (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
  | _, _, .mem (.writeP _ n acc pair _) =>
    (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) ∧ acc.write = true ∧ acc.read = false ∧
    acc.atomicop = false ∧ acc.rcw = false ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    (pair = true → n = 8 ∨ n = 16)
  | _, _, .mem (.writePO _ n acc pair _ _) =>
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
    (pair = true → n = 8 ∨ n = 16) ∧
    acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧
    (acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_ASIMD) ∧
    acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false ∧
    acc.write = true ∧ acc.read = false ∧ acc.atomicop = false ∧ acc.rcw = false
  | _, u, .mem (.atomic _ _ _ acc) =>
    acc.el = u.regs.PSTATE.EL ∧ acc.ss = Mem.security0 u.regs ∧
    acc.acctype = AccessType.AccessType_GPR ∧
    acc.transactional = Mem.tmeFlag u.regs ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false ∧
    acc.atomicop = true ∧ acc.rcw = false
  | _, _, .mem (.setExclusive _ size) => size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16
  | _, _, .mem (.exclusivePass _ size) => size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16
  | _, u, .mem (.gcsPush _) => gcsPushAt u.regs = true
  | _, u, .mem (.gcsPop _ _) => gcsPushAt u.regs = true
  | _, _, .mem (.atomicRCW _ _ _ _) => False
  | _, _, .mem (.tagRead _ _) => False
  | _, _, .mem (.tagWrite _ _ _) => False
  | _, u, .mem (.load64B _ _) => featureAt u.regs .FEAT_LS64 = true
  | _, u, .mem (.store64B _ _ _) => featureAt u.regs .FEAT_LS64 = true
  | _, u, .mem (.store64BRet _ _ _) =>
    featureAt u.regs .FEAT_LS64_V = true ∨ featureAt u.regs .FEAT_LS64_ACCDATA = true
  | _, u, .debug (.changeState _) => haltedAt u.regs = true
  | _, u, .debug .haltInstruction => Forms.System.HaltControl.hde u.regs = true
  | _, u, .failDsbTransaction => Forms.System.DsbBody.inTransaction u.regs = true
  | _, u, .profile (.speSetDataVA _) => Register.SPESampleInFlight.get u.regs = true
  | _, u, .profile (.speSampleExtendedLoadStore _ _ _ _) => Register.SPESampleInFlight.get u.regs = true
  | _, u, .query q => LdstKit.BigEnd.bigEndPre u.regs → q.pre u.regs
  | _, u, .sys (.writePState f _) =>
    f ∈ [PSTATEField.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO, .PSTATEField_DAIFSet,
      .PSTATEField_DAIFClr] ∨ featureAt u.regs .FEAT_SME = true
  | _, _, _ => True

end IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

/-! ## Stepper -/

open Lean Meta Elab Tactic

namespace IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

private meta def isCA (t : Expr) : Bool := t.getAppFn.isConstOf ``Prog.CallArgs

/-- Wrapper heads and their rules. Later rules are proved below with this stepper, so a rule is used only once it is
in the environment. -/
private meta def caRules : List (Name × Name) :=
  [(``SimdAccess.testRegs, ``ca_testRegs), (``Prog.thenProg, ``ca_thenProg), (``SimdAccess.askEL2, ``ca_askEL2), (``List.foldr, ``ca_bumps),
   (``SimdAccess.askHost, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_askHost),
   (``SimdAccess.askFullA64, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_askFullA64),
   (``VectorEnable.askEL0Mode, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_askEL0Mode),
   (``VectorEnable.queryMode, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_queryMode),
   (``VectorEnable.askEnabled, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_askEnabled),
   (``SimdLength.lengthSetup, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_lengthSetup),
   (``SimdAccess.checkEL3, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_checkEL3),
   (``SimdAccess.checkCptr, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_checkCptr),
   (``SimdAccess.checkFpen, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_checkFpen),
   (``SimdAccess.streamingTrap, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_streamingTrap),
   (``SimdAccess.checkStreaming, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_checkStreaming),
   (``SimdAccess.checkAdvSimd, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_checkAdvSimd),
   (``Forms.ScalarFP.processException, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_processException),
   (``Forms.ScalarFP.Effects.lower, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_lower),
   (``EodCases.eodW, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_eod),
   (``LdstKit.ExclStoreCU.cuStep, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_cu),
   (``RangeTransfer.program, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_range),
   (`IsaWitness.Std.Forms.ScalarFP.FmovGen.writeF, `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_fmovWriteF)]

private meta def caRule (env : Environment) (h : Name) : Option Name :=
  match caRules.lookup h with
  | some r => if env.contains r then some r else none
  | none => none

/-- Head beta and `let`/`have` instantiation, repeated. -/
private meta partial def betaZeta (e : Expr) : MetaM Expr := do
  let e' := e.consumeMData.headBeta
  match e' with
  | .letE _ _ v b _ => betaZeta (b.instantiate1 v)
  | _ => if e' == e then return e else betaZeta e'

/-- Close a register-fact goal from a hypothesis about another state with the same registers: state tests record
`a.regs = b.regs`, so rewrite `g` along a chain of such equations (either direction, at most `depth` rewrites) and
close by `assumption` or `rfl`. -/
private meta partial def regsClose (g : MVarId) (eqs : Array FVarId) (depth : Nat) : MetaM Bool := do
  for d in eqs do
    for symm in [true, false] do
      let saved ← saveState
      try
        let res ← g.rewrite (← g.getType) (mkFVar d) (symm := symm)
        let g' ← g.replaceTargetEq res.eNew res.eqProof
        let closed ← (do g'.assumption; pure true) <|> (do g'.refl; pure true) <|> pure false
        if closed then return true
        if depth > 1 then
          if ← regsClose g' eqs (depth - 1) then return true
        saved.restore
      catch _ => saved.restore
  return false

elab "ca_regs" : tactic => withMainContext do
  let g ← getMainGoal
  let mut eqs : Array FVarId := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some (_, l, r) := t.eq? | continue
    let isRegs (e : Expr) : MetaM Bool := do
      if e.isProj || (match e.getAppFn.constName? with | some (.str _ "regs") => true | _ => false) then return true
      if e.isFVar then
        return (match (← whnfR (← inferType e)).getAppFn.constName? with | some (.str _ "Regs") => true | _ => false)
      return false
    unless (← isRegs l) && (← isRegs r) do continue
    eqs := eqs.push d.fvarId
  if ← regsClose g eqs 4 then
    replaceMainGoal []
  else
    throwError "ca_regs: no register equation chain closes the goal"

/-- Split one `∧`/`∃` hypothesis (path guards pack the earlier steps' facts this way). -/
elab "ca_flat1" : tactic => withMainContext do
  let g ← getMainGoal
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← whnfR (← instantiateMVars d.type)
    if t.isAppOfArity ``And 2 || t.isAppOfArity ``Exists 2 then
      let gs ← g.cases d.fvarId
      replaceMainGoal (gs.toList.map (·.mvarId))
      return
  throwError "ca_flat1: no conjunction or existential hypothesis"

macro "ca_flat" : tactic => `(tactic| repeat ca_flat1)

/-- Close `∀ r, G r → featureAt r feat = true` from the feature test recorded in the guard. -/
macro "ca_featI" : tactic =>
  `(tactic| (intro r hr; ca_flat; (try simp only [Bool.and_eq_true] at *); ca_flat; first | assumption | ca_regs))

/-- One step on a `Prog.CallArgs` goal. -/
elab "ca_step" : tactic => withMainContext do
  let env ← getEnv
  let goal ← getMainGoal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless isCA target do throwError "not a CallArgs goal"
  let args := target.getAppArgs
  let p0 ← betaZeta (← instantiateMVars args.back!)
  let some h0 := p0.getAppFn.constName? | throwError "program head is not a constant"
  let program : Expr ← if (caRule env h0).isSome || env.isConstructor h0 then pure p0
    else IsaWitness.Std.UserView.LiftableCheck.step p0 (stop := fun h => (caRule env h).isSome)
  let some head := program.getAppFn.constName? | throwError "program has no exposed head"
  let updated ← goal.replaceTargetDefEq (mkAppN target.getAppFn (args.pop.push program))
  replaceMainGoal [updated]
  if head == ``RangeTransfer.program || head == ``RangeTransfer.programFrom then
    let ruleName := if head == ``RangeTransfer.program then `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_rangeLS64 else `IsaWitness.Std.Cycle.Proof.S3CallArgsAuto.ca_rangeFromLS64
    for feat in [``Feature.FEAT_LS64, ``Feature.FEAT_LS64_V, ``Feature.FEAT_LS64_ACCDATA] do
      let saved ← saveState
      try
        let rule ← mkConstWithFreshMVarLevels ruleName
        let gs ← updated.apply (mkApp rule (mkConst feat))
        match gs with
        | [hGI, fin] =>
          setGoals [hGI]
          evalTactic (← `(tactic| ca_featI))
          unless (← getGoals).isEmpty do throwError "ca_featI left goals"
          setGoals [fin]
          return
        | _ => throwError "ca_rangeLS64: unexpected goals"
      catch _ => saved.restore
  if let some rule := caRule env head then
    replaceMainGoal (← updated.apply (← mkConstWithFreshMVarLevels rule))
  else if env.isConstructor head then
    let .str pre c := head | throwError "anonymous head"
    unless pre == ``Prog do throwError "{head} is not a program constructor"
    if c == "peek" then evalTactic (← `(tactic| apply ca_peekR))
    else evalTactic (← `(tactic| apply $(mkIdent (Name.str ``Prog.CallArgs c))))
  else if head == ``ite || head == ``dite || head == ``cond || (← isMatcher head) then
    evalTactic (← `(tactic| split))
  else throwError "unsupported program head {head}"

/-- Reduce an `ExcArgsOK s (c s)` obligation by `whnf` (no equation lemmas for the catch-all matches). -/
elab "ca_red" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.getAppFn.isConstOf ``ExcArgsOK do throwError "ca_red: not an ExcArgsOK goal"
  replaceMainGoal [← g.replaceTargetDefEq (← whnfD t)]

/-- Split every conjunction and existential among the hypotheses. -/
private meta partial def splitAnds (g : MVarId) : MetaM MVarId := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← whnfR (← instantiateMVars d.type)
    if t.isAppOfArity ``And 2 || t.isAppOfArity ``Exists 2 then
      let gs ← g.cases d.fvarId
      if h : gs.size = 1 then return ← splitAnds gs[0].mvarId
  return g

elab "split_ands" : tactic => withMainContext do
  replaceMainGoal [← splitAnds (← getMainGoal)]

/-- The target condition `TargetOK r el` from the path facts. -/
macro "ca_target" : tactic =>
  `(tactic| first
    | exact Or.inl rfl
    | (subst_vars; exact ls64El_ok _)
    | (subst_vars; exact lsvEl_ok _)
    | (rename_i h; obtain ⟨-, h⟩ := h; subst h; exact lsvEl_ok _)
    | (rename_i h; obtain ⟨-, h⟩ := h; subst h; exact ls64El_ok _)
    | (refine Or.inr ⟨rfl, ?_⟩; first | assumption | (subst_vars; assumption)))

/-- Evaluate the exception kind in a `KindOK` goal to a constructor. -/
elab "kind_norm" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.isAppOfArity ``KindOK 1 do throwError "kind_norm: not a KindOK goal"
  let k ← withTransparency .all (whnf t.appArg!)
  replaceMainGoal [← g.replaceTargetDefEq (mkApp t.appFn! k)]

macro "ca_kind" : tactic =>
  `(tactic| first
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inr rfl))
    | (kind_norm; simp only [KindOK, IsaWitness.Std.Exception.entryLivenessKind_iff, reduceCtorEq, or_false,
        false_or, or_true, true_or]; done))

/-- Evaluate the exception kind inside a `reportsFar k = false` goal to a constructor. -/
elab "kind_far" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := t.eq? | throwError "kind_far: not an equation"
  unless lhs.isAppOfArity ``IsaWitness.Std.Exception.reportsFar 1 do throwError "kind_far: not a reportsFar goal"
  let k ← withTransparency .all (whnf lhs.appArg!)
  replaceMainGoal [← g.replaceTargetDefEq (← mkEq (mkApp lhs.appFn! k) rhs)]

/-- Evaluate `reportsFar` of the record's kind. -/
macro "ca_far" : tactic => `(tactic| (kind_far; exact reportsFar_false_of (by simp only [NoFarKinds, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false, false_or, true_or, or_true])))

/-- Delta-expand size helpers and access-descriptor builders in the goal. -/
elab "ca_dexp" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let sizes := ["dsz", "dbytes", "regsz", "datasize", "esize", "ebytes", "elsz", "elbytes", "msize", "mbytes", "nbytes", "bytesize"]
  let t' ← deltaExpand t fun n =>
    (`IsaWitness.Std).isPrefixOf n &&
      (match n with
       | .str _ l => sizes.contains l || l.startsWith "acc" || l.startsWith "newAccDesc" || l.startsWith "mark"
       | _ => false)
  replaceMainGoal [← g.replaceTargetDefEq t']

public theorem laneBytes_ok (l : LdstKit.StructureLaneSize) :
    l.bytes = 1 ∨ l.bytes = 2 ∨ l.bytes = 4 ∨ l.bytes = 8 ∨ l.bytes = 16 := by
  cases l <;> simp [LdstKit.StructureLaneSize.bytes]

@[simp] public theorem laneBytes_ne16 (l : LdstKit.StructureLaneSize) : (l.bytes == 16) = false := by
  cases l <;> rfl

public theorem vtsBytes_ok (v : LdstKit.VectorTransferSize) :
    v.bytes = 1 ∨ v.bytes = 2 ∨ v.bytes = 4 ∨ v.bytes = 8 ∨ v.bytes = 16 := by
  cases v <;> decide

/-- A path through an always-erring exception call is dead: its `run = ok` path fact is impossible. -/
public theorem ca_dead_ae {e : Exc} (hae : AlwaysErr e.run) {s t : State} {v : Unit}
    (h : (Call.exc e).run s = .ok v t) : False := by
  obtain ⟨_, _, he⟩ := hae.err s
  change e.run s = _ at h
  rw [he] at h
  cases h

public theorem dead_bte {va : BitVec 52} {s t : State} {v : Unit}
    (h : (Call.exc (.branchTargetException va)).run s = .ok v t) : False :=
  ca_dead_ae (e := .branchTargetException va) (ae_bte va) h

public theorem dead_sp {s t : State} {v : Unit} (h : (Call.exc .spAlignmentFault).run s = .ok v t) : False :=
  ca_dead_ae (e := .spAlignmentFault) LdstKit.ae_spAlign h

public theorem dead_take {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int} {s t : State} {v : Unit}
    (h : (Call.exc (.takeException el rec ret off)).run s = .ok v t) : False :=
  ca_dead_ae (e := .takeException el rec ret off) (ae_take el rec ret off) h

/-- Close any goal on a dead path: a branch-target exception, SP alignment fault or exception entry that returned
`ok` (each always errs). -/
macro "ca_dead" : tactic =>
  `(tactic| first | exact (dead_bte ‹_›).elim | exact (dead_sp ‹_›).elim | exact (dead_take ‹_›).elim)

/-- HLT: halting is allowed only with `EDSCR.HDE` set. -/
public theorem hde_of_allowed {r : Regs} (h : Forms.System.HaltControl.allowed r = true) :
    Forms.System.HaltControl.hde r = true := by
  simp only [Forms.System.HaltControl.allowed, Bool.and_eq_true] at h; exact h.1

/-- Marking the instruction BTI-compatible leaves `EDSCR` alone. -/
public theorem hde_mark (r : Regs) :
    Forms.System.HaltControl.hde (Register.BTypeCompatible.set true r) = Forms.System.HaltControl.hde r := rfl

/-- The HLT call condition from the `allowed` test, through the BTI mark: try the goal as is, then after rewriting
along one `x.regs = e` hypothesis (a `setRegs` guard), each time closing from `allowed` via `hde_mark`. -/
elab "ca_hde" : tactic => withMainContext do
  let g ← getMainGoal
  let rest := (← getGoals).drop 1
  let close : TacticM Unit := evalTactic (← `(tactic|
    ((try simp only [hde_mark]); apply hde_of_allowed; first | assumption | ca_regs)))
  let attempt (g' : MVarId) : TacticM Bool := do
    let saved ← saveState
    setGoals [g']
    try close; if (← getGoals).isEmpty then return true else saved.restore; return false
    catch _ => saved.restore; return false
  if ← attempt g then setGoals rest; return
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some (_, l, _) := t.eq? | continue
    let isRegs := l.isProj || (match l.getAppFn.constName? with | some (.str _ "regs") => true | _ => false)
    unless isRegs do continue
    let tgt ← instantiateMVars (← g.getType)
    unless (← kabstract tgt l).hasLooseBVars do continue
    let some g' ← observing? (do
        let res ← g.rewrite tgt (mkFVar d.fvarId)
        g.replaceTargetEq res.eNew res.eqProof) | continue
    if ← attempt g' then setGoals rest; return
  throwError "ca_hde: no route"

/-- Close one conjunct of a memory-call clause after `ca_dexp`. -/
macro "ca_close" : tactic => `(tactic| first
  | assumption
  | ca_dead
  | ca_regs
  | exact laneBytes_ok _
  | exact vtsBytes_ok _
  | decide
  | rfl
  | ca_hde
  | (left; simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false, false_or, true_or, or_true]; done)
  | (left; first | assumption | ca_regs)
  | (right; first | assumption | ca_regs)
  | (simp only [Bool.and_eq_true] at *; split_ands; first | assumption | ca_regs)
  | (simp; done)
  | (simp [laneBytes_ne16]; done)
  | ((repeat' split) <;> (simp; done))
  | ((repeat' split) <;> decide)
  | (constructor <;> first | (simp; done) | rfl | (with_unfolding_all rfl) | (simp; with_unfolding_all rfl))
  | (ca_flat; (try simp only [Bool.and_eq_true] at *); ca_flat;
     first | (left; first | assumption | ca_regs) | (right; first | assumption | ca_regs)))

/-- A memory call: its descriptor is pinned by a path fact; the clause's conjuncts are then closed field by field. -/
macro "ca_mem" : tactic => `(tactic| (split_ands; subst_vars; (try (unfold PeekRange at *; split_ands; subst_vars)); ca_dexp; and_intros <;> ca_close))

/-- Census diagnostics: log the call (or program head) of each remaining goal and the conjuncts left after the
memory-clause pipeline, then admit them. -/
elab "ca_report" : tactic => do
  for g in ← getGoals do
    let t ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    if t.getAppFn.isConstOf ``ExcArgsOK then
      let c := t.appArg!
      let head := if c.isAppOf ``Call.mem || c.isAppOf ``Call.exc then c.appArg!.getAppFn else c.getAppFn
      setGoals [g]
      try evalTactic (← `(tactic| (ca_red; split_ands; subst_vars; (try (unfold PeekRange at *; split_ands; subst_vars)); (try ca_dexp); (try and_intros); all_goals try ca_close)))
      catch _ => pure ()
      let left ← getGoals
      let mut parts : Array String := #[]
      for g' in left do
        let ty ← g'.withContext do ppExpr (← instantiateMVars (← g'.getType))
        let flat := (toString ty).replace "\n" " "
        parts := parts.push (if flat.length ≤ 260 then flat else (flat.take 120).toString ++ " … " ++ (flat.takeEnd 140).toString)
        g'.admit
      logWarning m!"ca_left call {head} :: {parts.toList}"
    else
      g.withContext do
        if isCA t then logWarning m!"ca_left prog {t.getAppArgs.back!.consumeMData.headBeta.getAppFn}"
        else logWarning m!"ca_left goal {(((toString (← ppExpr t)).replace "\n" " ").take 160).toString}"
      g.admit
  setGoals []

macro "ca_call" : tactic =>
  `(tactic| (intro s hG; ca_red; first
    | exact trivial
    | (split_ands; first
        | (refine Or.inl ?_; ca_target)
        | (refine Or.inr ⟨rfl, ?_⟩; first | assumption | (subst_vars; assumption))
        | (refine ⟨by decide, ?_⟩; ca_target)
        | (refine ⟨Or.inl ?_, ?_, rfl, ?_, rfl⟩
           · ca_target
           · ca_kind
           · ca_far)
        | (refine ⟨Or.inr (Or.inl ⟨rfl, el3VecTrap_of _ ‹_›⟩), ?_, rfl, ?_, rfl⟩
           · ca_kind
           · ca_far)
        | (refine ⟨?_, ?_, rfl, ?_, rfl⟩
           · subst_vars
             rcases lsoEl_ok s.regs (by assumption) with h | h
             · exact Or.inl h
             · exact Or.inr (Or.inr h)
           · ca_kind
           · ca_far)
        | ca_mem
        | (ca_flat; ca_dead))))

set_option hygiene false in
/-- Close a goal from the wrapper lemma's continuation hypothesis `h`, weakening the guard. -/
macro "ca_hyp" : tactic => `(tactic| first
  | (refine ca_mono _ ?_ (h _); intro r hr; simp_all)
  | (refine ca_mono _ ?_ h; intro r hr; simp_all))

macro "ca_wrap" : tactic =>
  `(tactic| repeat' (first | ca_hyp | ca_step | ca_call | (intro _)))

/-- Close a continuation goal `(k v).CallArgs Q G` from a local `∀ v, (k v).CallArgs Q True`. -/
elab "ca_kont" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  unless isCA tgt do throwError "not the expected goal"
  unless tgt.getAppArgs.back!.consumeMData.headBeta.getAppFn.isFVar do throwError "program head is not a local continuation"
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    unless (← whnfR d.type).isForall do continue
    let ok ← observing? do
      let gs ← g.apply (mkFVar d.fvarId)
      unless gs.isEmpty do throwError "ca_kont: side goals"
    if ok.isSome then return
  -- A guarded goal: weaken to the trivial guard first, then use a continuation hypothesis.
  let saved ← saveState
  try
    evalTactic (← `(tactic| refine ca_mono (G := fun _ => True) _ (fun _ _ => trivial) ?_))
    let g' ← getMainGoal
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      unless (← whnfR d.type).isForall do continue
      let ok ← observing? do
        let gs ← g'.apply (mkFVar d.fvarId)
        unless gs.isEmpty do throwError "ca_kont: side goals"
      if ok.isSome then
        replaceMainGoal []
        return
    throwError "none"
  catch _ =>
    saved.restore
  throwError "ca_kont: no continuation hypothesis applies"

/-- Unfold the program's head constant one step (for wrappers with no rule, e.g. non-exposed form bodies). -/
elab "ca_delta" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  unless isCA tgt do throwError "not the expected goal"
  let args := tgt.getAppArgs
  let p := args.back!.consumeMData.headBeta
  let some c := p.getAppFn.constName? | throwError "ca_delta: no constant head"
  if (← getEnv).isConstructor c then throwError "ca_delta: constructor head"
  match ← delta? p (· == c) with
  | some p' => replaceMainGoal [← g.replaceTargetDefEq (mkAppN tgt.getAppFn (args.pop.push p'.headBeta))]
  | none => evalTactic (← `(tactic| unfold $(mkIdent c)))

macro "ca_cases" : tactic =>
  `(tactic| (
    intro c hc _ _ _
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | ca_step | ca_call | ca_kont | (intro _) | split | contradiction | ca_delta)))

end IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

/-! ## Wrapper rules -/

namespace IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

section generic
variable {Q : ∀ {α : Type}, State → Call α → Prop}

public theorem ca_askHost {G : Regs → Prop} {k : Bool → Prog} (h : ∀ b, (k b).CallArgs Q G) :
    (askHost k).CallArgs Q G := by
  unfold askHost; (try dsimp only); ca_wrap

public theorem ca_askFullA64 {G : Regs → Prop} {k : Bool → Prog} (h : ∀ b, (k b).CallArgs Q G) :
    (askFullA64 k).CallArgs Q G := by
  unfold askFullA64; (try dsimp only); ca_wrap

public theorem ca_askEL0Mode {G : Regs → Prop} {k : Bool → Prog} (h : ∀ b, (k b).CallArgs Q G) :
    (VectorEnable.askEL0Mode k).CallArgs Q G := by
  unfold VectorEnable.askEL0Mode; (try dsimp only); ca_wrap

public theorem ca_queryMode (stream : Bool) {G : Regs → Prop} {k : Bool → Prog} (h : ∀ b, (k b).CallArgs Q G) :
    (VectorEnable.queryMode stream k).CallArgs Q G := by
  unfold VectorEnable.queryMode; (try dsimp only); ca_wrap

public theorem ca_askEnabled {G : Regs → Prop} {k : Bool → Prog} (h : ∀ b, (k b).CallArgs Q G) :
    (VectorEnable.askEnabled k).CallArgs Q G := by
  unfold VectorEnable.askEnabled; (try dsimp only); ca_wrap

public theorem ca_lengthSetup (stream : Bool) {G : Regs → Prop} {p : Prog} (h : p.CallArgs Q G) :
    (SimdLength.lengthSetup stream p).CallArgs Q G := by
  unfold SimdLength.lengthSetup; (try dsimp only); ca_wrap

end generic

public theorem ca_checkEL3 {G : Regs → Prop} {p : Prog} (h : p.CallArgs ExcArgsOK G) :
    (checkEL3 p).CallArgs ExcArgsOK G := by
  unfold checkEL3; (try dsimp only); ca_wrap

public theorem ca_checkCptr {G : Regs → Prop} {p : Prog} (h : p.CallArgs ExcArgsOK (fun _ => True)) :
    (checkCptr p).CallArgs ExcArgsOK G := by
  unfold checkCptr; (try dsimp only); ca_wrap

public theorem ca_checkFpen {G : Regs → Prop} {p : Prog} (h : p.CallArgs ExcArgsOK (fun _ => True)) :
    (checkFpen p).CallArgs ExcArgsOK G := by
  unfold checkFpen; (try dsimp only); ca_wrap

public theorem ca_streamingTrap {G : Regs → Prop} : streamingTrap.CallArgs ExcArgsOK G := by
  unfold streamingTrap; (try dsimp only); ca_wrap

public theorem ca_checkStreaming {G : Regs → Prop} {p : Prog} (h : p.CallArgs ExcArgsOK (fun _ => True)) :
    (checkStreaming p).CallArgs ExcArgsOK G := by
  unfold checkStreaming; (try dsimp only); ca_wrap

public theorem ca_checkAdvSimd {G : Regs → Prop} {p : Prog} (h : p.CallArgs ExcArgsOK (fun _ => True)) :
    (checkAdvSimd p).CallArgs ExcArgsOK G := by
  unfold checkAdvSimd; (try dsimp only); ca_wrap

/-! ### Scalar FP effect programs -/

public theorem ca_processException (except : FPExc) (fpcr : BitVec 64) {G : Regs → Prop} {k : Prog}
    (h : k.CallArgs ExcArgsOK (fun _ => True)) :
    (Forms.ScalarFP.processException except fpcr k).CallArgs ExcArgsOK G := by
  unfold Forms.ScalarFP.processException; (try dsimp only); ca_wrap

/-- An FP effect tree lowered onto continuations that meet the call condition meets it. -/
public theorem ca_lower {α : Type} (m : Forms.ScalarFP.Effects α) (k : α → Prog) {G : Regs → Prop}
    (tail : ∀ a, (k a).CallArgs ExcArgsOK (fun _ => True)) : (m.lower k).CallArgs ExcArgsOK G := by
  induction m generalizing G with
  | pure a => simp only [Forms.ScalarFP.Effects.lower]; exact ca_mono _ (fun _ _ => trivial) (tail a)
  | alternate next ih => simp only [Forms.ScalarFP.Effects.lower]; exact Prog.CallArgs.peek fun b => ih b
  | query control next ih =>
    cases control <;> simp only [Forms.ScalarFP.Effects.lower, Forms.ScalarFP.ControlQuery.lower]
    · exact ih false
    · exact Prog.CallArgs.peek fun b => ih b
    · exact ca_askFullA64 fun b => ih b
  | ufc next ih => simp only [Forms.ScalarFP.Effects.lower]; exact Prog.CallArgs.setRegs ih
  | tinyRound fpexc next ih =>
    cases fpexc <;> simp only [Forms.ScalarFP.Effects.lower, Bool.false_eq_true, ↓reduceIte]
    · exact ih
    · exact Prog.CallArgs.setRegs ih
  | bump site next ih => simp only [Forms.ScalarFP.Effects.lower]; exact Prog.CallArgs.bump ih
  | choose site generator h recorded next ih =>
    simp only [Forms.ScalarFP.Effects.lower]; exact Prog.CallArgs.choose fun a => ih a
  | fpException except fpcr next ih =>
    simp only [Forms.ScalarFP.Effects.lower]; exact ca_processException except fpcr ih
  | raise e => simp only [Forms.ScalarFP.Effects.lower]; exact Prog.CallArgs.raise

/-! ### Exclusive stores and lane loops -/

/-- The end-of-decode BTI check keeps the decode's path facts: past a BTI fault the path is dead (the branch-target
exception always errs). -/
public theorem ca_eod (bti : Bool) {G : Regs → Prop} {p : Prog} (h : p.CallArgs ExcArgsOK G) :
    (EodCases.eodW bti p).CallArgs ExcArgsOK G := by
  cases bti
  · exact h
  · unfold EodCases.eodW EodCases.bteCall
    simp only [ite_true]
    refine .test (.call (fun _ _ => trivial) fun v => Prog.CallArgs.mono ?_ h) (Prog.CallArgs.mono (fun _ hr => hr.1) h)
    rintro r ⟨s, t, -, hrun, -⟩
    exact (ca_dead_ae (e := .branchTargetException (pcBits s)) (ae_bte (pcBits s)) hrun).elim

/-- FMOV (general) register write, for every kind (the kind is a dependent `if`, so `split` cannot case it). -/
public theorem ca_fmovWriteF (k : Forms.ScalarFP.FmovGen.Kind) (d : BitVec 5) (v : BitVec k.fw) {G : Regs → Prop} :
    (Forms.ScalarFP.FmovGen.writeF k d v).CallArgs ExcArgsOK G := by
  cases k <;> (unfold Forms.ScalarFP.FmovGen.writeF; repeat' (first | ca_step | ca_delta | (intro _)))

public theorem ca_cu (site : Nat) (overlap bti : Bool) {G : Regs → Prop} {k : Bool → Prog}
    (h : ∀ b, (k b).CallArgs ExcArgsOK (fun _ => True)) :
    (LdstKit.ExclStoreCU.cuStep site overlap bti k).CallArgs ExcArgsOK G := by
  unfold LdstKit.ExclStoreCU.cuStep; (try dsimp only); ca_wrap

/-- The LS64 store gather (`st64Lower` steps: peeks only) keeps a feature guard, so the store call after it still
sees the decode's feature test (`FEAT_LS64`, `FEAT_LS64_V` or `FEAT_LS64_ACCDATA`). -/
public theorem ca_rangeLS64 (feat : Feature) (Rt : BitVec 5) (accum : BitVec 512) (next : BitVec 512 → Prog)
    {G : Regs → Prop} (hGI : ∀ r, G r → featureAt r feat = true)
    (finish : ∀ a, (next a).CallArgs ExcArgsOK (fun r => featureAt r feat = true)) :
    (RangeTransfer.program 8 (LdstKit.st64Lower Rt) accum next).CallArgs ExcArgsOK G :=
  ca_mono _ hGI (RangeTransfer.program_property (fun p => p.CallArgs ExcArgsOK (fun r => featureAt r feat = true))
    8 _ accum next
    (fun i a k hk => by
      unfold LdstKit.st64Lower LdstKit.BigEnd.bigEndProg
      exact .peek fun _ => .bump (.skip (.peek fun _ => ca_mono _ (fun _ hr => hr.1.1) (hk _))))
    finish)

/-- `programFrom` form of `ca_rangeLS64` (ST64BV0 gathers lanes 1..7 after a seeded lane 0). -/
public theorem ca_rangeFromLS64 (feat : Feature) (Rt : BitVec 5) (start n : Nat) (accum : BitVec 512)
    (next : BitVec 512 → Prog) {G : Regs → Prop} (hGI : ∀ r, G r → featureAt r feat = true)
    (finish : ∀ a, (next a).CallArgs ExcArgsOK (fun r => featureAt r feat = true)) :
    (RangeTransfer.programFrom start n (LdstKit.st64Lower Rt) accum next).CallArgs ExcArgsOK G := by
  refine ca_mono _ hGI ?_
  induction n generalizing start accum with
  | zero => exact finish accum
  | succ n ih =>
    unfold RangeTransfer.programFrom LdstKit.st64Lower LdstKit.BigEnd.bigEndProg
    exact .peek fun _ => .bump (.skip (.peek fun _ => ca_mono _ (fun _ hr => hr.1.1) (ih _ _)))

public theorem ca_range {α : Type} (count : Nat) (step : Nat → α → (α → Prog) → Prog) (accum : α)
    (next : α → Prog) {G : Regs → Prop}
    (each : ∀ i a k, (∀ v, (k v).CallArgs ExcArgsOK (fun _ => True)) →
      (step i a k).CallArgs ExcArgsOK (fun _ => True))
    (finish : ∀ a, (next a).CallArgs ExcArgsOK (fun _ => True)) :
    (RangeTransfer.program count step accum next).CallArgs ExcArgsOK G :=
  ca_mono _ (fun _ _ => trivial)
    (RangeTransfer.program_property (fun p => p.CallArgs ExcArgsOK (fun _ => True)) count step accum next each finish)

/-! ### Programs without checked exception calls -/

/-- The call kinds whose arguments `ExcArgsOK` constrains. -/
public def CheckedKinds : List CallKind :=
  [.systemAccessTrap, .fpAccessTrap, .takeException, .alignmentAbort,
   .read, .readP, .write, .writeP, .writePO, .atomic, .atomicRCW, .tagRead, .tagWrite, .load64B, .store64B,
   .store64BRet, .setExclusive, .exclusivePass, .gcsPush, .gcsPop, .debug, .failDsbTransaction, .profile, .query,
   .sys]

/-- A program whose call kinds avoid the checked ones meets the call condition: every other call is `True`. -/
public theorem ca_of_calls {cs : List CallKind} (hcs : ∀ k ∈ cs, k ∉ CheckedKinds) {p : Prog} (h : p.Calls cs) :
    ∀ {G : Regs → Prop}, p.CallArgs ExcArgsOK G := by
  induction h with
  | done => intro _; exact .done
  | setRegs _ ih => intro _; exact .setRegs ih
  | bump _ ih => intro _; exact .bump ih
  | skip _ ih => intro _; exact .skip ih
  | peek _ ih => intro _; exact .peek fun v => ih v
  | choose _ ih => intro _; exact .choose fun v => ih v
  | test _ _ iht ihe => intro _; exact .test iht ihe
  | @call α c k hk _ ih =>
    intro G
    refine .call (fun s _ => ?_) (fun v => ih v)
    have hn := hcs _ (hk s)
    generalize c s = call at hn ⊢
    cases call with
    | exc e => cases e <;> first | exact trivial | simp_all [Call.kind, Exc.kind, CheckedKinds]
    | mem mc => cases mc <;> simp_all [Call.kind, Mem.Call.kind, CheckedKinds]
    | profile op => cases op <;> first | exact trivial | simp_all [Call.kind, CheckedKinds]
    | debug op => simp_all [Call.kind, CheckedKinds]
    | failDsbTransaction => simp_all [Call.kind, CheckedKinds]
    | query q => simp_all [Call.kind, CheckedKinds]
    | sys op => cases op <;> first | exact trivial | simp_all [Call.kind, CheckedKinds]
    | _ => exact trivial
  | raise => intro _; exact .raise

end IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
