/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import ArmFull
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Pair
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Devices
public import IsaWitness.ModelIface.Step.Shims

/-! Paired nondeterministic choices and security queries. -/


variable [IsaWitness.ModelIface.Step.StepFacts]
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure

private theorem checkedUnknownBit (label : ChoiceLabel) :
    Checked (PreSail.undefined_bit_at label () : SailM _) :=
  pairedChooseAt .bit label

public theorem checkedUnknownBool (label : ChoiceLabel) :
    Checked (PreSail.undefined_bool_at label () : SailM _) :=
  pairedChooseAt .bool label

private theorem checkedUnknownInt (label : ChoiceLabel) :
    Checked (PreSail.undefined_int_at label () : SailM _) :=
  pairedChooseAt .int label

private theorem checkedUnknownNat (label : ChoiceLabel) :
    Checked (PreSail.undefined_nat_at label () : SailM _) :=
  pairedChooseAt .nat label

public theorem checkedUnknownVector (label : ChoiceLabel) (n : Nat) :
    Checked (PreSail.undefined_bitvector_at label n : SailM _) :=
  pairedChooseAt (.bitvector n) label

public theorem checkedPick {α : Type} (label : ChoiceLabel) (choices : List α) :
    Checked (PreSail.internal_pick_at label choices : SailM α) := by
  cases choices with
  | nil => exact checkedThrow .Unreachable
  | cons value rest =>
    exact checkedBind (pairedChooseAt (.fin rest.length) label) (fun _ => pairedPure _)

public section
macro "walk_oracle_step" : tactic => `(tactic| repeat'
  first
  | exact pairedPure _
  | exact checkedUnknownBit _
  | exact checkedUnknownBool _
  | exact checkedUnknownInt _
  | exact checkedUnknownNat _
  | exact checkedUnknownVector _ _
  | exact pairedOccLabel _
  | exact checkedPick _ _
  | ev_known_i C6WalkOracleLeaf
  | (ev_head Bind.bind; refine checkedBind ?_ (fun _ => ?_))
  | ev_casesOn
  | ev_cases
  | ev_beta
  | ev_jp
  | (split <;> try subst_vars)
  | ev_unfold_head)

@[expose] public section
#scoped_call_slice ArmFull.Functions.NoFault__1
  using Checked as C6WalkOracleLeaf reusing []
  inlining [PreSail.undefined_bit_at, PreSail.undefined_bool_at,
    PreSail.undefined_int_at, PreSail.undefined_nat_at,
    PreSail.undefined_bitvector_at]
  take 19 by walk_oracle_step

#scoped_call_slice ArmFull.Functions.undefined_AddressDescriptor
  using Checked as C6WalkOracleLeaf reusing []
  inlining []
  take 30 by walk_oracle_step

#scoped_call_slice ArmFull.Functions.undefined_S1TTWParams
  using Checked as C6WalkOracleLeaf reusing []
  inlining []
  take 25 by walk_oracle_step
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 350000

/-- Retain exactly the PSTATE fields constrained by UserContentRegsEq. -/
@[expose] public def publicPstate (p : ProcState) : ProcState :=
  { p with N := 0#1, Z := 0#1, C := 0#1, V := 0#1, TCO := 0#1, DIT := 0#1, SSBS := 0#1 }

private theorem checkedPublicPstate : Checked
    (do let p ← ArmFull.readReg Register.PSTATE; pure (publicPstate p) : SailM ProcState) :=
  pairedPublicStep (result := fun r => publicPstate r.PSTATE) (step := id) (fun _ => rfl)
    (fun h => ⟨(congrArg (fun r : Regs => publicPstate r.PSTATE) h).symm, h⟩)

public theorem checkedPstateBind {α : Type} {next : ProcState → SailM α}
    (dependence : ∀ p, next (publicPstate p) = next p)
    (finish : ∀ p, Checked (next p)) :
    Checked ((ArmFull.readReg Register.PSTATE : SailM ProcState) >>= next) := by
  have eq : ((do let p ← ArmFull.readReg Register.PSTATE; pure (publicPstate p) : SailM ProcState)
             >>= next)
      = (ArmFull.readReg Register.PSTATE >>= next) := by
    rw [bind_assoc]
    exact congrArg (fun k => ArmFull.readReg Register.PSTATE >>= k) (funext (fun p => by
      rw [pure_bind]
      exact dependence p))
  rw [← eq]
  exact checkedBind checkedPublicPstate finish

public theorem checkedPstateBindE {ε α : Type} {next : ProcState → SailME ε α}
    (dependence : ∀ p, next (publicPstate p) = next p)
    (finish : ∀ p, CheckedE (next p)) :
    CheckedE ((liftM (ArmFull.readReg Register.PSTATE : SailM ProcState) : SailME ε ProcState) >>=
              next) :=
      by
  have project : CheckedE (liftM
      (do let p ← ArmFull.readReg Register.PSTATE; pure (publicPstate p) : SailM ProcState) : SailME
        ε ProcState) :=
    checkedLiftE checkedPublicPstate
  have eq : ((liftM (do let p ← ArmFull.readReg Register.PSTATE; pure (publicPstate p) : SailM
                     ProcState) :
      SailME ε ProcState) >>= next) =
      ((liftM (ArmFull.readReg Register.PSTATE : SailM ProcState) : SailME ε ProcState) >>= next) :=
        by
    funext s
    simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, liftM,
      monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, EStateM.bind,
          Pure.pure, EStateM.pure]
    change next (publicPstate s.regs.PSTATE) s = next s.regs.PSTATE s
    rw [dependence]
  rw [← eq]
  exact checkedBindE project finish
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Kit.Closure
set_option autoImplicit false

public theorem checkedMap {α β : Type} (f : α → β) {m : SailM α} (h : Checked m) :
    Checked (f <$> m) := by
  have eq : f <$> m = (m >>= fun a => pure (f a)) := by
    funext s
    simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind]
    cases m s <;> rfl
  rw [eq]
  exact checkedBind h (fun a => pairedPure (f a))

public theorem checkedMapE {ε α β : Type} (f : α → β) {m : SailME ε α} (h : CheckedE m) :
    CheckedE (f <$> m) := by
  change Checked (ExceptT.run (f <$> m : SailME ε β))
  have eq : ExceptT.run (f <$> m : SailME ε β) =
      (ExceptT.run m >>= fun result : Except (Sail.Error exception ⊕ ε) α =>
        pure (result.map f)) := by
    simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk]
    congr 1
    funext result
    cases result <;> rfl
  rw [eq]
  exact checkedBind h (fun a => pairedPure (a.map f))

public theorem checkedEarly {ε α : Type} (e : ε) : CheckedE (SailME.throw e : SailME ε α) :=
  pairedPure (Except.error (.inr e : Sail.Error exception ⊕ ε))

public theorem checkedPureE {ε α : Type} (value : α) : CheckedE (pure value : SailME ε α) :=
  pairedPure (Except.ok value)

public theorem checkedChoose (p : Sail.Primitive) : Checked (PreSail.choose p : SailM _) :=
  noEventPair (answer := fun s => oracleChoiceSource.choose p s.choiceState)
    (after := fun s => { s with choiceState := oracleChoiceSource.nextState p s.choiceState })
    (fun _ => rfl) (fun _ => rfl) (fun _ _ h => ⟨congrArg (oracleChoiceSource.choose p) h.oracle,
      ⟨h.regs, congrArg (oracleChoiceSource.nextState p) h.oracle, h.occurrences⟩, fun _ same =>
        same⟩)

public theorem checkedBank64 (reg : Bank_BitVec_64)
    (tpidr : reg ≠ .TPIDR_EL0) (tpidr2 : reg ≠ .TPIDR2_EL0)
    (spsr1 : reg ≠ .SPSR_EL1) (spsr2 : reg ≠ .SPSR_EL2) :
    Checked (ArmFull.readReg (Regs.ref_BitVec_64 reg) : SailM (BitVec 64)) := by
  apply checkedRegRead
  intro a b h
  have get := congrArg (fun r : Regs => r.bank_BitVec_64 reg) h
  change a.bank_BitVec_64 reg = b.bank_BitVec_64 reg
  simpa only [userContentOf, Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1,
              Register.SPSR_EL2,
    Regs.ref_BitVec_64, RegMap.set, tpidr, tpidr2, spsr1, spsr2,
    Ne.symm tpidr, Ne.symm tpidr2, Ne.symm spsr1, Ne.symm spsr2, ite_false, dite_false]
        using get.symm

public theorem checkedScr : Checked (ArmFull.readReg Register.SCR : SailM (BitVec 32)) := by
  apply checkedRegRead
  intro a b h
  have e := congrArg Register.SCR.get h
  change Register.SCR.get b = Register.SCR.get a at e
  exact e.symm

public theorem checkedExceptCont {ε α β : Type} (next : α → SailME ε β)
    (result : Except (Sail.Error exception ⊕ ε) α) (h : ∀ a, CheckedE (next a)) :
    Checked (ExceptT.bindCont next result) := by
  cases result with
  | error e => exact pairedPure (Except.error e)
  | ok a => exact h a

public theorem checkedIte {α : Type} (test : Prop) [Decidable test] {yes no : SailM α}
    (hy : test → Checked yes) (hn : ¬test → Checked no) : Checked (if test then yes else no) := by
  split
  · exact hy ‹_›
  · exact hn ‹_›

public theorem checkedIteE {ε α : Type} (test : Prop) [Decidable test] {yes no : SailME ε α}
    (hy : test → CheckedE yes) (hn : ¬test → CheckedE no) : CheckedE (if test then yes else no) :=
      by
  split
  · exact hy ‹_›
  · exact hn ‹_›

public theorem checkedBank128 (reg : Bank_BitVec_128) :
    Checked (ArmFull.readReg (Regs.ref_BitVec_128 reg) : SailM (BitVec 128)) := by
  apply checkedRegRead
  intro a b h
  have e := congrArg (fun r : Regs => r.bank_BitVec_128 reg) h
  change b.bank_BitVec_128 reg = a.bank_BitVec_128 reg at e
  exact e.symm

public theorem checkedBankInt (reg : Bank_Int) :
    Checked (ArmFull.readReg (Regs.ref_Int reg) : SailM Int) := by
  apply checkedRegRead
  intro a b h
  have e := congrArg (fun r : Regs => r.bank_Int reg) h
  change b.bank_Int reg = a.bank_Int reg at e
  exact e.symm

public theorem checkedBankBool (reg : Bank_Bool) :
    Checked (ArmFull.readReg (Regs.ref_Bool reg) : SailM Bool) := by
  apply checkedRegRead
  intro a b h
  have e := congrArg (fun r : Regs => r.bank_Bool reg) h
  change b.bank_Bool reg = a.bank_Bool reg at e
  exact e.symm

public theorem checkedWriteInt (reg : Bank_Int) (x : Int) :
    Checked (ArmFull.writeReg (Regs.ref_Int reg) x : SailM Unit) := by
  apply checkedRegWrite
  intro a b h
  exact congrArg ((Regs.ref_Int reg).set x) h

public theorem checkedRange (label : ChoiceLabel) (low high : Int) :
    Checked (PreSail.undefined_range_at label low high : SailM Int) := by
  unfold PreSail.undefined_range_at
  split
  · exact checkedBind (pairedChooseAt (.fin (high - low).toNat) label) (fun _ => pairedPure _)
  · exact checkedThrow .Unreachable

public section
macro "walk_query_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | ev_known_i C6WalkQueryLeaf
  | ev_known_i C6WalkOracleLeaf
  | (ev_head ExceptT.bindCont; refine checkedExceptCont _ _ ?_)
  | (ev_head run Bind.bind; first
      | (refine checkedPstateBindE ?_ ?_; · intro p; rfl)
      | refine checkedBindE ?_ (fun _ => ?_))
  | (ev_head Bind.bind; first
      | (refine checkedPstateBind ?_ ?_; · intro p; rfl)
      | refine checkedBind ?_ (fun _ => ?_))
  | (ev_head ArmFull.SailME.run; refine checkedRunE ?_)
  | (ev_head run ArmFull.SailME.throw; exact checkedEarly _)
  | (ev_head run liftM; refine checkedLiftE ?_)
  | (ev_head Functor.map; refine checkedMap _ ?_)
  | (ev_head run Functor.map; refine checkedMapE _ ?_)
  | (ev_head ite; refine checkedIte _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head run ite; refine checkedIteE _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head dite; split)
  | (ev_head run dite; split)
  | exact checkedPureE _
  | exact pairedPure _
  | exact pairedOccLabel _
  | exact pairedChooseAt _ _
  | exact checkedChoose _
  | exact checkedPick _ _
  | exact checkedRange _ _ _
  | exact checkedAssert _ _
  | exact checkedThrow _
  | exact checkedScr
  | exact checkedBank128 _
  | exact checkedBankInt _
  | exact checkedBankBool _
  | exact checkedWriteInt _ _
  | exact checkedBank64 _ (by decide) (by decide) (by decide) (by decide)
  | (refine checkedRegRead _ ?_; intro a b h; exact (congrArg _ h).symm)
  | (split <;> try subst_vars)
  | ev_casesOn
  | ev_cases
  | ev_asrun
  | ev_unfold_head)

@[expose] public section

theorem C6WalkQueryLeaf.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    Checked (IsFeatureImplemented f) := checkedFeature f

#scoped_call_slice ArmFull.Functions.SecurityStateAtEL
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 19 by walk_query_step
end
end
