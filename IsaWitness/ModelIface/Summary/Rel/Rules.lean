module
public import IsaWitness.ModelIface.Summary.Kit.Monadic
@[expose] public section
/-!
# ModelIface Summary: relational rules (private)

The rule lemmas the recorded relational scripts cite, stated over F's `RespectsRel` and taken from
`L.rel` (proved in P). Loops and `ExceptT` forms come from the monadic kit through `relClosed`.
The relational walk needs no unary fact: `RelLaws.bind` has no `Respects` premise.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std
namespace IsaWitness.ModelIface.Summary.Rel
set_option autoImplicit false
open IsaWitness.ModelIface IsaWitness.ModelIface.Summary

variable (L : FLaws) (σ : FnSummary)
include L

/-- `RespectsRel σ` is closed under the monad structure. -/
theorem relClosed : Closed (RespectsRel σ) :=
  ⟨fun m k hm hk => L.rel.bind σ m k hm hk, fun a => L.rel.pure σ a⟩

variable {σ}

theorem readRegRel {α : Type} (r : RegisterRef Regs α) (ls : List Loc) (hσ : σ.WF)
    (hr : RegReads r ls) (hm : maskOf ls &&& σ.rmask = maskOf ls) : RespectsRel σ (readReg r) :=
  L.rel.readReg σ r ls hσ hr hm

theorem writeRegRel {α : Type} (r : RegisterRef Regs α) (v : α) (ls : List Loc)
    (hc : RegSetCopy r ls) (ha : RegSetAgree r ls) : RespectsRel σ (writeReg r v) :=
  L.rel.writeReg σ r v ls hc ha

/-- Callee citation: the callee's relational summary, widened by one `LeB` decide. -/
theorem callRel {τ : FnSummary} {α : Type} (m : SailM α) (hτ : τ.WF) (hσ : σ.WF)
    (hm : RespectsRel τ m) (h : τ.LeB σ = true) : RespectsRel σ m := L.rel.leB τ σ hτ hσ h m hm

/-- The fuel-exhausted throw of the loop combinators. -/
theorem fuelOutRel {α : Type} : RespectsRel σ (ArmFull.loopFuelExhausted () : SailM α) := by
  unfold ArmFull.loopFuelExhausted; exact L.rel.throwErr σ _

/-! ## Rules in table form (named for the recorded scripts) -/

theorem pureRel {α : Type} (a : α) : RespectsRel σ (pure a : SailM α) := L.rel.pure σ a

theorem bindRel {α β : Type} (p : SailM α) (f : α → SailM β) (hp : RespectsRel σ p)
    (hf : ∀ a, RespectsRel σ (f a)) : RespectsRel σ (p >>= f) := L.rel.bind σ p f hp hf

theorem throwErrRel {α : Type} (e : Sail.Error ArmFull.exception) :
    RespectsRel σ (EStateM.throw e : SailM α) := L.rel.throwErr σ e

theorem armThrowRel {α : Type} (e : ArmFull.exception) :
    RespectsRel σ (ArmFull.sailThrow e : SailM α) := L.rel.throwErr σ _

theorem tryCatchRel {α : Type} (p : SailM α) (h : Sail.Error ArmFull.exception → SailM α)
    (hp : RespectsRel σ p) (hh : ∀ e, RespectsRel σ (h e)) :
    RespectsRel σ (EStateM.tryCatch p h) := L.rel.tryCatch σ p h hp hh

theorem sailTryCatchRel {α : Type} (p : SailM α) (h : ArmFull.exception → SailM α)
    (hp : RespectsRel σ p) (hh : ∀ u, RespectsRel σ (h u)) :
    RespectsRel σ (Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch p h : SailM α) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch
  refine tryCatchRel L _ _ hp (fun e => ?_)
  cases e with
  | User u => exact hh u
  | _ => exact throwErrRel L _

theorem armTryCatchRel {α : Type} (p : SailM α) (h : ArmFull.exception → SailM α)
    (hp : RespectsRel σ p) (hh : ∀ u, RespectsRel σ (h u)) :
    RespectsRel σ (ArmFull.sailTryCatch p h : SailM α) := by
  unfold ArmFull.sailTryCatch
  exact sailTryCatchRel L p h hp hh

theorem sailTryCatchERel {β α : Type} (p : ExceptT β SailM α)
    (h : ArmFull.exception → ExceptT β SailM α) (hp : RespectsRel σ p.run)
    (hh : ∀ u, RespectsRel σ (h u).run) :
    RespectsRel σ (Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatchE p h).run := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatchE
  refine tryCatchRel L _ _ hp (fun e => ?_)
  cases e with
  | User u => exact hh u
  | _ => exact throwErrRel L _

theorem runMERel {α : Type}
    (m : PreSailME ArmFull.Regs oracleChoiceSource ArmFull.exception α α)
    (hm : RespectsRel σ m.run) :
    RespectsRel σ (Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run m) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run
  refine bindRel L _ _ hm (fun r => ?_)
  rcases r with (e | e) | e
  · exact throwErrRel L _
  · exact pureRel L _
  · exact pureRel L _

theorem runSMERel {α : Type} (m : ArmFull.SailME α α) (hm : RespectsRel σ (ExceptT.run m)) :
    RespectsRel σ (ArmFull.SailME.run m) := by
  unfold ArmFull.SailME.run
  exact runMERel L m hm

theorem throwSMERel {ε α : Type} (e : ε) :
    RespectsRel σ (ExceptT.run (ArmFull.SailME.throw e : ArmFull.SailME ε α)) := by
  unfold ArmFull.SailME.throw Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw
  exact pureRel L _

theorem forMRel {β : Type} (l : List β) (f : β → SailM PUnit) (hf : ∀ b, RespectsRel σ (f b)) :
    RespectsRel σ (List.forM l f) := by
  induction l with
  | nil => exact pureRel L _
  | cons b rest ih => exact bindRel L _ _ (hf b) (fun _ => ih)

/-! ## Primitive rules (hypothesis-free: choices, memory and events are non-register state) -/

theorem logEventRel (e : Sail.ConcurrencyInterfaceV1.Event) :
    RespectsRel σ (PreSail.logEvent e : SailM Unit) := L.rel.logEvent σ e
theorem occLabelRel (n : Nat) : RespectsRel σ (occLabel n) := L.rel.occLabel σ n
theorem chooseAtRel (q : Sail.Primitive) (l : ChoiceLabel) :
    RespectsRel σ (PreSail.chooseAt q l : SailM q.reflect) := L.rel.chooseAt σ q l
theorem chooseRel (q : Sail.Primitive) :
    RespectsRel σ (PreSail.choose q : SailM q.reflect) := L.rel.choose σ q
theorem assertRel (p : Bool) (msg : String) : RespectsRel σ (assert p msg) := L.rel.assert σ p msg
theorem pickRel {α : Type} (l : ChoiceLabel) (xs : List α) :
    RespectsRel σ (PreSail.internal_pick_at l xs : SailM α) := L.rel.pickAt σ l xs
theorem rangeRel (l : ChoiceLabel) (lo hi : Int) :
    RespectsRel σ (PreSail.undefined_range_at l lo hi : SailM Int) := L.rel.rangeAt σ l lo hi
theorem realRel {R : Type} [SailReal R] (l : ChoiceLabel) :
    RespectsRel σ (undefined_real_at (R := R) l ()) := L.rel.realAt σ l
theorem sqrtRel {R : Type} [SailReal R] (x : R) : RespectsRel σ (sqrt_real x) := L.rel.sqrt σ x
theorem memReadRel {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    RespectsRel σ (PreSail.sail_mem_read req : SailM _) := L.rel.memRead σ req
theorem memWriteRel {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    RespectsRel σ (PreSail.sail_mem_write req : SailM _) := L.rel.memWrite σ req
theorem writeByteRel (a : Nat) (v : BitVec 8) :
    RespectsRel σ (PreSail.writeByte a v : SailM PUnit) := L.rel.writeByte σ a v
theorem writeBytesRel {n : Nat} (a : Nat) (v : BitVec (8 * n)) :
    RespectsRel σ (PreSail.writeBytes a v : SailM Bool) := L.rel.writeBytes σ a v
theorem throwRel {α : Type} (e : exception) : RespectsRel σ (sailThrow e : SailM α) :=
  L.rel.throw σ e

/-! ## Rows: today's per-handler Agreement form, from the bridge -/

omit L in
/-- Today's row form for scope `V`: agreement on `V` and on non-register state before gives the same
outcome, with agreement on `V` and on non-register state after. -/
def Row {α : Type} (V : List Loc) (m : SailM α) : Prop :=
  ∀ s s' : St, Agree V s.regs s'.regs → SameNonRegs s s' →
    match m s, m s' with
    | .ok a t, .ok b t' => a = b ∧ Agree V t.regs t'.regs ∧ SameNonRegs t t'
    | .error e t, .error e' t' => e = e' ∧ Agree V t.regs t'.regs ∧ SameNonRegs t t'
    | _, _ => False

/-- A row from the function's relational summary: one bridge application. -/
theorem row_of {α : Type} (m : SailM α) (V : List Loc) (hσ : σ.WF) (h : RespectsRel σ m)
    (hV : BitClosed V) (hr : maskOf σ.reads &&& maskOf V = maskOf σ.reads) : Row V m :=
  L.agreementBridge σ m V hσ h hV hr

/-! ## Scope side condition: `BitClosed` from one Bool check per scope -/

omit L in
/-- Every `Z[i]` / `V[i]` view in `V` has its twin in `V` (the only bit-sharing pair of
`Loc.bit`). -/
def twinOk (V : List Loc) : Bool :=
  V.all fun l => match l with
    | .z i => V.contains (.vlow i)
    | .vlow i => V.contains (.z i)
    | _ => true

omit L in
theorem overlaps_cases {l l' : Loc} (h : l.overlaps l' = true) :
    l' = l ∨ (∃ i, l = .z i ∧ l' = .vlow i) ∨ (∃ i, l = .vlow i ∧ l' = .z i) := by
  unfold Loc.overlaps at h
  split at h
  · exact Or.inr (Or.inl ⟨_, rfl, by simp_all⟩)
  · exact Or.inr (Or.inr ⟨_, rfl, by simp_all⟩)
  · exact Or.inl (by simp_all)

/-- `BitClosed V` from the twin check, through F's `BitOverlapsLaw`. One kernel `decide` per
scope. -/
theorem bitClosed_of_twinOk (V : List Loc) (h : twinOk V = true) : BitClosed V := by
  intro l hl l' hb
  have ho : l.overlaps l' = true := (L.bitOverlaps l l').mpr hb.symm
  have hl' := List.all_eq_true.mp h l hl
  rcases overlaps_cases ho with rfl | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  · exact hl
  · simpa using hl'
  · simpa using hl'

end IsaWitness.ModelIface.Summary.Rel
