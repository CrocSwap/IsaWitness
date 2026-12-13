module
public import IsaWitness.ModelIface.Core.Interface.Laws
public import ArmFull
@[expose] public section
/-!
# ModelIface G: frame rules (private)

The rule lemmas the recorded frame scripts cite, over F's `Respects`, derived from the laws `L :
FLaws` (the
`step` part, proved in P). The constructs the step laws do not name (ExceptT run forms, loops,
`Eq.ndrec`,
`natFix`, library wrappers) are derived here generically. Ported from the v9 SummaryAuto rules.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace IsaWitness.ModelIface.Summary
set_option autoImplicit false
set_option linter.unusedSectionVars false
open IsaWitness.Std IsaWitness.ModelIface

/-- A `Sail.Error` that a run within `τ` may end in. -/
def Admissible (τ : FnSummary) : Sail.Error ArmFull.exception → Prop
  | .User u => RaiseKind.of u ∈ τ.raises
  | _ => τ.mayFail = true

section Rules
variable (L : FLaws) {τ : FnSummary}
include L

/-- Callee citation: the callee's summary widened by one `LeB` decide. -/
theorem callR {σ : FnSummary} {α : Type} (m : SailM α) (hσ : σ.WF) (hτ : τ.WF) (hm : Respects σ m)
    (h : σ.LeB τ = true) : Respects τ m := L.step.leB σ τ hσ hτ h m hm

/-- A register write carried by its locations `ls` (per-register G-data `RegSetCopy`). -/
theorem writeRegR {α : Type} (r : RegisterRef Regs α) (x : α) (ls : List Loc) (hwf : τ.WF)
    (hset : RegSetCopy r ls) (hm : maskOf ls &&& τ.wmask = maskOf ls)
    (hel : τ.elChange = false → RegKeepsEL r) : Respects τ (writeReg r x) :=
  L.step.writeReg τ r x ls hwf hset hm hel

theorem pureG {α : Type} (a : α) : Respects τ (pure a : SailM α) := L.step.pure τ a

theorem bindG {α β : Type} (p : SailM α) (f : α → SailM β) (hp : Respects τ p) (hf : ∀ a,
    Respects τ (f a)) :
    Respects τ (p >>= f) := L.step.bind τ p f hp hf

theorem readRegG {α : Type} (r : RegisterRef ArmFull.Regs α) : Respects τ
    (readReg r : SailM α) := L.step.readReg τ r
theorem logEventG (e : Sail.ConcurrencyInterfaceV1.Event) :
    Respects τ (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : SailM Unit) := L.step.logEvent τ e
theorem occLabelG (n : Nat) : Respects τ (occLabel n : SailM ChoiceLabel) := L.step.occLabel τ n
theorem chooseAtG (q : Sail.Primitive) (l : ChoiceLabel) :
    Respects τ (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : SailM q.reflect) :=
        L.step.chooseAt τ q l
theorem chooseG (q : Sail.Primitive) (h : τ.choice = true) :
    Respects τ (Sail.ConcurrencyInterfaceV1.PreSail.choose q : SailM q.reflect) :=
        L.step.choose τ q h
theorem memReadG {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) (h : τ.mayFail = true) :
    Respects τ (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : SailM _) :=
        L.step.memRead τ req h
theorem writeByteG (a : Nat) (v : BitVec 8) (h : CallKind.write ∈ τ.calls) :
    Respects τ (Sail.ConcurrencyInterfaceV1.PreSail.writeByte a v : SailM PUnit) :=
        L.step.writeByte τ a v h
theorem throwUserG {α : Type} (e : ArmFull.exception) (h : RaiseKind.of e ∈ τ.raises) :
    Respects τ (EStateM.throw (.User e) : SailM α) := L.step.throwErr τ (.User e) h
theorem throwFailG {α : Type} (e : Sail.Error ArmFull.exception) (hu : ∀ u, e ≠ .User u)
    (h : τ.mayFail = true) :
    Respects τ (EStateM.throw e : SailM α) := by
      cases e <;> first | exact absurd rfl (hu _) | exact L.step.throwErr τ _ h
theorem throwAdmG {α : Type} (e : Sail.Error ArmFull.exception) (h : Admissible τ e) :
    Respects τ (EStateM.throw e : SailM α) := by
  cases e with
  | User u => exact throwUserG L u h
  | _ => exact throwFailG L _ (fun _ hx => by cases hx) h

theorem armThrowG {α : Type} (e : ArmFull.exception) (h : RaiseKind.of e ∈ τ.raises) :
    Respects τ (ArmFull.sailThrow e : SailM α) := throwUserG L e h

theorem tryCatchG {α : Type} (p : SailM α) (h : Sail.Error ArmFull.exception → SailM α)
    (hp : Respects τ p) (hh : ∀ e, Admissible τ e → Respects τ (h e)) :
    Respects τ (EStateM.tryCatch p h : SailM α) :=
  L.step.tryCatch τ p h hp (fun e he => hh e (by cases e <;> exact he))

theorem sailTryCatchG {α : Type} (p : SailM α) (h : ArmFull.exception → SailM α) (hp : Respects τ p)
    (hh : ∀ u, RaiseKind.of u ∈ τ.raises → Respects τ (h u)) :
    Respects τ (Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch p h : SailM α) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch
  refine tryCatchG L _ _ hp (fun e he => ?_)
  cases e with
  | User u => exact hh u he
  | _ => exact throwAdmG L _ he

theorem armTryCatchG {α : Type} (p : SailM α) (h : ArmFull.exception → SailM α) (hp : Respects τ p)
    (hh : ∀ u, RaiseKind.of u ∈ τ.raises → Respects τ (h u)) : Respects τ
        (ArmFull.sailTryCatch p h : SailM α) := by
  unfold ArmFull.sailTryCatch
  exact sailTryCatchG L p h hp hh

theorem natFixG {α : Sort _} {β : Type} (h : α → Nat)
    (F : (x : α) → ((y : α) → InvImage (· < ·) h y x → SailM β) → SailM β)
    (hF : ∀ x (rec : (y : α) → InvImage (· < ·) h y x → SailM β), (∀ y hy, Respects τ (rec y hy)) →
      Respects τ (F x rec)) (x : α) :
    Respects τ (WellFounded.Nat.fix (motive := fun _ => SailM β) h F x) := by
  suffices H : ∀ n x, h x < n → Respects τ (WellFounded.Nat.fix (motive :=
      fun _ => SailM β) h F x) from
    H _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    intro x hx
    rw [WellFounded.Nat.fix_eq]
    exact hF x _ (fun y hy => ih y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hx)))

theorem iteG {α : Type} (c : Prop) {inst : Decidable c} (p q : SailM α) (hp : Respects τ p)
    (hq : Respects τ q) :
    Respects τ (@ite _ c inst p q) := by
  split
  · exact hp
  · exact hq

theorem diteG {α : Type} (c : Prop) {inst : Decidable c} (p : c → SailM α) (q : ¬ c → SailM α)
    (hp : ∀ h, Respects τ (p h)) (hq : ∀ h, Respects τ (q h)) : Respects τ
        (@dite _ c inst p q) := by
  split
  · next h => exact hp h
  · next h => exact hq h

theorem mapG {α β : Type} (f : α → β) (p : SailM α) (hp : Respects τ p) : Respects τ (f <$> p) := by
  have : (f <$> p) = (p >>= fun a => pure (f a)) := rfl
  rw [this]
  exact bindG L _ _ hp (fun _ => pureG L _)

theorem ndrecG {γ β : Type} {a b : γ} (m : SailM β) (h : b = a) (hm : Respects τ m) :
    Respects τ (@Eq.ndrec_symm γ a (fun _ => SailM β) m b h) := by
  subst h; exact hm

/-! ### ExceptT (early-return blocks), stated on `ExceptT.run` -/

theorem bindE {ε α β : Type} (x : ExceptT ε SailM α) (f : α → ExceptT ε SailM β)
    (hx : Respects τ x.run)
    (hf : ∀ a, Respects τ (f a).run) : Respects τ (x >>= f).run := by
  show Respects τ (x.run >>= ExceptT.bindCont f)
  refine bindG L _ _ hx (fun r => ?_)
  cases r with
  | error e => exact pureG L _
  | ok a => exact hf a

theorem pureE {ε α : Type} (a : α) : Respects τ (pure a : ExceptT ε SailM α).run := pureG L _
theorem throwE {ε α : Type} (e : ε) : Respects τ (throw e : ExceptT ε SailM α).run := pureG L _
theorem liftE {ε α : Type} (m : SailM α) (hm : Respects τ m) : Respects τ
    (ExceptT.lift m : ExceptT ε SailM α).run :=
  mapG L _ _ hm
theorem monadLiftE {ε α : Type} (m : SailM α) (hm : Respects τ m) :
    Respects τ (monadLift m : ExceptT ε SailM α).run := mapG L _ _ hm

theorem iteE {ε α : Type} (c : Prop) {inst : Decidable c} (p q : ExceptT ε SailM α)
    (hp : Respects τ p.run)
    (hq : Respects τ q.run) : Respects τ (@ite _ c inst p q).run := by
  split
  · exact hp
  · exact hq

theorem diteE {ε α : Type} (c : Prop) {inst : Decidable c} (p : c → ExceptT ε SailM α) (q : ¬ c →
    ExceptT ε SailM α)
    (hp : ∀ h, Respects τ (p h).run) (hq : ∀ h, Respects τ (q h).run) : Respects τ
        (@dite _ c inst p q).run := by
  split
  · next h => exact hp h
  · next h => exact hq h

theorem mapE {ε α β : Type} (f : α → β) (x : ExceptT ε SailM α) (hx : Respects τ x.run) :
    Respects τ (f <$> x).run := by
  show Respects τ (ExceptT.map f x).run
  simp only [ExceptT.map, ExceptT.run_mk]
  refine bindG L _ _ hx (fun r => ?_)
  cases r <;> exact pureG L _

/-- v1-conservative: an early-return block rethrows whatever it caught, so the target allows
everything. -/
theorem runME {α : Type} (m : PreSailME ArmFull.Regs oracleChoiceSource ArmFull.exception α α)
    (hm : Respects τ m.run) (hr : ∀ k : RaiseKind, k ∈ τ.raises) (hf : τ.mayFail = true) :
    Respects τ (Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run m) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run
  refine bindG L _ _ hm (fun r => ?_)
  rcases r with (e | e) | e
  · exact throwAdmG L _ (by cases e <;> first | exact hr _ | exact hf)
  · exact pureG L _
  · exact pureG L _

theorem runSME {α : Type} (m : ArmFull.SailME α α) (hm : Respects τ (ExceptT.run m))
    (hr : ∀ k : RaiseKind, k ∈ τ.raises) (hf : τ.mayFail = true) : Respects τ
        (ArmFull.SailME.run m) := by
  unfold ArmFull.SailME.run
  exact runME L m hm hr hf

theorem throwSME {ε α : Type} (e : ε) : Respects τ (ExceptT.run
    (ArmFull.SailME.throw e : ArmFull.SailME ε α)) := by
  unfold ArmFull.SailME.throw Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw
  exact pureG L _

theorem sailTryCatchE {β α : Type} (p : ExceptT β SailM α) (h : ArmFull.exception →
    ExceptT β SailM α)
    (hp : Respects τ p.run) (hh : ∀ u, RaiseKind.of u ∈ τ.raises → Respects τ (h u).run) :
    Respects τ (Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatchE p h).run := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatchE
  refine tryCatchG L _ _ hp (fun e he => ?_)
  cases e with
  | User u => exact hh u he
  | _ => exact throwAdmG L _ he

/-! ### Library functions -/

theorem assertG (b : Bool) (msg : String) (hf : τ.mayFail = true) :
    Respects τ (Sail.ConcurrencyInterfaceV1.PreSail.assert b msg : SailM Unit) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.assert
  cases b
  · exact throwFailG L _ (fun _ h => by cases h) hf
  · exact pureG L _

theorem pickG {α : Type} (l : ChoiceLabel) (xs : List α) (hf : τ.mayFail = true) :
    Respects τ (Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at l xs : SailM α) := by
  cases xs with
  | nil => exact throwFailG L _ (fun _ h => by cases h) hf
  | cons a rest =>
    show Respects τ (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt
        (.fin rest.length) l >>= fun idx =>
      pure ((a :: rest).get idx))
    exact bindG L _ _ (chooseAtG L _ _) (fun _ => pureG L _)

theorem rangeG (l : ChoiceLabel) (lo hi : Int) (hf : τ.mayFail = true) :
    Respects τ (Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at l lo hi : SailM Int) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at
  refine iteG L _ _ _ ?_ (throwFailG L _ (fun _ h => by cases h) hf)
  exact bindG L _ _ (chooseAtG L _ _) (fun _ => pureG L _)

theorem forMG {β : Type} (l : List β) (f : β → SailM PUnit) (hf : ∀ b, Respects τ (f b)) :
    Respects τ (List.forM l f) := by
  induction l with
  | nil => exact pureG L _
  | cons b bs ih => exact bindG L _ _ (hf b) (fun _ => ih)

theorem writeBytesG (n a : Nat) (v : BitVec (8 * n)) (hw : CallKind.write ∈ τ.calls) :
    Respects τ (Sail.ConcurrencyInterfaceV1.PreSail.writeBytes a v : SailM Bool) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.writeBytes
  exact bindG L _ _ (forMG L _ _ (fun _ => writeByteG L _ _ hw)) (fun _ => pureG L _)

theorem memWriteG {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak)
        (hw : CallKind.write ∈ τ.calls) :
    Respects τ (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_write req : SailM _) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_write
  refine bindG L _ _ (logEventG L _) (fun _ => ?_)
  dsimp only
  split
  · exact bindG L _ _ (writeBytesG L _ _ _ hw) (fun _ => pureG L _)
  · exact bindG L _ _ (pureG L _) (fun _ => pureG L _)

/-! ### Loops -/

theorem forInListG {σ β : Type} (l : List σ) (b : β) (f : σ → β → SailM (ForInStep β))
    (hf : ∀ a b, Respects τ (f a b)) : Respects τ (forIn l b f) := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact pureG L _
  | cons a rest ih =>
    rw [List.forIn_cons]
    refine bindG L _ _ (hf a b) (fun r => ?_)
    cases r with
    | done b' => exact pureG L _
    | yield b' => exact ih b'

theorem forInListE {ε σ β : Type} (l : List σ) (b : β) (f : σ → β → ExceptT ε SailM (ForInStep β))
    (hf : ∀ a b, Respects τ (f a b).run) : Respects τ (forIn l b f).run := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact pureE L _
  | cons a rest ih =>
    rw [List.forIn_cons]
    refine bindE L _ _ (hf a b) (fun r => ?_)
    cases r with
    | done b' => exact pureE L _
    | yield b' => exact ih b'

theorem intLoopG {β : Type} (range : IntRange) (f : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hf : ∀ i h b, Respects τ (f i h b)) (b : β) (i : Int) (hs :
        (i - range.start) % range.step = 0) :
    Respects τ (IntRange.forIn'.loop range f b i hs) := by
  induction b, i, hs using IntRange.forIn'.loop.induct range with
  | case1 b i hs hmem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true hmem)]
    refine bindG L _ _ (hf _ _ _) (fun r => ?_)
    cases r with
    | done b' => exact pureG L _
    | yield b' => exact ih b'
  | case2 b i hs hmem =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false hmem)]; exact pureG L _

theorem intLoopE {ε β : Type} (range : IntRange) (f : (i : Int) → i ∈ range → β → ExceptT ε SailM
    (ForInStep β))
    (hf : ∀ i h b, Respects τ (f i h b).run) (b : β) (i : Int) (hs :
        (i - range.start) % range.step = 0) :
    Respects τ (IntRange.forIn'.loop range f b i hs).run := by
  induction b, i, hs using IntRange.forIn'.loop.induct range with
  | case1 b i hs hmem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true hmem)]
    refine bindE L _ _ (hf _ _ _) (fun r => ?_)
    cases r with
    | done b' => exact pureE L _
    | yield b' => exact ih b'
  | case2 b i hs hmem =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false hmem)]; exact pureE L _

theorem forInIntG {β : Type} (r : IntRange) (b : β) (f : Int → β → SailM (ForInStep β))
    (hf : ∀ a b, Respects τ (f a b)) : Respects τ (forIn r b f) := by
  show Respects τ (IntRange.forIn' r b (fun a _ c => f a c))
  unfold IntRange.forIn'
  exact intLoopG L _ _ (fun i _ c => hf i c) _ _ _

theorem forInIntE {ε β : Type} (r : IntRange) (b : β) (f : Int → β → ExceptT ε SailM (ForInStep β))
    (hf : ∀ a b, Respects τ (f a b).run) : Respects τ (forIn r b f).run := by
  show Respects τ (IntRange.forIn' r b (fun a _ c => f a c)).run
  unfold IntRange.forIn'
  exact intLoopE L _ _ (fun i _ c => hf i c) _ _ _

theorem realG {R : Type} [SailReal R] (l : ChoiceLabel) : Respects τ (ArmFull.undefined_real_at
    (R := R) l () : SailM R) := by
  unfold ArmFull.undefined_real_at Sail.ConcurrencyInterfaceV1.PreSail.undefined_int_at
    Sail.ConcurrencyInterfaceV1.PreSail.undefined_nat_at
  exact bindG L _ _ (chooseAtG L _ _) (fun _ => bindG L _ _ (chooseAtG L _ _) (fun _ => pureG L _))

theorem sqrtG {R : Type} [SailReal R] (x : R) (hf : τ.mayFail = true) : Respects τ
    (ArmFull.sqrt_real x : SailM R) := by
  unfold ArmFull.sqrt_real
  split
  · exact pureG L _
  · exact throwFailG L _ (fun _ h => by cases h) hf

theorem fuelOutG {α : Type} (hf : τ.mayFail = true) : Respects τ (ArmFull.loopFuelExhausted
    () : SailM α) := by
  unfold ArmFull.loopFuelExhausted; exact throwFailG L _ (fun _ h => by cases h) hf

theorem untilG {α : Type} (fuel : Nat) (cond : α → SailM Bool) (init : α) (f : α → SailM α)
    (hc : ∀ a, Respects τ (cond a)) (hf : ∀ a, Respects τ (f a)) (hm : τ.mayFail = true) :
    Respects τ (ArmFull.sailUntilFuelM fuel cond init f) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact fuelOutG L hm
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact bindG L _ _ (hf _) (fun x => bindG L _ _ (hc x) (fun _ => iteG L _ _ _ (pureG L _)
        (ih _)))

theorem untilE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε SailM Bool) (init : α) (f : α →
    ExceptT ε SailM α)
    (hc : ∀ a, Respects τ (cond a).run) (hf : ∀ a, Respects τ (f a).run) (hm : τ.mayFail = true) :
    Respects τ (ArmFull.sailUntilFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact monadLiftE L _ (fuelOutG L hm)
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact bindE L _ _ (hf _) (fun x => bindE L _ _ (hc x) (fun _ => iteE L _ _ _ (pureE L _)
        (ih _)))

theorem whileG {α : Type} (fuel : Nat) (cond : α → SailM Bool) (init : α) (f : α → SailM α)
    (hc : ∀ a, Respects τ (cond a)) (hf : ∀ a, Respects τ (f a)) (hm : τ.mayFail = true) :
    Respects τ (ArmFull.sailWhileFuelM fuel cond init f) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact fuelOutG L hm
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact bindG L _ _ (hc _) (fun _ => iteG L _ _ _ (bindG L _ _ (hf _) (fun y => ih y))
        (pureG L _))

theorem whileE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε SailM Bool) (init : α) (f : α →
    ExceptT ε SailM α)
    (hc : ∀ a, Respects τ (cond a).run) (hf : ∀ a, Respects τ (f a).run) (hm : τ.mayFail = true) :
    Respects τ (ArmFull.sailWhileFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact monadLiftE L _ (fuelOutG L hm)
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact bindE L _ _ (hc _) (fun _ => iteE L _ _ _ (bindE L _ _ (hf _) (fun y => ih y))
        (pureE L _))

end Rules

/-! ## Whole-register copy equations (the `RegSetCopy` bodies that are not `rfl`) -/

/-- A GPR write is its own copy: copying GPR `i` from the written file into the old one gives the
written
file. This is the frame equation `writeRegG` needs for `Regs.ref_gpr` (not `rfl`: it reads through
`Vector.set`/`getElem`). -/
theorem gpr_copy_set (i : Nat) (h : i < 31) (x : BitVec 64) (rs : ArmFull.Regs) :
    (ArmFull.Regs.ref_gpr i h).set x rs =
      (Loc.gpr ⟨i, h⟩).copy ((ArmFull.Regs.ref_gpr i h).set x rs) rs := by
  simp only [Loc.copy, ArmFull.Regs.ref_gpr, Fin.getElem_fin, Vector.getElem_set_self]

/-- A whole `PSTATE` write is the copy of its 29 locations (NZCV and the 28 other fields cover
`ProcState`), in
the order `regLocs` lists them. -/
theorem pstate_copy_set (w : ArmFull.ProcState) (rs : ArmFull.Regs) :
    ArmFull.Register.PSTATE.set w rs =
      ([.nzcv, .pstate .D, .pstate .A, .pstate .I, .pstate .F, .pstate .EXLOCK, .pstate .PAN,
          .pstate .UAO, .pstate .DIT,
         .pstate .TCO, .pstate .PM, .pstate .PPEND, .pstate .BTYPE, .pstate .ZA, .pstate .SM,
             .pstate .ALLINT, .pstate .SS,
         .pstate .IL, .pstate .EL, .pstate .nRW, .pstate .SP, .pstate .Q, .pstate .GE,
             .pstate .SSBS, .pstate .IT, .pstate .J,
         .pstate .T, .pstate .E, .pstate .M] : List Loc).foldr
        (fun l acc => l.copy (ArmFull.Register.PSTATE.set w rs) acc) rs := by
  simp only [List.foldr, Loc.copy, ArmFull.Register.PSTATE, PField.set, PField.get]

/-! Whole-vector writes of `_P` / `_Z`: the copy of every lane. -/

theorem vecFoldr_get {α : Type} {n : Nat} (v w : Vector α n) (L : List (Fin n)) (j : Fin n) :
    (L.foldr (fun i acc => acc.set i v[i]) w)[j] = if j ∈ L then v[j] else w[j] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr, Fin.getElem_fin, Vector.getElem_set, List.mem_cons] at ih ⊢
    by_cases h : a = j
    · subst h; simp
    · have h' : (a : Nat) ≠ j := fun e => h (Fin.ext e)
      simp [h', ih, Ne.symm h]

theorem vecFoldr_all {α : Type} {n : Nat} (v w : Vector α n) :
    (List.finRange n).foldr (fun i acc => acc.set i v[i]) w = v := by
  apply Vector.ext; intro j hj
  have := vecFoldr_get v w (List.finRange n) ⟨j, hj⟩
  simpa [List.mem_finRange] using this

theorem copyP_foldr (src rs : ArmFull.Regs) (L : List (Fin 16)) :
    (L.map Loc.p).foldr (fun l acc => l.copy src acc) rs =
      { rs with _P := L.foldr (fun (i : Fin 16) acc => acc.set i src._P[i]) rs._P } := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.map_cons, List.foldr_cons, ih]; rfl

theorem copyZ_foldr (src rs : ArmFull.Regs) (L : List (Fin 32)) :
    (L.map Loc.z).foldr (fun l acc => l.copy src acc) rs =
      { rs with _Z := L.foldr (fun (i : Fin 32) acc => acc.set i src._Z[i]) rs._Z } := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.map_cons, List.foldr_cons, ih]; rfl

theorem p_copy_set (v : Vector (BitVec 256) 16) (rs : ArmFull.Regs) :
    ArmFull.Register._P.set v rs =
      [Loc.p 0, Loc.p 1, Loc.p 2, Loc.p 3, Loc.p 4, Loc.p 5, Loc.p 6, Loc.p 7, Loc.p 8, Loc.p 9,
          Loc.p 10, Loc.p 11, Loc.p 12, Loc.p 13, Loc.p 14, Loc.p 15].foldr (fun l acc => l.copy
              (ArmFull.Register._P.set v rs) acc) rs := by
  rw [show [Loc.p 0, Loc.p 1, Loc.p 2, Loc.p 3, Loc.p 4, Loc.p 5, Loc.p 6, Loc.p 7, Loc.p 8,
      Loc.p 9, Loc.p 10, Loc.p 11, Loc.p 12, Loc.p 13, Loc.p 14, Loc.p 15] =
          (List.finRange 16).map Loc.p from by decide, copyP_foldr]
  simp only [ArmFull.Register._P, vecFoldr_all]

theorem z_copy_set (v : Vector (BitVec 2048) 32) (rs : ArmFull.Regs) :
    ArmFull.Register._Z.set v rs =
      [Loc.z 0, Loc.z 1, Loc.z 2, Loc.z 3, Loc.z 4, Loc.z 5, Loc.z 6, Loc.z 7, Loc.z 8, Loc.z 9,
          Loc.z 10, Loc.z 11, Loc.z 12, Loc.z 13, Loc.z 14, Loc.z 15, Loc.z 16, Loc.z 17,
              Loc.z 18, Loc.z 19, Loc.z 20, Loc.z 21, Loc.z 22, Loc.z 23, Loc.z 24, Loc.z 25,
                  Loc.z 26, Loc.z 27, Loc.z 28, Loc.z 29, Loc.z 30, Loc.z 31].foldr
                      (fun l acc => l.copy (ArmFull.Register._Z.set v rs) acc) rs := by
  rw [show [Loc.z 0, Loc.z 1, Loc.z 2, Loc.z 3, Loc.z 4, Loc.z 5, Loc.z 6, Loc.z 7, Loc.z 8,
      Loc.z 9, Loc.z 10, Loc.z 11, Loc.z 12, Loc.z 13, Loc.z 14, Loc.z 15, Loc.z 16, Loc.z 17,
          Loc.z 18, Loc.z 19, Loc.z 20, Loc.z 21, Loc.z 22, Loc.z 23, Loc.z 24, Loc.z 25,
              Loc.z 26, Loc.z 27, Loc.z 28, Loc.z 29, Loc.z 30, Loc.z 31] =
                  (List.finRange 32).map Loc.z from by decide, copyZ_foldr]
  simp only [ArmFull.Register._Z, vecFoldr_all]


end IsaWitness.ModelIface.Summary
