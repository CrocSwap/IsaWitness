/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull
@[expose] public section
/-!
# ModelIface GicMono: `__GIC_Pending` monotonicity rules (O16)

Proves `GicPendingMono m`: every run of `m` either clears `__GIC_Pending` to `none` or leaves it
unchanged (`__GIC_Pending (resSt (m s)) ∈ {none, __GIC_Pending s}`). Replays the recorded
`inputs/modeliface_g/frame.tsv` scripts with zero `FnSummary`/`FLaws`/`maskOf` overhead.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace IsaWitness.ModelIface.Summary.GicMono
set_option autoImplicit false
set_option linter.unusedSectionVars false

abbrev St := SequentialState ArmFull.Regs oracleChoiceSource

/-- Final state of an `EStateM.Result` (either `.ok` or `.error`). -/
def resSt {α : Type} : EStateM.Result (Sail.Error ArmFull.exception) St α → St
  | .ok _ s => s
  | .error _ s => s

/-- `__GIC_Pending` monotonicity: `m` never sets `__GIC_Pending` to `some _`; it either clears
it to `none` or preserves its input value. -/
def GicPendingMono {α : Type} (m : SailM α) : Prop :=
  ∀ s : St,
    Register.__GIC_Pending.get (resSt (m s)).regs = none ∨
    Register.__GIC_Pending.get (resSt (m s)).regs = Register.__GIC_Pending.get s.regs

theorem mono_trans {a b c : Option InterruptID}
    (h1 : b = none ∨ b = a) (h2 : c = none ∨ c = b) : c = none ∨ c = a := by
  rcases h2 with h2 | h2
  · exact Or.inl h2
  · rw [h2]; exact h1

theorem pureG {α : Type} (a : α) : GicPendingMono (pure a : SailM α) :=
  fun _ => Or.inr rfl

theorem bindG {α β : Type} (p : SailM α) (f : α → SailM β)
    (hp : GicPendingMono p) (hf : ∀ a, GicPendingMono (f a)) :
    GicPendingMono (p >>= f) := by
  intro s
  have h1 := hp s
  change Register.__GIC_Pending.get (resSt (EStateM.bind p f s)).regs = none ∨
    Register.__GIC_Pending.get (resSt (EStateM.bind p f s)).regs =
      Register.__GIC_Pending.get s.regs
  unfold EStateM.bind
  cases hps : p s with
  | error e u =>
    rw [hps] at h1; exact h1
  | ok a u =>
    rw [hps] at h1
    exact mono_trans h1 (hf a u)

theorem readRegG {α : Type} (r : RegisterRef ArmFull.Regs α) :
    GicPendingMono (readReg r : SailM α) :=
  fun _ => Or.inr rfl

theorem writeRegOther {α : Type} (r : RegisterRef ArmFull.Regs α) (x : α)
    (hk : ∀ regs : Regs, Register.__GIC_Pending.get (r.set x regs) =
      Register.__GIC_Pending.get regs) :
    GicPendingMono (writeReg r x) :=
  fun s => Or.inr (hk s.regs)

theorem writeRegGicNone :
    GicPendingMono (writeReg Register.__GIC_Pending none) := by
  intro s
  left
  change (s.regs.bank_Option_InterruptID.set .__GIC_Pending none) .__GIC_Pending = none
  simp [RegMap.set]

theorem writeRegGicActive (x : Option InterruptID) :
    GicPendingMono (writeReg Register.__GIC_Active x) :=
  writeRegOther Register.__GIC_Active x (fun _ => by
    simp [Register.__GIC_Pending, Register.__GIC_Active, Regs.ref_Option_InterruptID, RegMap.set])

theorem logEventG (e : Event) : GicPendingMono (PreSail.logEvent e : SailM Unit) :=
  fun _ => Or.inr rfl

theorem occLabelG (n : Nat) : GicPendingMono (occLabel n : SailM ChoiceLabel) :=
  fun _ => Or.inr rfl

theorem chooseAtG (q : Sail.Primitive) (l : ChoiceLabel) :
    GicPendingMono (PreSail.chooseAt q l : SailM q.reflect) :=
  fun _ => Or.inr rfl

theorem chooseG (q : Sail.Primitive) :
    GicPendingMono (PreSail.choose q : SailM q.reflect) :=
  fun _ => Or.inr rfl

private theorem readByte_mono (a : Nat) :
    GicPendingMono (PreSail.readByte a : SailM (BitVec 8)) := by
  intro s
  unfold PreSail.readByte
  simp only [Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  cases s.mem.get? a <;> exact Or.inr rfl

private theorem readBytes_mono (n a : Nat) :
    GicPendingMono (PreSail.readBytes n a : SailM (BitVec (8 * n) × Option Bool)) := by
  induction n generalizing a with
  | zero => exact pureG _
  | succ k ih =>
    cases k with
    | zero =>
      unfold PreSail.readBytes
      exact bindG _ _ (readByte_mono a) fun _ => pureG _
    | succ m =>
      unfold PreSail.readBytes
      exact bindG _ _ (readByte_mono a) fun _ =>
        bindG _ _ (ih (a + 1)) fun _ => pureG _

theorem memReadG {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    GicPendingMono (PreSail.sail_mem_read req : SailM _) := by
  unfold PreSail.sail_mem_read
  exact bindG _ _ (logEventG _) fun _ =>
    bindG _ _ (readBytes_mono n req.pa.toNat) fun _ => pureG _

theorem writeByteG (a : Nat) (v : BitVec 8) :
    GicPendingMono (PreSail.writeByte a v : SailM PUnit) :=
  fun _ => Or.inr rfl

theorem throwG {α : Type} (e : Sail.Error ArmFull.exception) :
    GicPendingMono (EStateM.throw e : SailM α) :=
  fun _ => Or.inr rfl

theorem armThrowG {α : Type} (e : ArmFull.exception) :
    GicPendingMono (ArmFull.sailThrow e : SailM α) :=
  throwG (.User e)

theorem tryCatchG {α : Type} (p : SailM α) (h : Sail.Error ArmFull.exception → SailM α)
    (hp : GicPendingMono p) (hh : ∀ e, GicPendingMono (h e)) :
    GicPendingMono (EStateM.tryCatch p h : SailM α) := by
  intro s
  have h1 := hp s
  unfold EStateM.tryCatch
  cases hps : p s with
  | ok a u => rw [hps] at h1; exact h1
  | error e u => rw [hps] at h1; exact mono_trans h1 (hh e u)

theorem sailTryCatchG {α : Type} (p : SailM α) (h : ArmFull.exception → SailM α)
    (hp : GicPendingMono p) (hh : ∀ u, GicPendingMono (h u)) :
    GicPendingMono (PreSail.sailTryCatch p h : SailM α) := by
  unfold PreSail.sailTryCatch
  refine tryCatchG _ _ hp (fun e => ?_)
  cases e with
  | User u => exact hh u
  | _ => exact throwG _

theorem armTryCatchG {α : Type} (p : SailM α) (h : ArmFull.exception → SailM α)
    (hp : GicPendingMono p) (hh : ∀ u, GicPendingMono (h u)) :
    GicPendingMono (ArmFull.sailTryCatch p h : SailM α) :=
  sailTryCatchG p h hp hh

theorem natFixG {α : Sort _} {β : Type} (h : α → Nat)
    (F : (x : α) → ((y : α) → InvImage (· < ·) h y x → SailM β) → SailM β)
    (hF : ∀ x (rec : (y : α) → InvImage (· < ·) h y x → SailM β),
      (∀ y hy, GicPendingMono (rec y hy)) → GicPendingMono (F x rec)) (x : α) :
    GicPendingMono (WellFounded.Nat.fix (motive := fun _ => SailM β) h F x) := by
  suffices H : ∀ n x, h x < n →
      GicPendingMono (WellFounded.Nat.fix (motive := fun _ => SailM β) h F x) from
    H _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    intro x hx
    rw [WellFounded.Nat.fix_eq]
    exact hF x _ (fun y hy => ih y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hx)))

theorem iteG {α : Type} (c : Prop) {inst : Decidable c} (p q : SailM α)
    (hp : GicPendingMono p) (hq : GicPendingMono q) :
    GicPendingMono (@ite _ c inst p q) := by
  split
  · exact hp
  · exact hq

theorem diteG {α : Type} (c : Prop) {inst : Decidable c} (p : c → SailM α) (q : ¬ c → SailM α)
    (hp : ∀ h, GicPendingMono (p h)) (hq : ∀ h, GicPendingMono (q h)) :
    GicPendingMono (@dite _ c inst p q) := by
  split
  · next h => exact hp h
  · next h => exact hq h

theorem mapG {α β : Type} (f : α → β) (p : SailM α) (hp : GicPendingMono p) :
    GicPendingMono (f <$> p) := by
  have : (f <$> p) = (p >>= fun a => pure (f a)) := rfl
  rw [this]
  exact bindG _ _ hp (fun _ => pureG _)

theorem ndrecG {γ β : Type} {a b : γ} (m : SailM β) (h : b = a) (hm : GicPendingMono m) :
    GicPendingMono (@Eq.ndrec_symm γ a (fun _ => SailM β) m b h) := by
  subst h; exact hm

theorem bindE {ε α β : Type} (x : ExceptT ε SailM α) (f : α → ExceptT ε SailM β)
    (hx : GicPendingMono x.run) (hf : ∀ a, GicPendingMono (f a).run) :
    GicPendingMono (x >>= f).run := by
  show GicPendingMono (x.run >>= ExceptT.bindCont f)
  refine bindG _ _ hx (fun r => ?_)
  cases r with
  | error e => exact pureG _
  | ok a => exact hf a

theorem pureE {ε α : Type} (a : α) : GicPendingMono (pure a : ExceptT ε SailM α).run := pureG _
theorem throwE {ε α : Type} (e : ε) : GicPendingMono (throw e : ExceptT ε SailM α).run := pureG _
theorem liftE {ε α : Type} (m : SailM α) (hm : GicPendingMono m) :
    GicPendingMono (ExceptT.lift m : ExceptT ε SailM α).run := mapG _ _ hm
theorem monadLiftE {ε α : Type} (m : SailM α) (hm : GicPendingMono m) :
    GicPendingMono (monadLift m : ExceptT ε SailM α).run := mapG _ _ hm

theorem iteE {ε α : Type} (c : Prop) {inst : Decidable c} (p q : ExceptT ε SailM α)
    (hp : GicPendingMono p.run) (hq : GicPendingMono q.run) :
    GicPendingMono (@ite _ c inst p q).run := by
  split
  · exact hp
  · exact hq

theorem diteE {ε α : Type} (c : Prop) {inst : Decidable c} (p : c → ExceptT ε SailM α)
    (q : ¬ c → ExceptT ε SailM α)
    (hp : ∀ h, GicPendingMono (p h).run) (hq : ∀ h, GicPendingMono (q h).run) :
    GicPendingMono (@dite _ c inst p q).run := by
  split
  · next h => exact hp h
  · next h => exact hq h

theorem mapE {ε α β : Type} (f : α → β) (x : ExceptT ε SailM α) (hx : GicPendingMono x.run) :
    GicPendingMono (f <$> x).run := by
  show GicPendingMono (ExceptT.map f x).run
  simp only [ExceptT.map, ExceptT.run_mk]
  refine bindG _ _ hx (fun r => ?_)
  cases r <;> exact pureG _

theorem runME {α : Type} (m : PreSailME ArmFull.Regs oracleChoiceSource ArmFull.exception α α)
    (hm : GicPendingMono m.run) :
    GicPendingMono (PreSail.PreSailME.run m) := by
  unfold PreSail.PreSailME.run
  refine bindG _ _ hm (fun r => ?_)
  rcases r with (e | e) | e
  · exact throwG _
  · exact pureG _
  · exact pureG _

theorem runSME {α : Type} (m : ArmFull.SailME α α) (hm : GicPendingMono (ExceptT.run m)) :
    GicPendingMono (ArmFull.SailME.run m) :=
  runME m hm

theorem throwSME {ε α : Type} (e : ε) :
    GicPendingMono (ExceptT.run (ArmFull.SailME.throw e : ArmFull.SailME ε α)) :=
  pureG _

theorem sailTryCatchE {β α : Type} (p : ExceptT β SailM α)
    (h : ArmFull.exception → ExceptT β SailM α)
    (hp : GicPendingMono p.run) (hh : ∀ u, GicPendingMono (h u).run) :
    GicPendingMono (PreSail.sailTryCatchE p h).run := by
  unfold PreSail.sailTryCatchE
  refine tryCatchG _ _ hp (fun e => ?_)
  cases e with
  | User u => exact hh u
  | _ => exact throwG _

theorem assertG (b : Bool) (msg : String) :
    GicPendingMono (PreSail.assert b msg : SailM Unit) := by
  unfold PreSail.assert
  cases b
  · exact throwG _
  · exact pureG _

theorem pickG {α : Type} (l : ChoiceLabel) (xs : List α) :
    GicPendingMono (PreSail.internal_pick_at l xs : SailM α) := by
  cases xs with
  | nil => exact throwG _
  | cons a rest =>
    show GicPendingMono (PreSail.chooseAt (.fin rest.length) l >>= fun idx =>
      pure ((a :: rest).get idx))
    exact bindG _ _ (chooseAtG _ _) (fun _ => pureG _)

theorem rangeG (l : ChoiceLabel) (lo hi : Int) :
    GicPendingMono (PreSail.undefined_range_at l lo hi : SailM Int) := by
  unfold PreSail.undefined_range_at
  refine iteG _ _ _ ?_ (throwG _)
  exact bindG _ _ (chooseAtG _ _) (fun _ => pureG _)

theorem forMG {β : Type} (l : List β) (f : β → SailM PUnit) (hf : ∀ b, GicPendingMono (f b)) :
    GicPendingMono (List.forM l f) := by
  induction l with
  | nil => exact pureG _
  | cons b bs ih => exact bindG _ _ (hf b) (fun _ => ih)

theorem writeBytesG (n a : Nat) (v : BitVec (8 * n)) :
    GicPendingMono (PreSail.writeBytes a v : SailM Bool) := by
  unfold PreSail.writeBytes
  exact bindG _ _ (forMG _ _ (fun _ => writeByteG _ _)) (fun _ => pureG _)

theorem memWriteG {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    GicPendingMono (PreSail.sail_mem_write req : SailM _) := by
  unfold PreSail.sail_mem_write
  refine bindG _ _ (logEventG _) (fun _ => ?_)
  dsimp only
  split
  · exact bindG _ _ (writeBytesG _ _ _) (fun _ => pureG _)
  · exact bindG _ _ (pureG _) (fun _ => pureG _)

theorem forInListG {σ β : Type} (l : List σ) (b : β) (f : σ → β → SailM (ForInStep β))
    (hf : ∀ a b, GicPendingMono (f a b)) : GicPendingMono (forIn l b f) := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact pureG _
  | cons a rest ih =>
    rw [List.forIn_cons]
    refine bindG _ _ (hf a b) (fun r => ?_)
    cases r with
    | done b' => exact pureG _
    | yield b' => exact ih b'

theorem forInListE {ε σ β : Type} (l : List σ) (b : β)
    (f : σ → β → ExceptT ε SailM (ForInStep β))
    (hf : ∀ a b, GicPendingMono (f a b).run) : GicPendingMono (forIn l b f).run := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact pureE _
  | cons a rest ih =>
    rw [List.forIn_cons]
    refine bindE _ _ (hf a b) (fun r => ?_)
    cases r with
    | done b' => exact pureE _
    | yield b' => exact ih b'

theorem intLoopG {β : Type} (range : IntRange)
    (f : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hf : ∀ i h b, GicPendingMono (f i h b)) (b : β) (i : Int)
    (hs : (i - range.start) % range.step = 0) :
    GicPendingMono (IntRange.forIn'.loop range f b i hs) := by
  induction b, i, hs using IntRange.forIn'.loop.induct range with
  | case1 b i hs hmem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true hmem)]
    refine bindG _ _ (hf _ _ _) (fun r => ?_)
    cases r with
    | done b' => exact pureG _
    | yield b' => exact ih b'
  | case2 b i hs hmem =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false hmem)]; exact pureG _

theorem intLoopE {ε β : Type} (range : IntRange)
    (f : (i : Int) → i ∈ range → β → ExceptT ε SailM (ForInStep β))
    (hf : ∀ i h b, GicPendingMono (f i h b).run) (b : β) (i : Int)
    (hs : (i - range.start) % range.step = 0) :
    GicPendingMono (IntRange.forIn'.loop range f b i hs).run := by
  induction b, i, hs using IntRange.forIn'.loop.induct range with
  | case1 b i hs hmem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true hmem)]
    refine bindE _ _ (hf _ _ _) (fun r => ?_)
    cases r with
    | done b' => exact pureE _
    | yield b' => exact ih b'
  | case2 b i hs hmem =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false hmem)]; exact pureE _

theorem forInIntG {β : Type} (r : IntRange) (b : β) (f : Int → β → SailM (ForInStep β))
    (hf : ∀ a b, GicPendingMono (f a b)) : GicPendingMono (forIn r b f) := by
  show GicPendingMono (IntRange.forIn' r b (fun a _ c => f a c))
  unfold IntRange.forIn'
  exact intLoopG _ _ (fun i _ c => hf i c) _ _ _

theorem forInIntE {ε β : Type} (r : IntRange) (b : β)
    (f : Int → β → ExceptT ε SailM (ForInStep β))
    (hf : ∀ a b, GicPendingMono (f a b).run) : GicPendingMono (forIn r b f).run := by
  show GicPendingMono (IntRange.forIn' r b (fun a _ c => f a c)).run
  unfold IntRange.forIn'
  exact intLoopE _ _ (fun i _ c => hf i c) _ _ _

theorem realG {R : Type} [SailReal R] (l : ChoiceLabel) :
    GicPendingMono (ArmFull.undefined_real_at (R := R) l () : SailM R) := by
  unfold ArmFull.undefined_real_at PreSail.undefined_int_at PreSail.undefined_nat_at
  exact bindG _ _ (chooseAtG _ _) (fun _ => bindG _ _ (chooseAtG _ _) (fun _ => pureG _))

theorem sqrtG {R : Type} [SailReal R] (x : R) :
    GicPendingMono (ArmFull.sqrt_real x : SailM R) := by
  unfold ArmFull.sqrt_real
  split
  · exact pureG _
  · exact throwG _

theorem fuelOutG {α : Type} : GicPendingMono (ArmFull.loopFuelExhausted () : SailM α) := by
  unfold ArmFull.loopFuelExhausted; exact throwG _

theorem untilG {α : Type} (fuel : Nat) (cond : α → SailM Bool) (init : α) (f : α → SailM α)
    (hc : ∀ a, GicPendingMono (cond a)) (hf : ∀ a, GicPendingMono (f a)) :
    GicPendingMono (ArmFull.sailUntilFuelM fuel cond init f) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact fuelOutG
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact bindG _ _ (hf _) (fun x => bindG _ _ (hc x) (fun _ => iteG _ _ _ (pureG _) (ih _)))

theorem untilE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε SailM Bool) (init : α)
    (f : α → ExceptT ε SailM α)
    (hc : ∀ a, GicPendingMono (cond a).run) (hf : ∀ a, GicPendingMono (f a).run) :
    GicPendingMono (ArmFull.sailUntilFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact monadLiftE _ fuelOutG
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact bindE _ _ (hf _) (fun x => bindE _ _ (hc x) (fun _ => iteE _ _ _ (pureE _) (ih _)))

theorem whileG {α : Type} (fuel : Nat) (cond : α → SailM Bool) (init : α) (f : α → SailM α)
    (hc : ∀ a, GicPendingMono (cond a)) (hf : ∀ a, GicPendingMono (f a)) :
    GicPendingMono (ArmFull.sailWhileFuelM fuel cond init f) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact fuelOutG
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact bindG _ _ (hc _) (fun _ => iteG _ _ _ (bindG _ _ (hf _) (fun y => ih y)) (pureG _))

theorem whileE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε SailM Bool) (init : α)
    (f : α → ExceptT ε SailM α)
    (hc : ∀ a, GicPendingMono (cond a).run) (hf : ∀ a, GicPendingMono (f a).run) :
    GicPendingMono (ArmFull.sailWhileFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact monadLiftE _ fuelOutG
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact bindE _ _ (hc _) (fun _ => iteE _ _ _ (bindE _ _ (hf _) (fun y => ih y)) (pureE _))

end IsaWitness.ModelIface.Summary.GicMono
