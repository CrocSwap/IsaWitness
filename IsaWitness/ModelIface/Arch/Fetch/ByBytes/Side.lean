/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.ByBytes.Rules

/-!
# Fetch by bytes, 3: two programs side by side

`Rel m p x y` compares the model's program `x` with a copy `y`. The copy gets its bytes from a
function instead of the memory, and where the model could write memory the copy stops and MARKS the
memory: it sets it to `p`. Started in memory `m`, either the copy ends marked, or both do the same
and leave the memory `m`. The rules follow the shape of the program.
-/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (St M)

namespace IsaWitness.Std.FetchByBytes
set_option autoImplicit false

/-- The model's memory. -/
abbrev Mem := Std.ExtHashMap Nat (BitVec 8)

/-- From memory `m`: the copy `y` ends marked, or both do the same and the memory is still `m`.
From marked memory the copy ends marked. -/
def Rel (m p : Mem) {α : Type} (x y : M α) : Prop :=
  (∀ s, s.mem = m → memOf (y s) = p ∨ (x s = y s ∧ memOf (y s) = m)) ∧
    ∀ s, s.mem = p → memOf (y s) = p

/-- What it is for: an unmarked end means that the copy did what the model does. -/
theorem Rel.same {m p : Mem} {α : Type} {x y : M α} (h : Rel m p x y) (ne : m ≠ p) (s : St)
    (hs : s.mem = m) (e : memOf (y s) = m) : x s = y s := by
  rcases h.1 s hs with q | q
  · exact absurd (e.symm.trans q) ne
  · exact q.1

variable {m p : Mem}

/-- A program that never changes the memory is its own copy. -/
theorem Rel.leaf {α : Type} {x : M α} (h : MemKeep x) : Rel m p x x :=
  ⟨fun s hs => .inr ⟨rfl, (h.at s).trans hs⟩, fun s hs => (h.at s).trans hs⟩

/-- The marker: stop, with the memory set to `p`. -/
def mark (p : Mem) {α : Type} : M α := fun s => .error .Unreachable { s with mem := p }

/-- Any program may be replaced by the marker. -/
theorem Rel.mark {α : Type} (x : M α) : Rel m p x (mark p) :=
  ⟨fun _ _ => .inl rfl, fun _ _ => rfl⟩

theorem Rel.bind {α β : Type} {x y : M α} {f g : α → M β} (h : Rel m p x y)
    (k : ∀ a, Rel m p (f a) (g a)) : Rel m p (x >>= f) (y >>= g) := by
  constructor
  · intro s hs
    change memOf (EStateM.bind y g s) = p ∨
      (EStateM.bind x f s = EStateM.bind y g s ∧ memOf (EStateM.bind y g s) = m)
    unfold EStateM.bind
    rcases h.1 s hs with q | ⟨q, q'⟩
    · cases e : y s with
      | ok a t => rw [e] at q; exact .inl ((k a).2 t q)
      | error a t => rw [e] at q; exact .inl q
    · rw [q]
      cases e : y s with
      | ok a t => rw [e] at q'; exact (k a).1 t q'
      | error a t => rw [e] at q'; exact .inr ⟨rfl, q'⟩
  · intro s hs
    change memOf (EStateM.bind y g s) = p
    have q := h.2 s hs
    unfold EStateM.bind
    cases e : y s with
    | ok a t => rw [e] at q; exact (k a).2 t q
    | error a t => rw [e] at q; exact q

theorem keepPure {α : Type} (a : α) : MemKeep (pure a : M α) := .of fun _ => rfl

theorem Rel.ite {α : Type} (c : Prop) [i : Decidable c] {x y x' y' : M α}
    (h : Rel m p x y) (h' : Rel m p x' y') :
    Rel m p (if c then x else x') (if c then y else y') := by
  by_cases q : c <;> simp only [q, ite_true, ite_false] <;> assumption

theorem Rel.dite {α : Type} (c : Prop) [i : Decidable c] {x y : c → M α} {x' y' : ¬c → M α}
    (h : ∀ q, Rel m p (x q) (y q)) (h' : ∀ q, Rel m p (x' q) (y' q)) :
    Rel m p (dite c x x') (dite c y y') := by
  by_cases q : c
  · rw [dite_eq_left q, dite_eq_left q]; exact h q
  · rw [dite_eq_right q, dite_eq_right q]; exact h' q

theorem Rel.map {α β : Type} (f : α → β) {x y : M α} (h : Rel m p x y) :
    Rel m p (f <$> x) (f <$> y) :=
  Rel.bind (f := fun a => pure (f a)) (g := fun a => pure (f a)) h fun _ => .leaf (keepPure _)

/-! ### Programs with early return -/

/-- `Rel` for programs with early return. -/
def RelE (m p : Mem) {ε α : Type} (x y : ExceptT ε M α) : Prop := Rel m p x.run y.run

theorem RelE.pure {ε α : Type} (a : α) : RelE m p (pure a : ExceptT ε M α) (pure a) :=
  Rel.leaf (keepPure _)

theorem RelE.bind {ε α β : Type} {x y : ExceptT ε M α} {f g : α → ExceptT ε M β}
    (h : RelE m p x y) (k : ∀ a, RelE m p (f a) (g a)) : RelE m p (x >>= f) (y >>= g) := by
  show Rel m p (x.run >>= ExceptT.bindCont f) (y.run >>= ExceptT.bindCont g)
  refine Rel.bind h fun r => ?_
  cases r with
  | error e => exact .leaf (keepPure _)
  | ok a => exact k a

theorem RelE.ite {ε α : Type} (c : Prop) [i : Decidable c] {x y x' y' : ExceptT ε M α}
    (h : RelE m p x y) (h' : RelE m p x' y') :
    RelE m p (if c then x else x') (if c then y else y') := by
  by_cases q : c <;> simp only [q, ite_true, ite_false] <;> assumption

theorem RelE.dite {ε α : Type} (c : Prop) [i : Decidable c] {x y : c → ExceptT ε M α}
    {x' y' : ¬c → ExceptT ε M α} (h : ∀ q, RelE m p (x q) (y q))
    (h' : ∀ q, RelE m p (x' q) (y' q)) : RelE m p (dite c x x') (dite c y y') := by
  by_cases q : c
  · rw [dite_eq_left q, dite_eq_left q]; exact h q
  · rw [dite_eq_right q, dite_eq_right q]; exact h' q

theorem RelE.lift {ε α : Type} {x y : M α} (h : Rel m p x y) :
    RelE m p (monadLift x : ExceptT ε M α) (monadLift y : ExceptT ε M α) := Rel.map _ h

theorem RelE.map {ε α β : Type} (f : α → β) {x y : ExceptT ε M α} (h : RelE m p x y) :
    RelE m p (f <$> x) (f <$> y) := by
  show Rel m p (ExceptT.map f x).run (ExceptT.map f y).run
  simp only [ExceptT.map, ExceptT.run_mk]
  refine Rel.bind h fun r => ?_
  cases r <;> exact .leaf (keepPure _)

theorem Rel.runME {α : Type} {x y : SailME α α} (h : RelE m p x y) :
    Rel m p (SailME.run x) (SailME.run y) := by
  unfold SailME.run PreSail.PreSailME.run
  refine Rel.bind h fun r => ?_
  rcases r with (e | e) | e
  · exact .leaf (.of fun _ => rfl)
  · exact .leaf (keepPure _)
  · exact .leaf (keepPure _)

/-! ### Loops -/

theorem fuelOut {α : Type} : MemKeep (loopFuelExhausted () : M α) := .of fun _ => rfl

theorem Rel.until {α : Type} (n : Nat) {c d : α → M Bool} (a : α) {f g : α → M α}
    (hc : ∀ a, Rel m p (c a) (d a)) (hf : ∀ a, Rel m p (f a) (g a)) :
    Rel m p (sailUntilFuelM n c a f) (sailUntilFuelM n d a g) := by
  induction n generalizing a with
  | zero => rw [sailUntilFuelM, sailUntilFuelM]; exact .leaf fuelOut
  | succ n ih =>
    rw [sailUntilFuelM, sailUntilFuelM]
    exact .bind (hf _) fun x => .bind (hc x) fun _ => .ite _ (.leaf (keepPure _)) (ih _)

theorem RelE.until {ε α : Type} (n : Nat) {c d : α → ExceptT ε M Bool} (a : α)
    {f g : α → ExceptT ε M α} (hc : ∀ a, RelE m p (c a) (d a))
    (hf : ∀ a, RelE m p (f a) (g a)) :
    RelE m p (sailUntilFuelM n c a f) (sailUntilFuelM n d a g) := by
  induction n generalizing a with
  | zero => rw [sailUntilFuelM, sailUntilFuelM]; exact RelE.lift (.leaf fuelOut)
  | succ n ih =>
    rw [sailUntilFuelM, sailUntilFuelM]
    exact RelE.bind (hf _) fun x => RelE.bind (hc x) fun _ => RelE.ite _ (RelE.pure _) (ih _)

theorem Rel.forList {σ β : Type} (l : List σ) (b : β) {f g : σ → β → M (ForInStep β)}
    (h : ∀ a b, Rel m p (f a b) (g a b)) : Rel m p (forIn l b f) (forIn l b g) := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact .leaf (keepPure _)
  | cons a r ih =>
    rw [List.forIn_cons, List.forIn_cons]
    refine .bind (h a b) fun r => ?_
    cases r with
    | done b => exact .leaf (keepPure _)
    | yield b => exact ih b

theorem RelE.forList {ε σ β : Type} (l : List σ) (b : β)
    {f g : σ → β → ExceptT ε M (ForInStep β)} (h : ∀ a b, RelE m p (f a b) (g a b)) :
    RelE m p (forIn l b f) (forIn l b g) := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact .pure _
  | cons a r ih =>
    rw [List.forIn_cons, List.forIn_cons]
    refine .bind (h a b) fun r => ?_
    cases r with
    | done b => exact .pure _
    | yield b => exact ih b

theorem Rel.intLoop {β : Type} (r : IntRange) {f g : (i : Int) → i ∈ r → β → M (ForInStep β)}
    (h : ∀ i k b, Rel m p (f i k b) (g i k b)) (b : β) (i : Int)
    (hs : (i - r.start) % r.step = 0) :
    Rel m p (IntRange.forIn'.loop r f b i hs) (IntRange.forIn'.loop r g b i hs) := by
  induction b, i, hs using IntRange.forIn'.loop.induct r with
  | case1 b i hs q ih =>
    rw [IntRange.forIn'.loop.eq_1, IntRange.forIn'.loop.eq_1, dite_eq_left q, dite_eq_left q]
    refine .bind (h _ _ _) fun r => ?_
    cases r with
    | done b => exact .leaf (keepPure _)
    | yield b => exact ih b
  | case2 b i hs q =>
    rw [IntRange.forIn'.loop.eq_1, IntRange.forIn'.loop.eq_1, dite_eq_right q, dite_eq_right q]
    exact .leaf (keepPure _)

theorem RelE.intLoop {ε β : Type} (r : IntRange)
    {f g : (i : Int) → i ∈ r → β → ExceptT ε M (ForInStep β)}
    (h : ∀ i k b, RelE m p (f i k b) (g i k b)) (b : β) (i : Int)
    (hs : (i - r.start) % r.step = 0) :
    RelE m p (IntRange.forIn'.loop r f b i hs) (IntRange.forIn'.loop r g b i hs) := by
  induction b, i, hs using IntRange.forIn'.loop.induct r with
  | case1 b i hs q ih =>
    rw [IntRange.forIn'.loop.eq_1, IntRange.forIn'.loop.eq_1, dite_eq_left q, dite_eq_left q]
    refine .bind (h _ _ _) fun r => ?_
    cases r with
    | done b => exact .pure _
    | yield b => exact ih b
  | case2 b i hs q =>
    rw [IntRange.forIn'.loop.eq_1, IntRange.forIn'.loop.eq_1, dite_eq_right q, dite_eq_right q]
    exact .pure _

theorem Rel.forInt {β : Type} (r : IntRange) (b : β) {f g : Int → β → M (ForInStep β)}
    (h : ∀ a b, Rel m p (f a b) (g a b)) : Rel m p (forIn r b f) (forIn r b g) := by
  show Rel m p (IntRange.forIn' r b fun a _ c => f a c) (IntRange.forIn' r b fun a _ c => g a c)
  unfold IntRange.forIn'
  exact .intLoop _ (fun i _ c => h i c) _ _ _

theorem RelE.forInt {ε β : Type} (r : IntRange) (b : β)
    {f g : Int → β → ExceptT ε M (ForInStep β)} (h : ∀ a b, RelE m p (f a b) (g a b)) :
    RelE m p (forIn r b f) (forIn r b g) := by
  show RelE m p (IntRange.forIn' r b fun a _ c => f a c)
    (IntRange.forIn' r b fun a _ c => g a c)
  unfold IntRange.forIn'
  exact .intLoop _ (fun i _ c => h i c) _ _ _

/-! ### Bytes from a function

`byteT`, `bytesT` and `readT` are the model's `readByte`, `readBytes` and `sail_mem_read` with a
function in place of the state's memory. -/

def byteT (bytes : Nat → Option (BitVec 8)) (a : Nat) : M (BitVec 8) := fun s =>
  match bytes a with
  | some b => .ok b s
  | none => .error (.OutOfMemoryRange a) s

def bytesT (bytes : Nat → Option (BitVec 8)) (n a : Nat) :
    M (BitVec (8 * n) × Option Bool) :=
  match n with
  | 0 => pure (default, none)
  | 1 => do
    let b ← byteT bytes a
    have h : 8 * 1 = 8 := rfl
    return (h ▸ b, none)
  | n + 1 => do
    let b ← byteT bytes a
    let (l, t) ← bytesT bytes n (a + 1)
    have h : 8 * n + 8 = 8 * (n + 1) := by omega
    return (h ▸ l.append b, t)

def readT (bytes : Nat → Option (BitVec 8)) {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    SailM (Result (BitVec (8 * n) × Option Bool) Arch.abort) := do
  PreSail.logEvent
    (.memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag)
  let v ← bytesT bytes n req.pa.toNat
  pure (.Ok v)

theorem byteR {bytes : Nat → Option (BitVec 8)} (h : ∀ a, bytes a = m.get? a) (a : Nat) :
    Rel m p (PreSail.readByte a : M (BitVec 8)) (byteT bytes a) := by
  have k : ∀ s : St, memOf (byteT bytes a s) = s.mem := by
    intro s
    unfold byteT
    cases bytes a <;> rfl
  refine ⟨fun s hs => .inr ⟨?_, (k s).trans hs⟩, fun s hs => (k s).trans hs⟩
  unfold PreSail.readByte byteT
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  rw [h a, hs]
  cases m.get? a <;> rfl

theorem bytesR {bytes : Nat → Option (BitVec 8)} (h : ∀ a, bytes a = m.get? a) (n a : Nat) :
    Rel m p (PreSail.readBytes n a : M (BitVec (8 * n) × Option Bool)) (bytesT bytes n a) := by
  induction n generalizing a with
  | zero => exact .leaf (keepPure _)
  | succ n ih =>
    rcases n with _ | n
    · exact .bind (byteR h a) fun _ => .leaf (keepPure _)
    · exact .bind (byteR h a) fun _ => .bind (ih (a + 1)) fun _ => .leaf (keepPure _)

theorem readR {bytes : Nat → Option (BitVec 8)} (h : ∀ a, bytes a = m.get? a)
    {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    Rel m p (ArmFull.ConcurrencyInterfaceV1.sail_mem_read req) (readT bytes req) :=
  .bind (.leaf (.of fun _ => rfl)) fun _ => .bind (bytesR h _ _) fun _ => .leaf (keepPure _)

end IsaWitness.Std.FetchByBytes
end
