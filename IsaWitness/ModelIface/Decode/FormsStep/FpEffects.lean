/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpException

/-!
# Typed intermediate effects for scalar FP programs (`FormsStep`, D963)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpException
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpEffects

inductive ControlQuery where
  | aarch32
  | streaming
  | fullA64

namespace ControlQuery

def model : ControlQuery → SailM Bool
  | .aarch32 => UsingAArch32 ()
  | .streaming => InStreamingMode ()
  | .fullA64 => IsFullA64Enabled ()

def plan : ControlQuery → Regs → Bool × List Nat
  | .aarch32, _ => (false, [])
  | .streaming, r => (SimdAccess.streaming r, [])
  | .fullA64, r => fullA64Plan r

def lower : ControlQuery → (Bool → Prog) → Prog
  | .aarch32, next => next false
  | .streaming, next => .peek SimdAccess.streaming next
  | .fullA64, next => askFullA64 next

theorem model_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    (query : ControlQuery) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    query.model s = .ok (query.plan s.regs).1 (BtiStep.bumpsState (query.plan s.regs).2 s) := by
  cases query with
  | aarch32 => exact hEod.usingAArch32_run s cfg.aarch64 cfg.aa64el0
  | fullA64 => exact fullA64Model_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  | streaming =>
    cases h : featureAt s.regs .FEAT_SME <;>
      simp only [model, plan, InStreamingMode, HaveSME, feature_run, h, Bind.bind, EStateM.bind,
        PreSail.readReg_apply, SimdAccess.streaming, Bool.false_eq_true,
        Bool.true_eq, Bool.false_and, Bool.true_and, ↓reduceIte] <;> rfl

theorem lower_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    (query : ControlQuery) (k : Bool → Prog) (s : State) :
    (query.lower k).run s =
      (k (query.plan s.regs).1).run (BtiStep.bumpsState (query.plan s.regs).2 s) := by
  cases query with
  | aarch32 => rfl
  | streaming => rfl
  | fullA64 => exact askFullA64_run k s

end ControlQuery

def setUfc (r : Regs) : Regs :=
  { r with FPSR := Sail.BitVec.updateSubrange r.FPSR 3 3 1#1 }

def ufcModel : SailM Unit := do
  let r ← readReg Register.FPSR
  writeReg Register.FPSR (Sail.BitVec.updateSubrange r 3 3 1#1)

def tinyRoundModel (fpexc : Bool) : SailM Unit := do
  let a32 ← UsingAArch32 ()
  if a32 then
    let fpscr ← FPSCR_read__1 ()
    FPSCR_write (_update_FPSCR_Type_UFC fpscr 1#1)
  else if fpexc then ufcModel else pure ()

private theorem tinyRoundModel_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    (fpexc : Bool) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    tinyRoundModel fpexc s =
      .ok () (if fpexc then { s with regs := setUfc s.regs } else s) := by
  cases fpexc <;>
    simp only [tinyRoundModel, Bind.bind, EStateM.bind,
      hEod.usingAArch32_run s cfg.aarch64 cfg.aa64el0,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte] <;> rfl

inductive Effects (α : Type) : Type 1 where
  | pure (value : α)
  | alternate (next : Bool → Effects α)
  | query (control : ControlQuery) (next : Bool → Effects α)
  | ufc (next : Effects α)
  | tinyRound (fpexc : Bool) (next : Effects α)
  | bump (site : Nat) (next : Effects α)
  | choose {β : Type} (site : Nat) (generator : Undef β) (pureDraw : generator.Safe)
      (next : β → Effects α)
  | fpException (except : FPExc) (fpcr : BitVec 64) (next : Effects α)
  | raise (error : exception)

namespace Effects

def bind {α β : Type} (m : Effects α) (k : α → Effects β) : Effects β :=
  match m with
  | .pure a => k a
  | .alternate next => .alternate (fun a => bind (next a) k)
  | .query control next => .query control (fun a => bind (next a) k)
  | .ufc next => .ufc (bind next k)
  | .tinyRound fpexc next => .tinyRound fpexc (bind next k)
  | .bump site next => .bump site (bind next k)
  | .choose site generator h next => .choose site generator h (fun a => bind (next a) k)
  | .fpException except fpcr next => .fpException except fpcr (bind next k)
  | .raise e => .raise e

instance : Monad Effects where
  pure := .pure
  bind := bind

def alternateFP : Effects Bool := .alternate .pure
def ask (control : ControlQuery) : Effects Bool := .query control .pure
def markUnderflow : Effects Unit := .ufc (.pure ())
def markTinyRound (fpexc : Bool) : Effects Unit := .tinyRound fpexc (.pure ())
def sample {α : Type} (site : Nat) (generator : Undef α) (pureDraw : generator.Safe) :
    Effects α := .choose site generator pureDraw .pure
def signal (except : FPExc) (fpcr : BitVec 64) : Effects Unit :=
  .fpException except fpcr (.pure ())

def alternateModel : SailM Bool := do
  if (← HaveAltFP ()) then return !(← UsingAArch32 ()) else return false

theorem alternateModel_run
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    alternateModel s = .ok (featureAt s.regs .FEAT_AFP) s := by
  cases h : featureAt s.regs .FEAT_AFP <;>
    simp only [alternateModel, HaveAltFP, feature_run, h, Bind.bind, EStateM.bind,
      hEod.usingAArch32_run s cfg.aarch64 cfg.aa64el0,
      Bool.false_eq_true, Bool.true_eq, Bool.not_false, ↓reduceIte, pure, Pure.pure, EStateM.pure]

def sail {α : Type} (m : Effects α) : SailM α :=
  match m with
  | .pure a => EStateM.pure a
  | .alternate next => do
    let a ← alternateModel
    sail (next a)
  | .query control next => do
    let a ← control.model
    sail (next a)
  | .ufc next => do
    ufcModel
    sail next
  | .tinyRound fpexc next => do
    tinyRoundModel fpexc
    sail next
  | .bump site next => do
    let _ ← occLabel site
    sail next
  | .choose site generator _ next => do
    let label ← occLabel site
    let a ← generator.run label
    sail (next a)
  | .fpException except fpcr next => do
    FPProcessException except fpcr
    sail next
  | .raise e => sailThrow e

def lower {α : Type} (m : Effects α) (k : α → Prog) : Prog :=
  match m with
  | .pure a => k a
  | .alternate next => .peek (fun r => featureAt r .FEAT_AFP) (fun a => lower (next a) k)
  | .query control next => control.lower (fun a => lower (next a) k)
  | .ufc next => .setRegs (fun _ => setUfc) [.field .FPSR] (lower next k)
  | .tinyRound fpexc next =>
    if fpexc then .setRegs (fun _ => setUfc) [.field .FPSR] (lower next k)
    else lower next k
  | .bump site next => .bump site (lower next k)
  | .choose site generator _ next => .choose site generator (fun a => lower (next a) k)
  | .fpException except fpcr next => processException except fpcr (lower next k)
  | .raise e => .raise (fun _ => e)

theorem sail_bind
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    {α β : Type} (m : Effects α) (k : α → Effects β) :
    sail (bind m k) = EStateM.bind (sail m) (fun a => sail (k a)) := by
  funext s
  induction m generalizing s with
  | pure a => rfl
  | alternate next ih =>
    cases h : alternateModel s with
    | error e t => simp only [bind, sail, Bind.bind, EStateM.bind, h]
    | ok a t => simpa only [bind, sail, Bind.bind, EStateM.bind, h] using ih a t
  | query control next ih =>
    cases h : control.model s with
    | error e t => simp only [bind, sail, Bind.bind, EStateM.bind, h]
    | ok a t => simpa only [bind, sail, Bind.bind, EStateM.bind, h] using ih a t
  | ufc next ih =>
    have hu : ufcModel s = .ok () { s with regs := setUfc s.regs } := rfl
    simpa only [bind, sail, Bind.bind, EStateM.bind, hu] using ih { s with regs := setUfc s.regs }
  | tinyRound fpexc next ih =>
    cases h : tinyRoundModel fpexc s with
    | error e t => simp only [bind, sail, Bind.bind, EStateM.bind, h]
    | ok a t => simpa only [bind, sail, Bind.bind, EStateM.bind, h] using ih t
  | bump site next ih =>
    simpa only [bind, sail, Bind.bind, EStateM.bind, occLabel_run] using ih (bumpState site s)
  | choose site generator h next ih =>
    obtain ⟨a, ha⟩ := hDraw.undef_pure generator h (nextLabel site s) (bumpState site s)
    simpa only [bind, sail, Bind.bind, EStateM.bind, occLabel_run, ha] using ih a (bumpState site s)
  | fpException except fpcr next ih =>
    cases hx : FPProcessException except fpcr s with
    | error e t => simp only [bind, sail, Bind.bind, EStateM.bind, hx]
    | ok a t => simpa only [bind, sail, Bind.bind, EStateM.bind, hx] using ih t
  | raise e => rfl

theorem lower_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    {α : Type} (m : Effects α) (k : α → Prog) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (lower m k).run s = EStateM.bind (sail m) (fun a => (k a).run) s := by
  induction m generalizing s with
  | pure a => rfl
  | alternate next ih =>
    simpa only [lower, Prog.run, sail, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, alternateModel_run s ready] using
      ih (featureAt s.regs .FEAT_AFP) s ready
  | query control next ih =>
    let plan := control.plan s.regs
    let t := BtiStep.bumpsState plan.2 s
    have tCfg : ReadyBtiStep.ExecutionConfig t.regs := by
      show ReadyBtiStep.ExecutionConfig (BtiStep.bumpsState plan.2 s).regs
      rwa [bumpsState_regs]
    simpa only [lower, ControlQuery.lower_run, sail, Bind.bind, EStateM.bind,
      control.model_run s ready] using ih plan.1 t tCfg
  | ufc next ih =>
    let t := { s with regs := setUfc s.regs }
    have cfg : ReadyBtiStep.ExecutionConfig t.regs :=
      ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
       ready.implementationParameters⟩
    have h : ufcModel s = .ok () t := rfl
    simpa only [lower, Prog.run, sail, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, set, MonadStateOf.set, EStateM.set, h] using ih t cfg
  | tinyRound fpexc next ih =>
    let t := { s with regs := setUfc s.regs }
    have cfg : ReadyBtiStep.ExecutionConfig t.regs :=
      ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
       ready.implementationParameters⟩
    cases fpexc
    · simpa only [lower, sail, Bind.bind, EStateM.bind, tinyRoundModel_run false s ready,
        Bool.false_eq_true, ↓reduceIte] using ih s ready
    · simpa only [lower, sail, Bind.bind, EStateM.bind, tinyRoundModel_run true s ready,
        Bool.true_eq, ↓reduceIte, Prog.run, get, getThe, MonadStateOf.get, EStateM.get, set,
          MonadStateOf.set, EStateM.set] using ih t cfg
  | bump site next ih =>
    simpa only [lower, Prog.run, sail, Bind.bind, EStateM.bind, occLabel_run] using
      ih (bumpState site s) ready
  | choose site generator h next ih =>
    obtain ⟨a, ha⟩ := hDraw.undef_pure generator h (nextLabel site s) (bumpState site s)
    simpa only [lower, Prog.run, sail, Bind.bind, EStateM.bind, occLabel_run, ha] using
      ih a (bumpState site s) ready
  | fpException except fpcr next ih =>
    rw [lower, ← processException_run except fpcr s ready]
    cases hx : FPProcessException except fpcr s with
    | error e t => simp only [sail, Bind.bind, EStateM.bind, hx]
    | ok a t =>
      have tReady := processException_config except fpcr s t ready hx
      simpa only [sail, Bind.bind, EStateM.bind, hx] using ih t tReady
  | raise e => rfl

theorem ready_of_sail_ok
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    {α : Type} (m : Effects α) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) (value : α) (out : State)
    (success : m.sail s = .ok value out) : ReadyBtiStep.ExecutionConfig out.regs := by
  induction m generalizing s with
  | pure a =>
    change EStateM.Result.ok a s = .ok value out at success
    cases success; exact ready
  | alternate next ih =>
    simp only [sail, Bind.bind, EStateM.bind, alternateModel_run s ready] at success
    exact ih _ s ready success
  | query control next ih =>
    let plan := control.plan s.regs
    let t := BtiStep.bumpsState plan.2 s
    have tReady : ReadyBtiStep.ExecutionConfig t.regs := by
      show ReadyBtiStep.ExecutionConfig (BtiStep.bumpsState plan.2 s).regs
      rwa [bumpsState_regs]
    simp only [sail, Bind.bind, EStateM.bind, control.model_run s ready] at success
    exact ih plan.1 t tReady success
  | ufc next ih =>
    let t := { s with regs := setUfc s.regs }
    have tReady : ReadyBtiStep.ExecutionConfig t.regs :=
      ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
       ready.implementationParameters⟩
    have effect : ufcModel s = .ok () t := rfl
    simp only [sail, Bind.bind, EStateM.bind, effect] at success
    exact ih _ tReady success
  | tinyRound fpexc next ih =>
    let t := { s with regs := setUfc s.regs }
    have tReady : ReadyBtiStep.ExecutionConfig t.regs :=
      ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
       ready.implementationParameters⟩
    cases fpexc
    · simp only [sail, Bind.bind, EStateM.bind, tinyRoundModel_run false s ready,
        Bool.false_eq_true, ↓reduceIte] at success
      exact ih s ready success
    · simp only [sail, Bind.bind, EStateM.bind, tinyRoundModel_run true s ready,
        Bool.true_eq, ↓reduceIte] at success
      exact ih t tReady success
  | bump site next ih =>
    simp only [sail, Bind.bind, EStateM.bind, occLabel_run] at success
    exact ih (bumpState site s) ready success
  | choose site generator h next ih =>
    obtain ⟨a, ha⟩ := hDraw.undef_pure generator h (nextLabel site s) (bumpState site s)
    simp only [sail, Bind.bind, EStateM.bind, occLabel_run, ha] at success
    exact ih a (bumpState site s) ready success
  | fpException except fpcr next ih =>
    cases hx : FPProcessException except fpcr s with
    | error e t => simp only [sail, Bind.bind, EStateM.bind, hx, reduceCtorEq] at success
    | ok a t =>
      simp only [sail, Bind.bind, EStateM.bind, hx] at success
      exact ih t (processException_config except fpcr s t ready hx) success
  | raise e => cases success

@[simp] theorem sail_pure {α : Type} (x : α) :
    sail (.pure x : Effects α) = (Pure.pure x : SailM α) := rfl

theorem sail_bind_effect
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    {α β : Type} (m : Effects α) (k : α → Effects β) :
    sail (m >>= k) = (sail m >>= fun a => sail (k a)) :=
  sail_bind m k

theorem sail_map_effect
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    {α β : Type} (f : α → β) (m : Effects α) :
    sail (f <$> m) = (f <$> sail m) := by
  rw [show f <$> m = (m >>= fun a => Effects.pure (f a)) from rfl, sail_bind_effect]
  funext s
  simp only [Functor.map, EStateM.map]
  cases h : sail m s <;> simp only [Bind.bind, EStateM.bind, sail, h] <;> rfl

theorem sail_if {α : Type} (p : Prop) [Decidable p] (yes no : Effects α) :
    sail (if p then yes else no) = if p then sail yes else sail no := by
  split <;> rfl

@[simp] theorem sail_alternateFP : sail alternateFP = alternateModel := by
  funext s
  cases h : alternateModel s <;> simp only [alternateFP, sail, Bind.bind, EStateM.bind, h] <;> rfl

@[simp] theorem sail_signal (except : FPExc) (fpcr : BitVec 64) :
    sail (signal except fpcr) = FPProcessException except fpcr := by
  funext s
  cases h : FPProcessException except fpcr s with
  | ok a t => cases a; simp only [signal, sail, Bind.bind, EStateM.bind, h]; rfl
  | error e t => simp only [signal, sail, Bind.bind, EStateM.bind, h]

@[simp] theorem sail_ask (control : ControlQuery) : sail (ask control) = control.model := by
  funext s
  cases h : control.model s <;> simp only [ask, sail, Bind.bind, EStateM.bind, h] <;> rfl

@[simp] theorem sail_markUnderflow : sail markUnderflow = ufcModel := by
  funext s; rfl

@[simp] theorem sail_markTinyRound (fpexc : Bool) :
    sail (markTinyRound fpexc) = tinyRoundModel fpexc := by
  funext s
  cases h : tinyRoundModel fpexc s with
  | error e t => simp only [markTinyRound, sail, Bind.bind, EStateM.bind, h]
  | ok a t => cases a; simp only [markTinyRound, sail, Bind.bind, EStateM.bind, h] <;> rfl

@[simp] theorem sail_sample
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    {α : Type} (site : Nat) (generator : Undef α) (pureDraw : generator.Safe) :
    sail (sample site generator pureDraw) =
      (do let label ← occLabel site; generator.run label) := by
  funext s
  obtain ⟨v, hv⟩ := hDraw.undef_pure generator pureDraw (nextLabel site s) (bumpState site s)
  simp only [sample, sail, Bind.bind, EStateM.bind, occLabel_run, hv] <;> rfl

def Returns {α : Type} (m : Effects α) (p : α → Prop) : Prop :=
  match m with
  | .pure x => p x
  | .alternate k => ∀ b, Returns (k b) p
  | .query _ k => ∀ b, Returns (k b) p
  | .ufc k | .tinyRound _ k | .bump _ k | .fpException _ _ k => Returns k p
  | .choose _ _ _ k => ∀ v, Returns (k v) p
  | .raise _ => True

def refineResult {α : Type} {p : α → Prop}
    (m : Effects α) (h : m.Returns p) : Effects {a : α // p a} :=
  match m with
  | .pure x => .pure ⟨x, h⟩
  | .alternate k => .alternate (fun b => refineResult (k b) (h b))
  | .query q k => .query q (fun b => refineResult (k b) (h b))
  | .ufc k => .ufc (refineResult k h)
  | .tinyRound fpexc k => .tinyRound fpexc (refineResult k h)
  | .bump site k => .bump site (refineResult k h)
  | .choose site generator choice k =>
    .choose site generator choice (fun v => refineResult (k v) (h v))
  | .fpException except fpcr k => .fpException except fpcr (refineResult k h)
  | .raise e => .raise e

theorem refineResult_bind {α β : Type} {p : α → Prop} (m : Effects α)
    (h : m.Returns p) (k : α → Effects β) :
    (refineResult m h >>= fun x => k x.val) = (m >>= k) := by
  induction m with
  | pure a => rfl
  | alternate next ih => exact congrArg alternate (funext fun a => ih a (h a))
  | query q next ih => exact congrArg (query q) (funext fun a => ih a (h a))
  | ufc next ih => exact congrArg ufc (ih h)
  | tinyRound fpexc next ih => exact congrArg (tinyRound fpexc) (ih h)
  | bump site next ih => exact congrArg (bump site) (ih h)
  | choose site generator choice next ih =>
    exact congrArg (choose site generator choice) (funext fun a => ih a (h a))
  | fpException except fpcr next ih => exact congrArg (fpException except fpcr) (ih h)
  | raise e => rfl

theorem sail_refineResult_bind
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    {α β : Type} {p : α → Prop} (m : Effects α) (h : m.Returns p)
    (refined : {a : α // p a} → SailM β) (original : α → SailM β)
    (same : ∀ a, refined a = original a.val) :
    ((refineResult m h).sail >>= refined) = (m.sail >>= original) := by
  have forget : ((refineResult m h).sail >>= fun a => (Pure.pure a.val : SailM α)) = m.sail := by
    have eq := congrArg sail (refineResult_bind m h (fun a => (pure a : Effects α)))
    rw [sail_bind_effect, sail_bind_effect] at eq
    change ((refineResult m h).sail >>= fun a => (Pure.pure a.val : SailM α)) =
      (m.sail >>= fun a => (Pure.pure a : SailM α)) at eq
    simpa only [bind_pure] using eq
  calc
    ((refineResult m h).sail >>= refined) =
        ((refineResult m h).sail >>= fun a => original a.val) :=
      congrArg ((refineResult m h).sail >>= ·) (funext same)
    _ = (((refineResult m h).sail >>= fun a => (Pure.pure a.val : SailM α)) >>= original) := by
      simp only [bind_assoc, pure_bind]
    _ = (m.sail >>= original) := congrArg (· >>= original) forget

theorem returns_bind {α β : Type} {m : Effects α} {k : α → Effects β}
    {p : α → Prop} {q : β → Prop} (h : m.Returns p) (after : ∀ a, p a → (k a).Returns q) :
    (m >>= k).Returns q := by
  induction m with
  | pure a => exact after a h
  | alternate next ih => exact fun b => ih b (h b)
  | query q next ih => exact fun b => ih b (h b)
  | ufc next ih => exact ih h
  | tinyRound fpexc next ih => exact ih h
  | bump site next ih => exact ih h
  | choose site generator choice next ih => exact fun x => ih x (h x)
  | fpException except fpcr next ih => exact ih h
  | raise e => trivial

theorem returns_all {α : Type} (m : Effects α) : m.Returns (fun _ => True) := by
  induction m <;> simp only [Returns] <;> assumption

end Effects
end IsaWitness.ModelIface.Decode.FormsStep.FpEffects
