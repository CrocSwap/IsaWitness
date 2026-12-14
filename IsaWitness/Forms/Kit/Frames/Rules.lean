module
public import IsaWitness.Forms.Kit.Raises.Rules

/-!
# Frame-preservation rules for the kit control heads (cycle-design S3 V2: per-form `framesOk`)

The `Prog.FramesOK` counterparts of the raise-kind / draw-safety / call-kind / write-footprint
rules: one lemma per `Prog` constructor and one per kit control head. Only `setRegs` has a side
condition (`∀ s, fp.Frames (g s)`); control heads do not write registers.
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Frames.Rules
public section

/-! ### General frame lemmas for BTI registers -/

theorem bTypeNext_frames (v : BitVec 2) :
    Footprint.Frames [.field .BTypeNext] (Model.Register.BTypeNext.set v) := by
  intro r
  cases r
  rfl

theorem bTypeCompatible_frames (v : Bool) :
    Footprint.Frames [.field .BTypeCompatible] (Model.Register.BTypeCompatible.set v) := by
  intro r
  cases r
  rfl

/-! ### One lemma per `Prog` constructor -/

theorem done : Prog.FramesOK .done := .done
theorem setRegs {g fp} {k : Prog} (hf : ∀ s, fp.Frames (g s)) (h : k.FramesOK) :
    (Prog.setRegs g fp k).FramesOK := .setRegs hf h
theorem bump {site} {k : Prog} (h : k.FramesOK) : (Prog.bump site k).FramesOK := .bump h
theorem skip {ks} {k : Prog} (h : k.FramesOK) : (Prog.skip ks k).FramesOK := .skip h
theorem peek {α : Type} {f : Model.Regs → α} {k : α → Prog} (h : ∀ v, (k v).FramesOK) :
    (Prog.peek f k).FramesOK := .peek h
theorem choose {α : Type} {site} {u : Undef α} {k : α → Prog} (h : ∀ v, (k v).FramesOK) :
    (Prog.choose site u k).FramesOK := .choose h
theorem test {c} {t e : Prog} (ht : t.FramesOK) (he : e.FramesOK) :
    (Prog.test c t e).FramesOK := .test ht he
theorem call {α : Type} {c : State → Call α} {k : α → Prog} (h : ∀ v, (k v).FramesOK) :
    (Prog.call c k).FramesOK := .call h
theorem raise {e} : (Prog.raise e).FramesOK := .raise

theorem closed : SimdControlFacts.ControlClosed (fun p => Prog.FramesOK p) :=
  ⟨fun ht he => .test ht he, fun h => .bump h⟩

/-! ### Kit control heads -/

theorem askEL2 {k : Bool → Prog} (h : ∀ b, (k b).FramesOK) : (SimdAccess.askEL2 k).FramesOK :=
  SimdControlFacts.askEL2 closed h
theorem askHost {k : Bool → Prog} (h : ∀ b, (k b).FramesOK) : (SimdAccess.askHost k).FramesOK :=
  SimdControlFacts.askHost closed h
theorem askFullA64 {k : Bool → Prog} (h : ∀ b, (k b).FramesOK) :
    (SimdAccess.askFullA64 k).FramesOK :=
  SimdControlFacts.askFullA64 closed h
theorem askEL0Mode {k : Bool → Prog} (h : ∀ b, (k b).FramesOK) :
    (VectorEnable.askEL0Mode k).FramesOK :=
  SimdControlFacts.askEL0Mode closed h
theorem queryMode (stream : Bool) {k : Bool → Prog} (h : ∀ b, (k b).FramesOK) :
    (VectorEnable.queryMode stream k).FramesOK :=
  SimdControlFacts.queryMode closed stream h
theorem askEnabled {k : Bool → Prog} (h : ∀ b, (k b).FramesOK) :
    (VectorEnable.askEnabled k).FramesOK :=
  SimdControlFacts.askEnabled closed h
theorem lengthSetup (stream : Bool) {p : Prog} (h : p.FramesOK) :
    (SimdLength.lengthSetup stream p).FramesOK :=
  SimdControlFacts.lengthSetup closed stream h
theorem fpTrap (el : BitVec 2) : (SimdAccess.fpTrap el).FramesOK :=
  .call fun _ => .done
theorem undef : (Prog.raise (fun _ => .Error_Undefined ())).FramesOK := .raise
theorem streamingTrap : SimdAccess.streamingTrap.FramesOK :=
  IsaWitness.Forms.Kit.Raises.Facts.streamingTrap closed (fun _ => by
    unfold SimdAccess.enterStreamingTrap
    exact .choose fun _ => .choose fun _ => .choose fun _ => .call fun _ => .done)
theorem checkEL3 {p : Prog} (h : p.FramesOK) : (SimdAccess.checkEL3 p).FramesOK :=
  SimdControlFacts.checkEL3 closed h fpTrap undef
theorem checkCptr {p : Prog} (h : p.FramesOK) : (SimdAccess.checkCptr p).FramesOK :=
  IsaWitness.Forms.Kit.Raises.Facts.checkCptr closed h fpTrap undef
theorem checkFpen {p : Prog} (h : p.FramesOK) : (SimdAccess.checkFpen p).FramesOK :=
  IsaWitness.Forms.Kit.Raises.Facts.checkFpen closed h fpTrap undef
theorem checkStreaming {p : Prog} (h : p.FramesOK) : (SimdAccess.checkStreaming p).FramesOK :=
  IsaWitness.Forms.Kit.Raises.Facts.checkStreaming closed h streamingTrap
theorem checkAdvSimd {p : Prog} (h : p.FramesOK) : (SimdAccess.checkAdvSimd p).FramesOK :=
  checkFpen (checkStreaming h)
theorem bumps (sites : List Nat) {p : Prog} (h : p.FramesOK) :
    (sites.foldr Prog.bump p).FramesOK :=
  closed.bumps sites h

theorem eodW {p : Prog} (bti : Bool) (h : p.FramesOK) : (EodCases.eodW bti p).FramesOK := by
  cases bti
  · exact h
  · exact .test (.call fun _ => h) h

theorem cuStep (site : Nat) (overlap bti : Bool) (k : Bool → Prog) (h : ∀ b, (k b).FramesOK) :
    (LdstKit.ExclStoreCU.cuStep site overlap bti k).FramesOK := by
  cases overlap
  · exact h false
  · unfold LdstKit.ExclStoreCU.cuStep
    refine .choose fun rank => ?_
    cases LdstKit.pairAction rank <;> first | exact h _ | exact eodW bti .raise

theorem rangeProgram {α : Type} (count : Nat) (step : Nat → α → (α → Prog) → Prog) (accum : α)
    (next : α → Prog) (each : ∀ i a k, (∀ v, (k v).FramesOK) → (step i a k).FramesOK)
    (finish : ∀ a, (next a).FramesOK) :
    (RangeTransfer.program count step accum next).FramesOK :=
  RangeTransfer.program_property (fun p => p.FramesOK) count step accum next each finish

theorem thenProg {p q : Prog} (hp : p.FramesOK) (hq : q.FramesOK) :
    (IsaWitness.Forms.Impl.Prog.thenProg p q).FramesOK := by
  induction hp with
  | done => exact hq
  | setRegs hf _ ih => exact .setRegs hf ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

end
end IsaWitness.Forms.Kit.Frames.Rules
