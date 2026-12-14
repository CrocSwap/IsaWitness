module
public import IsaWitness.Forms.Kit.Raises.Rules

/-!
# Choice-site rules for the kit control heads (D924: per-form `choices_ok`)

The `Prog.ChoiceSites` counterparts of the call-kind rules: one lemma per `Prog` constructor,
and one per kit control head, each from the generic `ControlClosed` facts.
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Choices.Rules
public section

/-! ### One lemma per `Prog` constructor -/

theorem done {cs : List Nat} : Prog.ChoiceSites cs .done := .done
theorem setRegs {cs : List Nat} {g fp} {k : Prog} (h : k.ChoiceSites cs) :
    (Prog.setRegs g fp k).ChoiceSites cs := .setRegs h
theorem bump {cs : List Nat} {site} {k : Prog} (h : k.ChoiceSites cs) :
    (Prog.bump site k).ChoiceSites cs := .bump h
theorem skip {cs : List Nat} {ks} {k : Prog} (h : k.ChoiceSites cs) :
    (Prog.skip ks k).ChoiceSites cs := .skip h
theorem peek {cs : List Nat} {α : Type} {f : Model.Regs → α} {k : α → Prog}
    (h : ∀ v, (k v).ChoiceSites cs) : (Prog.peek f k).ChoiceSites cs := .peek h
theorem choose {cs : List Nat} {α : Type} {site} {u : Undef α} {k : α → Prog}
    (hs : site ∈ cs) (h : ∀ v, (k v).ChoiceSites cs) :
    (Prog.choose site u k).ChoiceSites cs := .choose hs h
theorem test {cs : List Nat} {c} {t e : Prog} (ht : t.ChoiceSites cs) (he : e.ChoiceSites cs) :
    (Prog.test c t e).ChoiceSites cs := .test ht he
theorem call {cs : List Nat} {α : Type} {c : State → Call α} {k : α → Prog}
    (h : ∀ v, (k v).ChoiceSites cs) : (Prog.call c k).ChoiceSites cs := .call h
theorem raise {cs : List Nat} {e} : (Prog.raise e).ChoiceSites cs := .raise

theorem closed (cs : List Nat) :
    SimdControlFacts.ControlClosed (fun p => Prog.ChoiceSites cs p) :=
  ⟨fun ht he => .test ht he, fun h => .bump h⟩

/-! ### Kit control heads -/

theorem askEL2 {cs : List Nat} {k : Bool → Prog} (h : ∀ b, (k b).ChoiceSites cs) :
    (SimdAccess.askEL2 k).ChoiceSites cs :=
  SimdControlFacts.askEL2 (closed cs) h
theorem askHost {cs : List Nat} {k : Bool → Prog} (h : ∀ b, (k b).ChoiceSites cs) :
    (SimdAccess.askHost k).ChoiceSites cs :=
  SimdControlFacts.askHost (closed cs) h
theorem askFullA64 {cs : List Nat} {k : Bool → Prog} (h : ∀ b, (k b).ChoiceSites cs) :
    (SimdAccess.askFullA64 k).ChoiceSites cs :=
  SimdControlFacts.askFullA64 (closed cs) h
theorem askEL0Mode {cs : List Nat} {k : Bool → Prog} (h : ∀ b, (k b).ChoiceSites cs) :
    (VectorEnable.askEL0Mode k).ChoiceSites cs :=
  SimdControlFacts.askEL0Mode (closed cs) h
theorem queryMode {cs : List Nat} (stream : Bool) {k : Bool → Prog}
    (h : ∀ b, (k b).ChoiceSites cs) : (VectorEnable.queryMode stream k).ChoiceSites cs :=
  SimdControlFacts.queryMode (closed cs) stream h
theorem askEnabled {cs : List Nat} {k : Bool → Prog} (h : ∀ b, (k b).ChoiceSites cs) :
    (VectorEnable.askEnabled k).ChoiceSites cs :=
  SimdControlFacts.askEnabled (closed cs) h
theorem lengthSetup {cs : List Nat} (stream : Bool) {p : Prog} (h : p.ChoiceSites cs) :
    (SimdLength.lengthSetup stream p).ChoiceSites cs :=
  SimdControlFacts.lengthSetup (closed cs) stream h
theorem fpTrap {cs : List Nat} (el : BitVec 2) : (SimdAccess.fpTrap el).ChoiceSites cs :=
  .call (fun _ => .done)
theorem undef {cs : List Nat} :
    (Prog.raise (fun _ => .Error_Undefined ())).ChoiceSites cs := .raise
theorem streamingTrap {cs : List Nat} (h721 : 721 ∈ cs) (h137 : 137 ∈ cs) (h6 : 6 ∈ cs) :
    SimdAccess.streamingTrap.ChoiceSites cs :=
  IsaWitness.Forms.Kit.Raises.Facts.streamingTrap (closed cs) (fun _ => by
    unfold SimdAccess.enterStreamingTrap
    exact .choose h721 fun _ => .choose h137 fun _ => .choose h6 fun _ => .call fun _ => .done)
theorem checkEL3 {cs : List Nat} {p : Prog} (h : p.ChoiceSites cs) :
    (SimdAccess.checkEL3 p).ChoiceSites cs :=
  SimdControlFacts.checkEL3 (closed cs) h (fun el => fpTrap el) undef
theorem checkCptr {cs : List Nat} {p : Prog} (h : p.ChoiceSites cs) :
    (SimdAccess.checkCptr p).ChoiceSites cs :=
  IsaWitness.Forms.Kit.Raises.Facts.checkCptr (closed cs) h (fun el => fpTrap el) undef
theorem checkFpen {cs : List Nat} {p : Prog} (h : p.ChoiceSites cs) :
    (SimdAccess.checkFpen p).ChoiceSites cs :=
  IsaWitness.Forms.Kit.Raises.Facts.checkFpen (closed cs) h (fun el => fpTrap el) undef
theorem checkStreaming {cs : List Nat} {p : Prog} (h : p.ChoiceSites cs)
    (h721 : 721 ∈ cs) (h137 : 137 ∈ cs) (h6 : 6 ∈ cs) :
    (SimdAccess.checkStreaming p).ChoiceSites cs :=
  IsaWitness.Forms.Kit.Raises.Facts.checkStreaming (closed cs) h (streamingTrap h721 h137 h6)
theorem checkAdvSimd {cs : List Nat} {p : Prog} (h : p.ChoiceSites cs)
    (h721 : 721 ∈ cs) (h137 : 137 ∈ cs) (h6 : 6 ∈ cs) :
    (SimdAccess.checkAdvSimd p).ChoiceSites cs :=
  checkFpen (checkStreaming h h721 h137 h6)
theorem bumps {cs : List Nat} (sites : List Nat) {p : Prog} (h : p.ChoiceSites cs) :
    (sites.foldr Prog.bump p).ChoiceSites cs :=
  (closed cs).bumps sites h

theorem eodW {cs : List Nat} {p : Prog} (bti : Bool) (h : p.ChoiceSites cs) :
    (EodCases.eodW bti p).ChoiceSites cs := by
  cases bti
  · exact h
  · exact .test (.call fun _ => h) h

theorem cuStep {cs : List Nat} (site : Nat) (overlap bti : Bool) (k : Bool → Prog)
    (h : ∀ b, (k b).ChoiceSites cs) (hs : overlap = true → site ∈ cs) :
    (LdstKit.ExclStoreCU.cuStep site overlap bti k).ChoiceSites cs := by
  cases overlap
  · exact h false
  · unfold LdstKit.ExclStoreCU.cuStep
    refine .choose (hs rfl) fun rank => ?_
    cases LdstKit.pairAction rank <;> first | exact h _ | exact eodW bti .raise

theorem rangeProgram {cs : List Nat} {α : Type} (count : Nat)
    (step : Nat → α → (α → Prog) → Prog) (accum : α) (next : α → Prog)
    (each : ∀ i a k, (∀ v, (k v).ChoiceSites cs) → (step i a k).ChoiceSites cs)
    (finish : ∀ a, (next a).ChoiceSites cs) :
    (RangeTransfer.program count step accum next).ChoiceSites cs :=
  RangeTransfer.program_property (fun p => p.ChoiceSites cs) count step accum next each finish

theorem thenProg {cs : List Nat} {p q : Prog} (hp : p.ChoiceSites cs) (hq : q.ChoiceSites cs) :
    (IsaWitness.Forms.Impl.Prog.thenProg p q).ChoiceSites cs := by
  induction hp with
  | done => exact hq
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose hs _ ih => exact .choose hs ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

end
end IsaWitness.Forms.Kit.Choices.Rules
