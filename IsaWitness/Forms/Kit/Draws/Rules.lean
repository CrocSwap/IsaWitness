module
public import IsaWitness.Forms.Kit.Raises.Rules

/-!
# Draw-safety rules for the kit control heads (cycle-design S3 V2: per-form `drawsSafe_ok`)

The `Prog.DrawsSafe` counterparts of the raise-kind rules (`IsaWitness.Forms.Kit.Raises.Rules`):
one lemma per `Prog` constructor, and one per kit control head, each from the generic
`ControlClosed` facts. Only a `choose` node has a side condition (`Undef.Safe`).
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Draws.Rules
public section

/-! ### Purity of the model generators the forms draw from (closed by `rfl`, as
`Forms.ScalarFP.Unpack.fpTypePure`) -/

theorem pure_ExceptionRecord : (Undef.model .ExceptionRecord).Pure := fun _ _ => ⟨_, rfl⟩
theorem pure_PASpace : (Undef.model .PASpace).Pure := fun _ _ => ⟨_, rfl⟩
theorem pure_AccessDescriptor : (Undef.model .AccessDescriptor).Pure := fun _ _ => ⟨_, rfl⟩
theorem pure_FPType : (Undef.model .«FPType»).Pure := fun _ _ => ⟨_, rfl⟩

/-! ### One lemma per `Prog` constructor -/

theorem done : Prog.DrawsSafe .done := trivial
theorem setRegs {g fp} {k : Prog} (h : k.DrawsSafe) : (Prog.setRegs g fp k).DrawsSafe := h
theorem bump {site} {k : Prog} (h : k.DrawsSafe) : (Prog.bump site k).DrawsSafe := h
theorem skip {ks} {k : Prog} (h : k.DrawsSafe) : (Prog.skip ks k).DrawsSafe := h
theorem peek {α : Type} {f : Model.Regs → α} {k : α → Prog} (h : ∀ v, (k v).DrawsSafe) :
    (Prog.peek f k).DrawsSafe := h
theorem choose {α : Type} {site} {u : Undef α} {k : α → Prog} (hu : u.Safe)
    (h : ∀ v, (k v).DrawsSafe) : (Prog.choose site u k).DrawsSafe := ⟨hu, h⟩
theorem test {c} {t e : Prog} (ht : t.DrawsSafe) (he : e.DrawsSafe) :
    (Prog.test c t e).DrawsSafe := ⟨ht, he⟩
theorem call {α : Type} {c : State → Call α} {k : α → Prog} (h : ∀ v, (k v).DrawsSafe) :
    (Prog.call c k).DrawsSafe := h
theorem raise {e} : (Prog.raise e).DrawsSafe := trivial

theorem closed : SimdControlFacts.ControlClosed (fun p => Prog.DrawsSafe p) :=
  ⟨fun ht he => test ht he, fun h => bump h⟩

/-! ### Kit control heads -/

theorem askEL2 {k : Bool → Prog} (h : ∀ b, (k b).DrawsSafe) : (SimdAccess.askEL2 k).DrawsSafe :=
  SimdControlFacts.askEL2 closed h
theorem askHost {k : Bool → Prog} (h : ∀ b, (k b).DrawsSafe) :
    (SimdAccess.askHost k).DrawsSafe :=
  SimdControlFacts.askHost closed h
theorem askFullA64 {k : Bool → Prog} (h : ∀ b, (k b).DrawsSafe) :
    (SimdAccess.askFullA64 k).DrawsSafe :=
  SimdControlFacts.askFullA64 closed h
theorem askEL0Mode {k : Bool → Prog} (h : ∀ b, (k b).DrawsSafe) :
    (VectorEnable.askEL0Mode k).DrawsSafe :=
  SimdControlFacts.askEL0Mode closed h
theorem queryMode (stream : Bool) {k : Bool → Prog} (h : ∀ b, (k b).DrawsSafe) :
    (VectorEnable.queryMode stream k).DrawsSafe :=
  SimdControlFacts.queryMode closed stream h
theorem askEnabled {k : Bool → Prog} (h : ∀ b, (k b).DrawsSafe) :
    (VectorEnable.askEnabled k).DrawsSafe :=
  SimdControlFacts.askEnabled closed h
theorem lengthSetup (stream : Bool) {p : Prog} (h : p.DrawsSafe) :
    (SimdLength.lengthSetup stream p).DrawsSafe :=
  SimdControlFacts.lengthSetup closed stream h
theorem fpTrap (el : BitVec 2) : (SimdAccess.fpTrap el).DrawsSafe := fun _ => trivial
theorem undef : (Prog.raise (fun _ => .Error_Undefined ())).DrawsSafe := trivial
theorem streamingTrap : SimdAccess.streamingTrap.DrawsSafe :=
  IsaWitness.Forms.Kit.Raises.Facts.streamingTrap closed (fun _ => by
    unfold SimdAccess.enterStreamingTrap
    exact choose pure_ExceptionRecord fun _ => choose pure_PASpace fun _ =>
      choose trivial fun _ => call fun _ => done)
theorem checkEL3 {p : Prog} (h : p.DrawsSafe) : (SimdAccess.checkEL3 p).DrawsSafe :=
  SimdControlFacts.checkEL3 closed h fpTrap undef
theorem checkCptr {p : Prog} (h : p.DrawsSafe) : (SimdAccess.checkCptr p).DrawsSafe :=
  IsaWitness.Forms.Kit.Raises.Facts.checkCptr closed h fpTrap undef
theorem checkFpen {p : Prog} (h : p.DrawsSafe) : (SimdAccess.checkFpen p).DrawsSafe :=
  IsaWitness.Forms.Kit.Raises.Facts.checkFpen closed h fpTrap undef
theorem checkStreaming {p : Prog} (h : p.DrawsSafe) : (SimdAccess.checkStreaming p).DrawsSafe :=
  IsaWitness.Forms.Kit.Raises.Facts.checkStreaming closed h streamingTrap
theorem checkAdvSimd {p : Prog} (h : p.DrawsSafe) : (SimdAccess.checkAdvSimd p).DrawsSafe :=
  checkFpen (checkStreaming h)
theorem bumps (sites : List Nat) {p : Prog} (h : p.DrawsSafe) :
    (sites.foldr Prog.bump p).DrawsSafe :=
  closed.bumps sites h

theorem eodW {p : Prog} (bti : Bool) (h : p.DrawsSafe) : (EodCases.eodW bti p).DrawsSafe := by
  cases bti
  · exact h
  · exact test (call fun _ => h) h

theorem cuStep (site : Nat) (overlap bti : Bool) (k : Bool → Prog) (h : ∀ b, (k b).DrawsSafe) :
    (LdstKit.ExclStoreCU.cuStep site overlap bti k).DrawsSafe := by
  cases overlap
  · exact h false
  · unfold LdstKit.ExclStoreCU.cuStep
    refine choose (by simp (config := {decide := true}) [Undef.Safe]) fun rank => ?_
    cases LdstKit.pairAction rank <;> first | exact h _ | exact eodW bti raise

theorem rangeProgram {α : Type} (count : Nat) (step : Nat → α → (α → Prog) → Prog) (accum : α)
    (next : α → Prog) (each : ∀ i a k, (∀ v, (k v).DrawsSafe) → (step i a k).DrawsSafe)
    (finish : ∀ a, (next a).DrawsSafe) : (RangeTransfer.program count step accum next).DrawsSafe :=
  RangeTransfer.program_property (fun p => p.DrawsSafe) count step accum next each finish

theorem thenProg {p q : Prog} (hp : p.DrawsSafe) (hq : q.DrawsSafe) :
    (IsaWitness.Forms.Impl.Prog.thenProg p q).DrawsSafe := by
  induction p with
  | done => exact hq
  | setRegs _ _ _ ih => exact ih hp
  | bump _ _ ih => exact ih hp
  | skip _ _ ih => exact ih hp
  | peek _ _ ih => exact fun v => ih v (hp v)
  | choose _ _ _ ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
  | test _ _ _ iht ihe => exact ⟨iht hp.1, ihe hp.2⟩
  | call _ _ ih => exact fun v => ih v (hp v)
  | raise _ => exact trivial

end
end IsaWitness.Forms.Kit.Draws.Rules
