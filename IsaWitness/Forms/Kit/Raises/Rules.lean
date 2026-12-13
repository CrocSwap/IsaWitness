module
public import IsaWitness.Forms.Kit.Raises.Data
public import IsaWitness.Forms.Kit.Raises.Facts

/-!
# Raise-kind family rules for the kit control heads (D685/D686)

Each rule says a kit head keeps `Prog.Raises rs` for any allowed list `rs`, given its continuations
do. A head that itself raises takes a premise that the raised kind is in `rs` (only `undefined`
for these heads), so the forms' precise `raiseKinds` work with no superset. Ported from v10
`Cycle.Proof.S3RaisesSimd` / `S3RaisesMore`, there stated at the fixed `allowedKinds`.
Statements are over Base `Prog.Raises`.
-/

open IsaWitness.ModelIface IsaWitness.Std
    IsaWitness.Forms.Impl.SimdControlFacts IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Raises.Rules
public section

variable {rs : List RaiseKind}

theorem closed : ControlClosed (fun p => Prog.Raises rs p) := ⟨Prog.Raises.test, Prog.Raises.bump⟩

/-- The kind every trap of these heads raises. -/
abbrev UndefOK (rs : List RaiseKind) : Prop := RaiseKind.of (.Error_Undefined ()) ∈ rs

theorem undef (hU : UndefOK rs) : Prog.Raises rs (.raise (fun _ => .Error_Undefined ())) :=
  .raise fun _ => hU

theorem askEL2 {k : Bool → Prog} (h : ∀ b, (k b).Raises rs) : (SimdAccess.askEL2 k).Raises rs :=
  SimdControlFacts.askEL2 closed h
theorem askHost {k : Bool → Prog} (h : ∀ b, (k b).Raises rs) : (SimdAccess.askHost k).Raises rs :=
  SimdControlFacts.askHost closed h
theorem askFullA64 {k : Bool → Prog} (h : ∀ b, (k b).Raises rs) :
    (SimdAccess.askFullA64 k).Raises rs :=
  SimdControlFacts.askFullA64 closed h
theorem askEL0Mode {k : Bool → Prog} (h : ∀ b, (k b).Raises rs) :
    (VectorEnable.askEL0Mode k).Raises rs :=
  SimdControlFacts.askEL0Mode closed h
theorem queryMode (stream : Bool) {k : Bool → Prog} (h : ∀ b, (k b).Raises rs) :
    (VectorEnable.queryMode stream k).Raises rs :=
  SimdControlFacts.queryMode closed stream h
theorem askEnabled {k : Bool → Prog} (h : ∀ b, (k b).Raises rs) :
    (VectorEnable.askEnabled k).Raises rs :=
  SimdControlFacts.askEnabled closed h
theorem lengthSetup (stream : Bool) {p : Prog} (h : p.Raises rs) :
    (SimdLength.lengthSetup stream p).Raises rs :=
  SimdControlFacts.lengthSetup closed stream h
theorem fpTrap (el : BitVec 2) : (SimdAccess.fpTrap el).Raises rs := .call (fun _ => .done)
theorem streamingTrap : SimdAccess.streamingTrap.Raises rs :=
  IsaWitness.Forms.Kit.Raises.Facts.streamingTrap closed (fun _ =>
      .choose (fun _ => .choose (fun _ => .choose
    (fun _ => .call (fun _ => .done)))))
theorem checkEL3 (hU : UndefOK rs) {p : Prog} (h : p.Raises rs) :
    (SimdAccess.checkEL3 p).Raises rs :=
  SimdControlFacts.checkEL3 closed h fpTrap (undef hU)
theorem checkCptr (hU : UndefOK rs) {p : Prog} (h : p.Raises rs) :
    (SimdAccess.checkCptr p).Raises rs :=
  IsaWitness.Forms.Kit.Raises.Facts.checkCptr closed h fpTrap (undef hU)
theorem checkFpen (hU : UndefOK rs) {p : Prog} (h : p.Raises rs) :
    (SimdAccess.checkFpen p).Raises rs :=
  IsaWitness.Forms.Kit.Raises.Facts.checkFpen closed h fpTrap (undef hU)
theorem checkStreaming {p : Prog} (h : p.Raises rs) : (SimdAccess.checkStreaming p).Raises rs :=
  IsaWitness.Forms.Kit.Raises.Facts.checkStreaming closed h streamingTrap
theorem checkAdvSimd (hU : UndefOK rs) {p : Prog} (h : p.Raises rs) :
    (SimdAccess.checkAdvSimd p).Raises rs :=
  checkFpen hU (checkStreaming h)
theorem bumps (sites : List Nat) {p : Prog} (h : p.Raises rs) :
    (sites.foldr Prog.bump p).Raises rs :=
  closed.bumps sites h

/-- Raise kinds are monotone in the allowed list. -/
theorem mono {ks ks' : List RaiseKind} (hk : ∀ k ∈ ks, k ∈ ks') {p : Prog} (h : p.Raises ks) :
    p.Raises ks' := by
  induction h with
  | done => exact .done
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise h => exact .raise fun s => hk _ (h s)

theorem eodW {p : Prog} (bti : Bool) (h : p.Raises rs) : (EodCases.eodW bti p).Raises rs := by
  cases bti
  · exact h
  · exact .test (.call fun _ => h) h

/-- The second kind the exclusive-pair `cuStep` raises (with `undefined`). -/
abbrev TakenOK (rs : List RaiseKind) : Prop := RaiseKind.of (.Error_ExceptionTaken ()) ∈ rs

theorem cuStep (hU : UndefOK rs) (hT : TakenOK rs) (site : Nat) (overlap bti : Bool) (k : Bool →
    Prog)
    (h : ∀ b, (k b).Raises rs) : (LdstKit.ExclStoreCU.cuStep site overlap bti k).Raises rs := by
  cases overlap
  · exact h false
  · refine .choose fun rank => ?_
    cases LdstKit.pairAction rank <;>
        first | exact h _ | exact eodW bti (.raise fun _ => hT) | exact eodW bti (undef hU)

theorem rangeProgram {α : Type} (count : Nat) (step : Nat → α → (α → Prog) → Prog) (accum : α)
    (next : α → Prog) (each : ∀ i a k, (∀ v, (k v).Raises rs) → (step i a k).Raises rs)
    (finish : ∀ a, (next a).Raises rs) : (RangeTransfer.program count step accum next).Raises rs :=
  RangeTransfer.program_property (fun p => p.Raises rs) count step accum next each finish

theorem thenProg {p q : Prog} (hp : p.Raises rs) (hq : q.Raises rs) :
    (IsaWitness.Forms.Impl.Prog.thenProg p q).Raises rs := by
  induction hp with
  | done => exact hq
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek fun v => ih v
  | choose _ ih => exact .choose fun v => ih v
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call fun v => ih v
  | raise h => exact .raise h

/-! ### The case layer: any case list, by its `::` / `[]` structure -/

/-- `raises_ok` from the walk: a program whose raises all have a kind in `[]` raises nothing. -/
theorem noRaise {p : Prog} (h : p.Raises []) : p.NoRaise := by
  induction h with
  | done => exact .done
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise hk => exact absurd (hk default) List.not_mem_nil

theorem casesNil {P : Prog → Prop} {F : Type} :
    ∀ c ∈ ([] : List (Case F)), ∀ (real : Type) [Model.SailReal real] (x : F), P (c.prog real x) :=
  fun _ h => absurd h List.not_mem_nil

theorem casesCons {P : Prog → Prop} {F : Type} {a : Case F} {l : List (Case F)}
    (ha : ∀ (real : Type) [Model.SailReal real] (x : F), P (a.prog real x))
    (hl : ∀ c ∈ l, ∀ (real : Type) [Model.SailReal real] (x : F), P (c.prog real x)) :
    ∀ c ∈ a :: l, ∀ (real : Type) [Model.SailReal real] (x : F), P (c.prog real x) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ha
  · exact hl c h

/-- Lawful forms: the statement also binds `[SailReal.Laws real]`. -/
theorem casesNilLaws {P : Prog → Prop} {F : Type} :
    ∀ c ∈ ([] : List (Case F)), ∀ (real : Type) [Model.SailReal real] [Model.SailReal.Laws real]
        (x : F),
      P (c.prog real x) :=
  fun _ h => absurd h List.not_mem_nil

theorem casesConsLaws {P : Prog → Prop} {F : Type} {a : Case F} {l : List (Case F)}
    (ha : ∀ (real : Type) [Model.SailReal real] [Model.SailReal.Laws real] (x : F), P
        (a.prog real x))
    (hl : ∀ c ∈ l, ∀ (real : Type) [Model.SailReal real] [Model.SailReal.Laws real] (x : F),
      P (c.prog real x)) :
    ∀ c ∈ a :: l, ∀ (real : Type) [Model.SailReal real] [Model.SailReal.Laws real] (x : F),
      P (c.prog real x) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ha
  · exact hl c h

end
end IsaWitness.Forms.Kit.Raises.Rules
