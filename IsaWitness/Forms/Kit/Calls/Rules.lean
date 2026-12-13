module
public import IsaWitness.Forms.Kit.Raises.Rules

/-!
# Call-kind rules for the kit control heads (cycle-design S3 V2: per-form `calls_ok`)

The `Prog.Calls` counterparts of the raise-kind and draw-safety rules: one lemma per `Prog`
constructor, and one per kit control head, each from the generic `ControlClosed` facts. Only a
`call` node (or a control head that emits a trap call) has a `CallKind` membership side condition.
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Calls.Rules
public section

/-! ### One lemma per `Prog` constructor -/

theorem done {cs : List CallKind} : Prog.Calls cs .done := .done
theorem setRegs {cs : List CallKind} {g fp} {k : Prog} (h : k.Calls cs) :
    (Prog.setRegs g fp k).Calls cs := .setRegs h
theorem bump {cs : List CallKind} {site} {k : Prog} (h : k.Calls cs) :
    (Prog.bump site k).Calls cs := .bump h
theorem skip {cs : List CallKind} {ks} {k : Prog} (h : k.Calls cs) :
    (Prog.skip ks k).Calls cs := .skip h
theorem peek {cs : List CallKind} {α : Type} {f : Model.Regs → α} {k : α → Prog}
    (h : ∀ v, (k v).Calls cs) : (Prog.peek f k).Calls cs := .peek h
theorem choose {cs : List CallKind} {α : Type} {site} {u : Undef α} {k : α → Prog}
    (h : ∀ v, (k v).Calls cs) : (Prog.choose site u k).Calls cs := .choose h
theorem test {cs : List CallKind} {c} {t e : Prog} (ht : t.Calls cs) (he : e.Calls cs) :
    (Prog.test c t e).Calls cs := .test ht he
theorem call {cs : List CallKind} {α : Type} {c : State → Call α} {k : α → Prog}
    (hc : ∀ s, (c s).kind ∈ cs) (h : ∀ v, (k v).Calls cs) :
    (Prog.call c k).Calls cs := .call hc h
theorem raise {cs : List CallKind} {e} : (Prog.raise e).Calls cs := .raise

theorem closed (cs : List CallKind) : SimdControlFacts.ControlClosed (fun p => Prog.Calls cs p) :=
  ⟨fun ht he => .test ht he, fun h => .bump h⟩

/-! ### Kit control heads -/

theorem askEL2 {cs : List CallKind} {k : Bool → Prog} (h : ∀ b, (k b).Calls cs) :
    (SimdAccess.askEL2 k).Calls cs :=
  SimdControlFacts.askEL2 (closed cs) h
theorem askHost {cs : List CallKind} {k : Bool → Prog} (h : ∀ b, (k b).Calls cs) :
    (SimdAccess.askHost k).Calls cs :=
  SimdControlFacts.askHost (closed cs) h
theorem askFullA64 {cs : List CallKind} {k : Bool → Prog} (h : ∀ b, (k b).Calls cs) :
    (SimdAccess.askFullA64 k).Calls cs :=
  SimdControlFacts.askFullA64 (closed cs) h
theorem askEL0Mode {cs : List CallKind} {k : Bool → Prog} (h : ∀ b, (k b).Calls cs) :
    (VectorEnable.askEL0Mode k).Calls cs :=
  SimdControlFacts.askEL0Mode (closed cs) h
theorem queryMode {cs : List CallKind} (stream : Bool) {k : Bool → Prog}
    (h : ∀ b, (k b).Calls cs) : (VectorEnable.queryMode stream k).Calls cs :=
  SimdControlFacts.queryMode (closed cs) stream h
theorem askEnabled {cs : List CallKind} {k : Bool → Prog} (h : ∀ b, (k b).Calls cs) :
    (VectorEnable.askEnabled k).Calls cs :=
  SimdControlFacts.askEnabled (closed cs) h
theorem lengthSetup {cs : List CallKind} (stream : Bool) {p : Prog} (h : p.Calls cs) :
    (SimdLength.lengthSetup stream p).Calls cs :=
  SimdControlFacts.lengthSetup (closed cs) stream h
theorem fpTrap {cs : List CallKind} (el : BitVec 2) (hf : CallKind.fpAccessTrap ∈ cs) :
    (SimdAccess.fpTrap el).Calls cs :=
  .call (fun _ => hf) (fun _ => .done)
theorem undef {cs : List CallKind} : (Prog.raise (fun _ => .Error_Undefined ())).Calls cs :=
  .raise
theorem streamingTrap {cs : List CallKind} (ht : CallKind.takeException ∈ cs) :
    SimdAccess.streamingTrap.Calls cs :=
  IsaWitness.Forms.Kit.Raises.Facts.streamingTrap (closed cs) (fun _ => by
    unfold SimdAccess.enterStreamingTrap
    exact .choose fun _ => .choose fun _ => .choose fun _ => .call (fun _ => ht) fun _ => .done)
theorem checkEL3 {cs : List CallKind} {p : Prog} (h : p.Calls cs)
    (hf : CallKind.fpAccessTrap ∈ cs) : (SimdAccess.checkEL3 p).Calls cs :=
  SimdControlFacts.checkEL3 (closed cs) h (fun el => fpTrap el hf) undef
theorem checkCptr {cs : List CallKind} {p : Prog} (h : p.Calls cs)
    (hf : CallKind.fpAccessTrap ∈ cs) : (SimdAccess.checkCptr p).Calls cs :=
  IsaWitness.Forms.Kit.Raises.Facts.checkCptr (closed cs) h (fun el => fpTrap el hf) undef
theorem checkFpen {cs : List CallKind} {p : Prog} (h : p.Calls cs)
    (hf : CallKind.fpAccessTrap ∈ cs) : (SimdAccess.checkFpen p).Calls cs :=
  IsaWitness.Forms.Kit.Raises.Facts.checkFpen (closed cs) h (fun el => fpTrap el hf) undef
theorem checkStreaming {cs : List CallKind} {p : Prog} (h : p.Calls cs)
    (ht : CallKind.takeException ∈ cs) : (SimdAccess.checkStreaming p).Calls cs :=
  IsaWitness.Forms.Kit.Raises.Facts.checkStreaming (closed cs) h (streamingTrap ht)
theorem checkAdvSimd {cs : List CallKind} {p : Prog} (h : p.Calls cs)
    (hf : CallKind.fpAccessTrap ∈ cs) (ht : CallKind.takeException ∈ cs) :
    (SimdAccess.checkAdvSimd p).Calls cs :=
  checkFpen (checkStreaming h ht) hf
theorem bumps {cs : List CallKind} (sites : List Nat) {p : Prog} (h : p.Calls cs) :
    (sites.foldr Prog.bump p).Calls cs :=
  (closed cs).bumps sites h

theorem eodW {cs : List CallKind} {p : Prog} (bti : Bool) (h : p.Calls cs)
    (hb : bti = true → CallKind.branchTargetException ∈ cs) : (EodCases.eodW bti p).Calls cs := by
  cases bti
  · exact h
  · exact .test (.call (fun _ => hb rfl) fun _ => h) h

theorem cuStep {cs : List CallKind} (site : Nat) (overlap bti : Bool) (k : Bool → Prog)
    (h : ∀ b, (k b).Calls cs) (hb : bti = true → CallKind.branchTargetException ∈ cs) :
    (LdstKit.ExclStoreCU.cuStep site overlap bti k).Calls cs := by
  cases overlap
  · exact h false
  · unfold LdstKit.ExclStoreCU.cuStep
    refine .choose fun rank => ?_
    cases LdstKit.pairAction rank <;> first | exact h _ | exact eodW bti .raise hb

theorem rangeProgram {cs : List CallKind} {α : Type} (count : Nat)
    (step : Nat → α → (α → Prog) → Prog) (accum : α) (next : α → Prog)
    (each : ∀ i a k, (∀ v, (k v).Calls cs) → (step i a k).Calls cs)
    (finish : ∀ a, (next a).Calls cs) :
    (RangeTransfer.program count step accum next).Calls cs :=
  RangeTransfer.program_property (fun p => p.Calls cs) count step accum next each finish

theorem thenProg {cs : List CallKind} {p q : Prog} (hp : p.Calls cs) (hq : q.Calls cs) :
    (IsaWitness.Forms.Impl.Prog.thenProg p q).Calls cs := by
  induction hp with
  | done => exact hq
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call hc _ ih => exact .call hc ih
  | raise => exact .raise

end
end IsaWitness.Forms.Kit.Calls.Rules
