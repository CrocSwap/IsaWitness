/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.S3.Scope

@[expose] public section

/-! # Cycle.S3.V2: foundational (statements only; text verbatim from the
signed-statement reference set, theorems restated as `Prop`s). -/

set_option autoImplicit false

-- source: IsaWitness/Std/Cycle/Proof/S3PartSeeRetryV2.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

/-- **AMENDMENT (decision 236)**: for every fetched word, the re-decode target of its first form
(the first form above
that form's `SEE` index) is witnessed. Same shape as `S3HypBase.witnessed`. -/
def WitnessedRetry (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc :
    ArmFull.AccessDescriptor) : Prop :=
  ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
    ∀ pa a g p, alt.outcome = .ok pa a g p →
      ∀ f0 f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f0 →
        classifyFormAbove f0.seeIndex (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa)
            = some f →
          (inv f).isSome

end IsaWitness.Std.Cycle.Proof

-- source: new-card/S3ThinV2.lean (l4-fidelity thin draft)
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

/-- VERBATIM S3ScopedV2.lean (RetryTailV2). -/
def RetryTailV2 (real : Type) [Sail.SailReal real] (w : BitVec 32) (s1 : State) : Prop :=
  let r := (ArmFull.Functions.__DecodeA64 (real := real) s1.regs._PC.toNat w : ArmFull.SailM Unit)
      s1
  r = ((do ArmFull.Functions.__ArmCertEndOfDecode (); ArmFull.sailThrow (.Error_Undefined ())) :
      ArmFull.SailM Unit) s1 ∨
    ((w = 0xD50321BF#32 ∨ w = 0xD50321FF#32) ∧
      r = EStateM.bind (ArmFull.Functions.__ArmCertEndOfDecode ()) (fun _ =>
          ArmFull.Functions.EndOfInstruction ())
        (BtiStep.bumpsState [4018] { s1 with regs := ArmFull.Register.SEE.set 104 s1.regs }))

/-- VERBATIM S3ScopedV2.lean (RetryEndV2). -/
def RetryEndV2 (w : BitVec 32) (drawn : ArmFull.__InstrEnc × BitVec 32) (e : ArmFull.exception)
    (sX tE t : State) : Prop :=
  (e = .Error_Undefined () ∧
    execHandler drawn.1 drawn.2 e tE = .error (.User (.Error_ExceptionTaken ())) t ∧
    ExceptionOutcomeFrom [] .undefined tE t) ∨
  (e = .Error_ExceptionTaken () ∧
    (((w = 0xD50321BF#32 ∨ w = 0xD50321FF#32) ∧ tE.regs.PSTATE.EL = 0#2 ∧
      EndOfInstructionPost tE t ∧ t.regs.PSTATE.EL = 0#2) ∨
    (∃ cls, ExceptionOutcomeTaken [.bInt .SEE] cls sX tE ∧ SyncEnd tE t)))

/-- VERBATIM S3ScopedV2.lean (NoTargetRetryV2). -/
def NoTargetRetryV2 (real : Type) [Sail.SailReal real] (inv : InventoryWitnesses) (s t : State) :
    Prop :=
  ∃ sF sX drawn w, ∃ (d : DecodedForm inv) (c : Case d.witness.spec.Fields), ∃ e s1 e' tE,
    ReachExec s sF sX drawn w ∧ classify inv w = some d ∧
    c ∈ d.witness.spec.cases ∧ c.ctx.Holds sX.regs ∧
    (c.prog real d.fields).run sX = .error (.User e) s1 ∧ ArmFull.Functions.IsSEE e = true ∧
    classifyAbove inv (ArmFull.Register.SEE.get s1.regs) w = none ∧
    ArmFull.Functions.Halted () s1 = .ok false s1 ∧ RetryTailV2 real w s1 ∧
    (ArmFull.Functions.__DecodeA64 (real := real) s1.regs._PC.toNat w : ArmFull.SailM Unit) s1 =
        .error (.User e') tE ∧
    (ArmFull.Functions.__DecodeExecute (real := real) .__A64 w : ArmFull.SailM Unit) sX = .error
        (.User e') tE ∧
    RetryEndV2 w drawn e' sX tE t

/-- VERBATIM S3ScopedV2.lean (CycleOutcomeV2). -/
def CycleOutcomeV2 (real : Type) [Sail.SailReal real] (inv : InventoryWitnesses) (s t : State) :
    Prop :=
  CycleOutcome real inv s t ∨ NoTargetRetryV2 real inv s t

/-- VERBATIM S3ScopedV2.lean (S3ConclusionV2). -/
def S3ConclusionV2 (real : Type) [Sail.SailReal real] (inv : InventoryWitnesses) (s : State) (c :
    Translate.Cfg)
    (acc : ArmFull.AccessDescriptor) : Prop :=
  (∀ err t, (ArmFull.Functions.__TopLevel (real := real) () : ArmFull.SailM Unit) s ≠ .error err t)
      ∧
  ∃ t : State, (ArmFull.Functions.__TopLevel (real := real) () : ArmFull.SailM Unit) s = .ok () t ∧
    CycleOutcomeV2 real inv s t ∧
    ((∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
        alt.outcome = .fault k lvl) →
      ∃ cls, CycleExc real inv s t cls ∧
        (cls = .instrAbort ∨ cls = .alignment ∨ cls = .irq ∨ cls = .fiq ∨ cls = .serror)) ∧
    EdscrOk t

end IsaWitness.Std.Cycle.Proof

-- source: new-card/S3ThinV2.lean (l4-fidelity thin draft)
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

/-- **Thin S3 V2.** -/
def S3ClassifiedV2G (canon : InventoryWitnesses) (S : ∀ {α : Type}, State → Call α → Prop) : Prop :=
  ∀ (real : Type) [Sail.SailReal real] [Sail.SailReal.Laws real] (inv : InventoryWitnesses) (s :
      State)
    (c : Translate.Cfg) (acc : ArmFull.AccessDescriptor), S3HypFullG canon inv s c acc → CfgScope s
        →
    WitnessedRetry inv s c acc → S3RunScope real S inv s → S3ConclusionV2 real inv s c acc

end IsaWitness.Std.Cycle.Proof
