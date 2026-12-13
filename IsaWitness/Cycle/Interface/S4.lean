/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.Outcome

@[expose] public noncomputable section

/-! # Cycle.S4: foundational (statements only; text verbatim from the signed-statement reference
set, theorems restated as `Prop`s). -/

set_option autoImplicit false

-- source: new-card/SignedProps.lean (l4-fidelity thin draft)
namespace IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

/-- Outcome of `__FetchInstr pc` at EL0 AArch64 given a stage-1 translation configuration `c`. -/
inductive FetchOutcome (s : State) (pc : BitVec 64) (c : Translate.Cfg) (acc : AccessDescriptor) :
    Prop where
  /-- Translation succeeded: returns `(.__A64, w)` where `w` is the 4-byte little-endian word at the
translated PA, descriptor updates (if any) are applied to `t.mem`, and `InGuardedPage` records
the leaf's guarded-page bit `gp`
  (AMENDMENT D808, Doug-approved 2026-12-13: was `g`, the nG binder). -/
  | ok (w : BitVec 32) (t : State)
      (hrun : __FetchInstr pc s = .ok (.__A64, w) t)
      (haligned : pc.extractLsb' 0 2 = 0#2)
      (halt : ∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
          pc).alts,
        ∃ pa a nG gp, alt.outcome = .ok pa a nG gp ∧
          t.mem = Translate.applyUpdate c.ee s.mem alt.update ∧
          w = readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa ∧
          Register.InGuardedPage.get t.regs = gp)
      (htags : t.tags = s.tags)
      (hchoice : t.choiceState = s.choiceState)
  /-- Fetch raised an architectural exception (PC alignment, instruction abort with syndrome, or
illegal execution state), classified by S6. -/
  | exc (cls : ExceptionClass) (t : State)
      (hrun : __FetchInstr pc s = .error (.User (.Error_ExceptionTaken ())) t)
      (hout : ExceptionOutcomeFrom fetchEntryFp cls s t)
      (hcls : cls = .instrAbort ∨ cls = .alignment ∨ cls = .otherSync)

/-- **S4 (Instruction fetch).** Under `UserReadyCycle s`, parameterized by `htr :
FetchTranslationOutcome`: * when `htr` is `.mapped`, `__FetchInstr pc` returns the A64 word at
the translated PA (or raises `.alignment` if PC is misaligned); * when `htr` is `.fault k lvl`,
`__FetchInstr pc` raises `.instrAbort` (or `.alignment` if
PC is misaligned first), classified by S6; * never hits a model error or halt. -/
def s4_fetchInstr_stmt : Prop :=
  ∀
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (hready : UserReadyCycle s)
    (syncCfg : UserView.CycleSynchronousEntryConfig s.regs)
    -- S3/S4 hacc amended by Doug 2026-12-09: output state free (ifetchAcc s = some acc).
    (hacc : ifetchAcc s = some acc)
    (htr : FetchTranslationOutcome s s.regs._PC c acc)
    -- AMENDMENT D808 (Doug-approved 2026-12-13), as signed S3 Hyp hnoIllegal:
    (hil : s.regs.PSTATE.IL = 0#1)
    -- AMENDMENT S4-H5, as signed S3 Hyp noResidual (a faulting walk may set AF: oracle choice):
    (hnoRes : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
      s.regs._PC).residuals = []),
    FetchOutcome s s.regs._PC c acc ∧
    ((∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
        alt.outcome = .fault k lvl) →
      s.regs._PC.extractLsb' 0 2 = 0#2 →
      ∃ t, __FetchInstr s.regs._PC s = .error (.User (.Error_ExceptionTaken ())) t ∧
        ExceptionOutcomeFrom fetchEntryFp .instrAbort s t)

end IsaWitness.Std.Cycle
