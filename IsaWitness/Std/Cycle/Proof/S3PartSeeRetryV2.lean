/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3PartStmts

/-!
# (d-see) SEE retry resolution, version 2 (decision 234)

`PartSeeRetry` asks that every `Error_See` retry re-decode to a witnessed form above the raiser
(`classifyAbove ≠ none`). That is false in the model. The retry of some SEE-raising encodings has no decode clause
above the raiser: for example the AdvSIMD shift-narrow and fixed-point conversion forms at `immh = 0` with no
allocated modified-immediate encoding, or `MSR (immediate)` at `op1 = 0`, `op2 ∈ {0, 1, 2}`, `CRm ≠ 0`. Then the
retried `__DecodeA64` reaches its group's final clause, `__ArmCertEndOfDecode (); sailThrow (Error_Undefined ())`
(`__DecodeA64_BranchExcSys`, `__DecodeA64_DataProcFPSIMD__seg15`).

`PartSeeRetryV2` keeps `PartSeeRetry`'s conclusion as arm (a) and adds arm (b), "no target": `classifyAbove` is
`none`, the post-SEE state is not halted and is execute-ready, and the retried decode is exactly that group tail.
`__DecodeExecute` retries once only, and an exception escaping the retry is handled by `__InstructionExecute`
(UNDEFINED becomes `AArch64_UndefinedFault`).

Arm (a) still requires that the retried form raises no further `Error_See`. An exhaustive check of every reachable
SEE-raising encoding found no second `Error_See`.

Arm (c) (decision 241) covers the two AUTIA/AUTIB selector words of the HINT space, `0xD50321BF` and `0xD50321FF`.
They raise `Error_See` at SEE 63 / 65. The re-decode reaches the HINT clause (SEE 104), but in one of its reserved
cubes, so `classifyAbove` is `none`. The model's outcome is the unallocated hint: the clause draws its hint operation
(site 4018), runs end-of-decode and ends the instruction.

`PartSeeRetry` itself is not satisfiable (the arm (b) encodings above are reachable), so no bridge from it is
stated.

`classifyAbove` returns `none` when the inventory omits the retry target. `S3HypBase.witnessed` covers only the form
`classifyForm` picks. The premise `WitnessedRetry` (decision 236, an `S3HypBase` amendment beside `witnessed`) covers
the one retry: the form above the first form's `SEE` index is witnessed too.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **AMENDMENT (decision 236)**: for every fetched word, the re-decode target of its first form (the first form above
that form's `SEE` index) is witnessed. Same shape as `S3HypBase.witnessed`. -/
def WitnessedRetry (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop :=
  ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
    ∀ pa a g p, alt.outcome = .ok pa a g p →
      ∀ f0 f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f0 →
        classifyFormAbove f0.seeIndex (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f →
          (inv f).isSome

/-- **(d-see) SEE retry resolution, V2** (decisions 234, 236, 241). As `PartSeeRetry`, with a second arm for a retry
that finds no decode clause above the raiser (`classifyAbove` is `none` and the retried `__DecodeA64` is
`__ArmCertEndOfDecode ()` followed by `Error_Undefined`), and a third for the two AUTIA/AUTIB selector words (the
retried decode is the unallocated hint). -/
def PartSeeRetryV2 : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor), S3Hyp inv s c acc → WitnessedRetry inv s c acc →
    ∀ sF sX drawn w (d0 : DecodedForm inv), ReachExec s sF sX drawn w → classify inv w = some d0 →
    ∀ (c0 : Case d0.witness.spec.Fields), c0 ∈ d0.witness.spec.cases → c0.ctx.Holds sX.regs →
    ∀ e s1, (c0.prog real d0.fields).run sX = .error (.User e) s1 → IsSEE e = true →
      (∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
        classifyAbove inv (Register.SEE.get s1.regs) w = some d ∧
        cs ∈ d.witness.spec.cases ∧ cs.ctx.Holds s1.regs ∧
        UserReady d.form s1 ∧ Halted () s1 = .ok false s1 ∧
        CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
        (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
          (cs.prog real d.fields).run s1 ∧
        (∀ e' t', (cs.prog real d.fields).run s1 = .error (.User e') t' → IsSEE e' = false)) ∨
      (classifyAbove inv (Register.SEE.get s1.regs) w = none ∧
        Halted () s1 = .ok false s1 ∧ CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
        (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
          ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) s1) ∨
      ((w = 0xD50321BF#32 ∨ w = 0xD50321FF#32) ∧
        classifyAbove inv (Register.SEE.get s1.regs) w = none ∧
        Halted () s1 = .ok false s1 ∧ CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
        (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
          EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
            (BtiStep.bumpsState [4018] { s1 with regs := Register.SEE.set 104 s1.regs }))

end

end IsaWitness.Std.Cycle.Proof
