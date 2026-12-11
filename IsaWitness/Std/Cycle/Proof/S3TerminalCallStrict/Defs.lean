/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Schema
public import IsaWitness.Std.Base.Memory.Call
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

/-!
# S3: terminal calls, strict form (a `Term` call is only ever the last call)

`Prog.ViewQuietTS R Term` is `S3TerminalCall.Prog.ViewQuietT` with one change in the call clause: a call either has
no instance satisfying `Term` (and keeps the strong mode), or every instance satisfies `Term` and only `Prog.Late`
suffixes follow. So `hCall` receives `¬ Term c` and never has to keep the strong invariant across a terminal-kind call
(MSR DAIF / DIT / SSBS / TCO: such a write changes entry reads, so `ExecInvW` cannot hold after it).

Used by `S3PartTaken` Gap 11 (`sysCalls` / `sysCallsT`, boss 6940). Built next to `S3TerminalCall` (modsys) per
rule 7; the induction is a copy of `prog_runOK_quietT_args` with the non-terminal call case taking `¬ Term`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std

public section

/-- Every register update avoids `R` unless a late suffix follows it; a call either never satisfies `Term` and keeps
the strong mode, or always satisfies `Term` and only late suffixes follow it (a `Term` call is never mid-program). -/
def Prog.ViewQuietTS (R : List Loc) (Term : ∀ {α : Type}, Call α → Prop) : Prog → Prop
  | .done => True
  | .setRegs _ fp _ k => ((∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) ∧ Prog.ViewQuietTS R Term k) ∨ k.Late
  | .bump _ k => Prog.ViewQuietTS R Term k
  | .skip _ k => Prog.ViewQuietTS R Term k
  | .peek _ k => ∀ v, Prog.ViewQuietTS R Term (k v)
  | .choose _ _ k => ∀ v, Prog.ViewQuietTS R Term (k v)
  | .test _ t e => Prog.ViewQuietTS R Term t ∧ Prog.ViewQuietTS R Term e
  | .call c k => ((∀ s, ¬ Term (c s)) ∧ ∀ v, Prog.ViewQuietTS R Term (k v)) ∨ ((∀ s, Term (c s)) ∧ ∀ v, (k v).Late)
  | .raise _ => True

namespace Prog.ViewQuietTS
variable {R : List Loc} {Term : ∀ {α : Type}, Call α → Prop}

end Prog.ViewQuietTS

end

end IsaWitness.Std

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

end

end IsaWitness.Std.Cycle.Proof
