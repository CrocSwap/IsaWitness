/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-! Definitions of `IsaWitness.Std.Cycle.Proof.S3TerminalCall` (H6 split). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std
public section
/-- Every register update avoids `R` unless a late suffix follows it, and every call keeps the strong mode unless it
satisfies `Term` and only late suffixes follow it. -/
def Prog.ViewQuietT (R : List Loc) (Term : ∀ {α : Type}, Call α → Prop) : Prog → Prop
  | .done => True
  | .setRegs _ fp _ k => ((∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) ∧ Prog.ViewQuietT R Term k) ∨ k.Late
  | .bump _ k => Prog.ViewQuietT R Term k
  | .skip _ k => Prog.ViewQuietT R Term k
  | .peek _ k => ∀ v, Prog.ViewQuietT R Term (k v)
  | .choose _ _ k => ∀ v, Prog.ViewQuietT R Term (k v)
  | .test _ t e => Prog.ViewQuietT R Term t ∧ Prog.ViewQuietT R Term e
  | .call c k => (∀ v, Prog.ViewQuietT R Term (k v)) ∨ ((∀ s, Term (c s)) ∧ ∀ v, (k v).Late)
  | .raise _ => True

namespace Prog.ViewQuietT
variable {R : List Loc} {Term : ∀ {α : Type}, Call α → Prop}
end Prog.ViewQuietT
end
end IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
end
end IsaWitness.Std.Cycle.Proof
