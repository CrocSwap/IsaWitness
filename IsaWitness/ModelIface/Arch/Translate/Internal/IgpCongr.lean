/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr.Rest2
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Translate.Equiv

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Translation queries are unchanged by S1Translate's `InGuardedPage` write

S1Translate records the guarded-page bit (`s'.regs = Register.InGuardedPage.set g s.regs`). Every
query the
translation re-evaluates afterwards (regime, stage-1 enables, TTW parameters, TxSZ / PA-size bounds,
cache
enables, debug-exception queries, security state) commutes with that write:
`IgpKeepAuto.ArmFull.Functions.f`
proves `IgpKeep (f args)`, i.e. `f args {s with regs := InGuardedPage.set g s.regs}` is `f args s`
with the
write applied to its final state. `runVal_igp` turns that into value equality. The lemmas are
generated
(`Kit.Closure.WKeep`, `#prop_gen`), callees included; nothing here is driven or hand-proved.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep

set_option Elab.async false

namespace IsaWitness.Std.Translate.IgpCongr
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
include hIgp
/-- The value of a query commuting with the `InGuardedPage` write is the same before and after it.
  -/
theorem runVal_igp {α : Type} {p : SailM α} (h : IgpKeep p) (g : Bool) (s : State) :
    runVal p { s with regs := Register.InGuardedPage.set g s.regs } = runVal p s := by
  have h2 := (wKeep_iff Register.InGuardedPage p).1 ((IgpKeep.iff p).1 h) g s
  unfold W at h2
  unfold runVal
  rw [h2]
  cases p s <;> rfl

/-- The whole result: the write commutes past the query. -/
theorem run_igp {α : Type} {p : SailM α} (h : IgpKeep p) (g : Bool) (s : State) :
    p { s with regs := Register.InGuardedPage.set g s.regs } =
      mapFin (W Register.InGuardedPage g) (p s) :=
  run_eq Register.InGuardedPage ((IgpKeep.iff p).1 h) g s

example (r : Regime) (va : BitVec 64) (g : Bool) (s : State) :
    runVal (AArch64_GetS1TTWParams r SecurityState.SS_NonSecure va)
        { s with regs := Register.InGuardedPage.set g s.regs } =
      runVal (AArch64_GetS1TTWParams r SecurityState.SS_NonSecure va) s :=
  runVal_igp (IgpKeepAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _) g s

end IsaWitness.Std.Translate.IgpCongr
