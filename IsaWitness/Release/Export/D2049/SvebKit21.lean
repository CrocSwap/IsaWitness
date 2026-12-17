/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CardProgress
public import IsaWitness.Release.Export.CardNoRetry
public import IsaWitness.Release.Export.SvebLdpAvoid
public import IsaWitness.Release.Export.CycleKeepsUserSplitPT
public import IsaWitness.Release.Export.CycleKeepsUserSplitPL
public import IsaWitness.Release.Export.S3RebuildCfg
public import IsaWitness.Release.Export.SvebBtypeEnd
public import IsaWitness.Release.Export.LtbWitness
public import IsaWitness.Release.Export.IscBlEntry
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.Release.Export.D2049.RatCarrier
/-!
# `Release.Export.D2049.SvebKit21`: D2049 witnesses for small P1 card rows (D2189)

Each row is witnessed at a real state or word of the card programs:
- `CardProgress.noNmi_of_intCfg`: the W11 chip premises interrupt-entry configuration.
- `CardExitHcr.routeQuiet_of_quietPend`: W11 start is quiet (`CardProgress.quietPend_w11`).
- `CardProgress.quiet_cycleTakePending`: W11 start is an EL0 user context, `FEAT_NMI` off, quiet.
- `CardNoRetry.nonRaiser_of_word`: `ADD X0, X0, #0` (`0x91000000`), the W11 word.
- `CardJoinKit.formAvoidsOkPL_append_drop`: the lessThanBit card word 0 avoids
  `rebuildAvoid ++ btLocs` (the S3 line certificate fact, `formAvoidsOkPL_mem`).
- `CallRule.callEnd_iff_callStop`: the real `bl #+8` cycle at `IscVarBl.stS` (`blEntry_frame`)
  keeps `SP_EL0`, so callee entry and caller agree on SP under `IscBlEntry.projW`.
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Release.Export.D2049.SvebKit21
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Release.L6.L3A.W11 (st chip census)

/-- D2049 joint witness of `CardProgress.noNmi_of_intCfg`: W11 interrupt-entry configuration. -/
theorem w_noNmi_of_intCfg : ∃ r : Regs, CycleInterruptEntryConfig r :=
  ⟨_, chip.intCfg⟩

/-- D2049 joint witness of `CardExitHcr.routeQuiet_of_quietPend`: W11 start is quiet. -/
theorem w_routeQuiet_of_quietPend :
    ∃ r : Regs, IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend r :=
  ⟨_, IsaWitness.Release.Export.CardProgress.quietPend_w11⟩

/-- D2049 joint witness of `CardProgress.quiet_cycleTakePending`: W11 start. -/
theorem w_quiet_cycleTakePending : ∃ s : State, Debug.UserCtx s ∧
    featureAt s.regs .FEAT_NMI = false ∧
    IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs :=
  ⟨st, ⟨rfl, rfl, chip.noAArch32Above, chip.securityEncoding, chip.aa64el0, census.pmuCounters⟩,
    by decide +kernel, IsaWitness.Release.Export.CardProgress.quietPend_w11⟩

/-- D2049 joint witness of `CardNoRetry.nonRaiser_of_word`: the W11 word `ADD X0, X0, #0`. -/
theorem w_nonRaiser_of_word : ∃ w : BitVec 32,
    IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true ∧ ∃ f, classifyForm w = some f :=
  ⟨0x91000000#32, by decide +kernel, Option.isSome_iff_exists.mp (by decide +kernel)⟩

/-- D2049 joint witness of `CardJoinKit.formAvoidsOkPL_append_drop`: lessThanBit card word 0. -/
theorem w_formAvoidsOkPL_append_drop :
    ∃ (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop) (inv : InventoryWitnesses)
      (ls ls' : List Loc) (w : BitVec 32), FormAvoidsOkPL S P inv (ls ++ ls') w := by
  haveI := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact ⟨@IsaWitness.Release.Export.CycleKeepsUserSplitPT.scallPT,
    IsaWitness.Release.Export.CycleKeepsUserSplitPL.userPcall,
    IsaWitness.Release.Export.L6Retry.fullInventory,
    IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid,
    IsaWitness.Release.Export.SvebM1b.btLocs,
    IsaWitness.Release.Export.LtbWitness.cardWord 0,
    IsaWitness.Release.Export.SvebM1b.formAvoidsOkPL_mem (by decide +kernel)
      (by decide +kernel) (by decide +kernel)⟩

/-- D2049 joint witness of `CallRule.callEnd_iff_callStop`: the `bl #+8` cycle keeps `SP_EL0`. -/
theorem w_callEnd_iff_callStop :
    ∃ (St : Type) (proj : St → IsaWitness.Std.Cycle.Call.CallViewW) (_ : St → Prop) (s u : St),
      (proj u).sp = (proj s).sp := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  haveI := IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨t, -, -, -, hsp, -⟩ := IsaWitness.Release.Export.IscBlEntry.blEntry_frame Rat
  exact ⟨State, IsaWitness.Release.Export.IscBlEntry.projW, fun _ => False,
    IsaWitness.Release.Export.IscVarBl.stS, t, hsp⟩

end IsaWitness.Release.Export.D2049.SvebKit21
