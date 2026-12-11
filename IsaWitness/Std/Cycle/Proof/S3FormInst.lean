/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
public import IsaWitness.Std.Cycle.Proof.S3Exact
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-!
# S3 (c): per-form outcome from the census data

`modelRun_of_census` turns, for one form witness, an exact write list disjoint from the readiness reads plus one
obligation per call kind, raise kind and choice site into the model-side outcome `ModelRunOutcome` (with the trivial
frame `X := True`, which is what `partFormEnd_of_formRun` needs). `addImm_modelRun` instantiates it for ADD (immediate);
its one remaining hypothesis is the BTI call, l6-2's per-kind receipt.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The invariant of the cycle segment for (c): execution readiness (with the trivial frame). -/
local notation "ExecI" => fun (u : State) => CycleExecReady u ∧ True

/-- The obligation for one call: from a ready state, the call's result is allowed. -/
def CallOK {α : Type} (c : Call α) : Prop :=
  ∀ s, CycleExecReady s → RunOK ExecI CycleEpilogueReady ((c.run : SailM α) s)

private theorem execI_sameRegs (s t : State) (h : t.regs = s.regs) (hs : ExecI s) : ExecI t :=
  ⟨UserView.Decode.cycleExecReady_sameRegs h hs.1, trivial⟩

/-- The raise kinds a form program may use under (c): SEE, UNDEFINED, UNPREDICTABLE, ExceptionTaken. -/
def allowedKinds : List RaiseKind := [.undefined, .see, .exceptionTaken, .unpredictable]

theorem allowedKinds_eq : allowedKinds = [.undefined, .see, .exceptionTaken, .unpredictable] := by
  unfold allowedKinds; rfl

/-- **The raise obligation, for every allowed kind.** -/
theorem raiseOK_allowed (e : exception) (s : State) (hk : RaiseKind.of e ∈ allowedKinds) (hs : CycleExecReady s) :
    RunOK ExecI CycleEpilogueReady (.error (.User e) s : EStateM.Result _ State Unit) := by
  cases e <;> simp [allowedKinds, RaiseKind.of] at hk <;>
    exact ⟨by simp [AllowedExc, IsSEE, IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken],
      by simp only [IsExceptionTaken, ite_true, ite_false, Bool.false_eq_true]
         first | exact UserView.exec_to_end hs | exact ⟨hs, trivial⟩⟩

/-- Negative control: a reserved-encoding raise is not an allowed outcome. -/
theorem not_allowed_reserved : ¬ AllowedExc (.Error_ReservedEncoding ()) := by
  simp [AllowedExc, IsSEE, IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken]

/-- **(c) for one form from census data.** -/
theorem modelRun_of_census {real : Type} [SailReal real] [SailReal.Laws real] {f : Form} (W : FormWitness f)
    (ws : List Loc) (rks : List RaiseKind)
    (hW : ∀ c ∈ W.spec.cases, ∀ x, (c.prog real x).Writes ws)
    (hd : ∀ k ∈ readyLocs, ∀ l ∈ ws, LocAlg.overlap k l = false)
    (hR : ∀ c ∈ W.spec.cases, ∀ x, (c.prog real x).Raises rks)
    (hCall : ∀ {α : Type} (c : Call α), c.kind ∈ W.effects.calls → CallOK c)
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → CycleExecReady s →
      RunOK ExecI CycleEpilogueReady (.error (.User e) s : EStateM.Result _ State Unit))
    (hUndef : ∀ {α : Type} (site : Nat) (u : Undef α) l s, site ∈ W.effects.choices → CycleExecReady s →
      RunOK ExecI CycleEpilogueReady ((u.run l : SailM α) s)) :
    ModelRunOutcome real (fun _ => True) f := by
  refine model_of_witness W fun x c hc _ sX _ hX _ _ _ => formRunResult_of_runOK ?_
  refine prog_runOK_sites (I := ExecI) (E := CycleEpilogueReady) (ws := ws) (cs := W.effects.calls) (rks := rks)
    (ks := W.effects.choices) ?_ ?_ ?_ ?_ ?_ ?_ (c.prog real x) (hW c hc x) (W.effects.calls_ok c hc real x)
    (hR c hc x) (W.effects.choices_ok c hc real x) sX ⟨hX, trivial⟩
  · intro g fp hfp fr s hs
    exact ⟨cycleExecReady_frames_disjoint fp (g s) (fr s) s (fun k hk l hl => hd k hk l (hfp l hl)) hs.1, trivial⟩
  · exact fun site s hs => runOK_label execI_sameRegs site s hs
  · exact fun sites s hs => runOK_skip execI_sameRegs sites s hs
  · exact fun site u l s hsite hs => hUndef site u l s hsite hs.1
  · exact fun c s hk hs => hCall c hk s hs.1
  · exact fun e s hk hs => hRaise e s hk hs.1

/-- **ADD (immediate), up to the BTI call.** -/
theorem addImm_modelRun {real : Type} [SailReal real] [SailReal.Laws real]
    (hBti : ∀ {α : Type} (c : Call α), c.kind = .branchTargetException → CallOK c) :
    ModelRunOutcome real (fun _ => True) Forms.AddSubImm.Add.form := by
  refine modelRun_of_census Forms.AddSubImm.Add.witness (gprLocs ++ [.field .SP_EL0, .bInt .SEE]) []
    (fun c hc x => addImm_writesExact c hc real x) addImm_disjoint
    (fun c hc x => Prog.raises_nil_of_noRaise (Forms.AddSubImm.Add.effects.raises_ok rfl c hc real x))
    ?_ (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  intro α c hk
  have hk' : c.kind = .branchTargetException := by simpa [Forms.AddSubImm.Add.witness, Forms.AddSubImm.Add.effects] using hk
  exact hBti c hk'

/-- ADD (immediate) in any inventory, for any decoded word of the form, up to the BTI call. -/
theorem addImm_formRun {real : Type} [SailReal real] [SailReal.Laws real]
    (hBti : ∀ {α : Type} (c : Call α), c.kind = .branchTargetException → CallOK c)
    (inv : InventoryWitnesses) (d : DecodedForm inv) (hform : d.form = Forms.AddSubImm.Add.form) :
    FormRunOutcome real inv (fun _ => True) d :=
  formRun_of_model d (fun r hr => by rw [hform] at hr; cases hr) (hform ▸ addImm_modelRun hBti)


end

end IsaWitness.Std.Cycle.Proof
