module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate

namespace IsaWitness.Std.Translate.Proof

omit hMF in
private def DischZero (w : S1TTWParams) : Prop :=
  w.d128 = 0#1 → w.disch = 0#1

private theorem okAll_bindIte {α β : Type} {c : Prop} [Decidable c]
    {a b : SailM α} {f : α → SailM β} {P : β → Prop}
    (ha : c → OkAll (a >>= f) P) (hb : ¬ c → OkAll (b >>= f) P) :
    OkAll ((if c then a else b) >>= f) P := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

open Lean Elab Tactic in
private meta partial def headOf (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => headOf (b.instantiate1 v)
  | e => e

open Lean Elab Tactic in
elab "disch_skip_range_bind" : tactic => withMainContext do
  let m := headOf (← getMainTarget).getAppArgs[1]!
  unless m.isAppOf ``Bind.bind do
    throwError "expected a range-specific bind"
  let next := m.getAppArgs[5]!.bindingBody!
  if (headOf next).isAppOf ``Pure.pure then
    throwError "reached the final range-specific bind"
  evalTactic (← `(tactic| refine OkAll.bind fun _ => ?_))

-- The range-specific prefix ends by assigning DisCH.
local macro "disch_range" : tactic => `(tactic|
  (apply OkAll.ite) <;> (
    repeat disch_skip_range_bind
    refine okAll_bindIte (fun branch => ?_) (fun _ => ?_)
    · apply OkAll.bind
      intro _
      apply OkAll.pure
      intro h
      change (BEq.beq _ (1#1) : Bool) = true at branch
      rw [h] at branch
      contradiction
    · simpa only [pure_bind] using (OkAll.pure (P := DischZero) (fun _ => rfl))))

open Lean Elab Tactic in
elab "disch_preserve_step" : tactic => withMainContext do
  let m := headOf (← getMainTarget).getAppArgs[1]!
  if m.isAppOf ``Bind.bind then
    if m.getAppArgs[2]!.isConstOf ``S1TTWParams then
      evalTactic (← `(tactic| refine OkAll.bind' (Q := DischZero) ?_ (fun _ h => ?_)))
    else
      evalTactic (← `(tactic| refine OkAll.bind fun _ => ?_))
  else if m.isAppOf ``ite then
    evalTactic (← `(tactic| apply OkAll.ite))
  else if m.isAppOf ``Pure.pure then
    evalTactic (← `(tactic| exact OkAll.pure (by first | assumption | split <;> assumption)))
  else
    throwError "unexpected walk parameter computation {m.getAppFn}"

local macro "disch_preserve" : tactic => `(tactic| repeat disch_preserve_step)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem el10_disch (vr : VARange) :
    OkAll (AArch64_S1TTWParamsEL10 vr) DischZero := by
  unfold AArch64_S1TTWParamsEL10
  iterate 3 refine OkAll.bind fun _ => ?_
  refine OkAll.bind' (Q := DischZero) ?_ (fun _ h => ?_)
  · disch_range
  · disch_preserve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem el20_disch (vr : VARange) :
    OkAll (AArch64_S1TTWParamsEL20 .SS_NonSecure vr) DischZero := by
  unfold AArch64_S1TTWParamsEL20
  iterate 3 refine OkAll.bind fun _ => ?_
  refine OkAll.bind' (Q := DischZero) ?_ (fun _ h => ?_)
  · disch_range
  · disch_preserve

/-- The 64-bit walk format leaves DisCH disabled in both V1 regimes. -/
theorem disch_ok : StDisch := by
  intro r hr va
  cases r <;> simp only [isV1Regime, Bool.false_eq_true] at hr
  · unfold AArch64_GetS1TTWParams
    exact OkAll.bind fun _ => el20_disch _
  · unfold AArch64_GetS1TTWParams
    exact OkAll.bind fun _ => el10_disch _


end IsaWitness.Std.Translate.Proof
