/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Step.TwoRun.CycleDraws.Defs
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase
public import IsaWitness.Cycle.Interface.CycleStmt

/-!
# `ModelIface.Step.TwoRun.CycleDraws`: the cycle's request draws, in closed form (D1678, D1687)

`cycleDraws` (the site-7639 bool draw, `Halted ()`, the site-7640 `InterruptReq` draw and the six
`take_*` overrides) returns `cycleReq s.choiceState` and leaves the state unchanged, from every
state (`cycleDraws_run`; no precondition: `Halted ()` only reads). The request is a function of the
choice state alone, so two runs with equal choice state draw the same request. This is the
single-run fact the C6 cycle lift's prologue pairing (`Release.TwoRun.CyclePrologue`) and the
sequential cycle lemma share.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- Single run: `cycleDraws` returns `cycleReq` of the choice state, state unchanged. -/
theorem cycleDraws_run [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] (s : State) :
    cycleDraws s = .ok (cycleReq s.choiceState) s := by
  unfold cycleDraws
  simp only [undefined_InterruptReq, undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt,
    halted_run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
    EStateM.pure]
  rfl

end IsaWitness.ModelIface.Step.TwoRun
