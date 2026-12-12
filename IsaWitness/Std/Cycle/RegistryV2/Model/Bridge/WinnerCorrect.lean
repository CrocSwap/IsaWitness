/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Winner
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Execute

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace Bridge

theorem winner_correct (last : List (Site Unit)) (segments : List (List (Site Bool)))
    (s : SequentialState Regs oracleChoiceSource) :
    chain (runSite terminal last) (segments.map (runSite (pure true))) s =
      execute (winner (Register.SEE.get s.regs) last segments) s := by
  induction segments with
  | nil =>
    simp only [List.map_nil, chain, runSite, winner]
    cases firstSite (Register.SEE.get s.regs) last <;> rfl
  | cons cs rest ih =>
    rw [List.map_cons, chain, winner]
    generalize ht : chain (runSite terminal last) (rest.map (runSite (pure true))) = t at *
    let step : Bool → SailM Unit := fun b => if b then t else pure ()
    change EStateM.bind (runSite (pure true) cs) step s = _
    have direct : EStateM.bind (runSite (pure true) cs) step s =
        EStateM.bind (resumeSite (pure true) (firstSite (Register.SEE.get s.regs) cs)) step s := rfl
    rw [direct]
    cases h : firstSite (Register.SEE.get s.regs) cs
    · exact ih
    · simp only [execute, chain, ht]
      rfl

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
