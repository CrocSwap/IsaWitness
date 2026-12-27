/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CycleKeepsUserSplitPT
public import IsaWitness.Release.Export.CycleKeepsUserSplitPTDefs
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrameSplitPL
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Cycle.Interface.UserCycleSplitP
public import IsaWitness.Cycle.Interface.UserCycleSplitPL
public import IsaWitness.Release.Export.CycleKeepsUserOkFacts
public import IsaWitness.Release.Export.CycleKeepsUserSplitPL
public import IsaWitness.Release.Export.CycleKeepsUserSplitPLDefs
/-!
# M1a OPEN (a): `CycleKeepsUserSplitPL` with the census call scope (D1746, D1772.1)

`cycleKeepsUserSplitPT : CycleKeepsUserSplitPL fullInventory @LandScopeQ357S @scallPT userP
userPcall keepLocs avoidLocs`, where the call-site scope is `scallPT := LandScopeQ357S ∧
CensusEncQV2` (the census call condition of `fullInstance`). Cards with FP/SIMD forms, a raw
`takeException` or a sysreg trap discharge those kinds with sve-c's `excCallOk_fp` /
`_takeException` / `_sysTrap`, which take `S → PartTakenQ`. The census gives `PartTakenQ` at
every call that is not a memory write, a system operation or a model defect
(`partTaken_of_census`), so `callOkUnder_scallPT` moves such a kind's frame to `scallPT`.

The call scope is not assumed: `runScopePT` / `retryScopePT` derive it from the card's scopes at
`LandScopeQ357S` plus the census at every case of every inventory form (`census_args`).

Cards cite `cycleKeepsUserSplitPT`: it is strictly more usable than `cycleKeepsUserSplitPL` (whose
call scope is `LandScopeQ357S` alone), and the two witnesses are the same W11 start.

`witnessPT`: non-vacuity at `scallPT`, from the W11 witness (`FormAvoidsOkPL` is antitone in the
call scope, `formAvoidsOkPL_anti`).
-/
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_seeReset keepLocs keepLocs_reach)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP userP_det)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (avoidLocs userPcall userPcall_at_exec userPcall_det)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (retryScopePT runScopePT scallPT)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Release.Export.CycleKeepsUserOk
namespace IsaWitness.Release.Export.CycleKeepsUserSplitPT
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Release.Export.CycleKeepsUser IsaWitness.Release.Export.CycleKeepsUserOk
set_option autoImplicit false

/-- `FormAvoidsOkPL` is antitone in the call-site scope. -/
theorem formAvoidsOkPL_anti {S S' : ∀ {α : Type}, State → Call α → Prop}
    {P : State → Prop} {inv : InventoryWitnesses} {ls : List Loc} {w : BitVec 32}
    (hS : ∀ {α : Type} (u : State) (c : Call α), S' u c → S u c)
    (h : FormAvoidsOkPL S P inv ls w) : FormAvoidsOkPL S' P inv ls w := by
  intro d hd
  obtain ⟨hw, hc⟩ := h d hd
  refine ⟨hw, fun k hk => ?_⟩
  obtain ⟨ws, hf, hws⟩ := hc k hk
  refine ⟨ws, ?_, hws⟩
  rcases hf with hf | hf
  · exact .inl hf
  · exact .inr fun c hck u hu hP => hf c hck u (hS u c hu) hP

end IsaWitness.Release.Export.CycleKeepsUserSplitPT
