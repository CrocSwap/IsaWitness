/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.QuietEdscr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Step.Export.DebugOffAgree

/-!
# The quiet PMU / SPE hooks keep `EDSCR` (CT0 T6 (3) gap G2)

`PMUEvent ev` (every event, every path: the counter loop, a counter overflow setting
`PMOVSSET_EL0` and the PMU interrupt line, the instruction counter) and `SPEPreExecution` never
write `EDSCR` or `MDCCSR_EL0`. Both are proved by `source_projection_frame` over the model
source, for every result, with no hypothesis on the state. So the external view
`Exception.edscrB` and its `HDE`, `TDA` and `STATUS` fields are the same after any `.ok` run.

* `pmuEvent_edscrB`, `pmuEvent_edscr` (the three fields), `spePre_edscrB`, `spePre_edscr`.
* `pmuEvent_keeps_off`, `spePre_keeps_off`: `Debug.Off` carries over an `.ok` run (G2b).
  `PMUEvent ev` keeps every register `Debug.Off` reads (`DebugOffAgree.debugOffLocs`:
  `BRBFCR_EL1`, the SPE sample registers, ...), memory, tags and events, for every result
  (`source_projection_frame`), so `debugOff_of_agree` applies. `SPEPreExecution` writes
  `SPESampleInFlight` only when profiling is enabled; under `Debug.Off` the `speOff` answer
  makes it the identity on registers, memory, tags and events.
-/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std (State)

namespace IsaWitness.ModelIface.Arch.QuietEdscr
set_option autoImplicit false

private theorem edscrB_of {s t : State}
    (h : IsaWitness.Std.Debug.Off.QuietEdscr.edOut t =
      IsaWitness.Std.Debug.Off.QuietEdscr.edOut s) :
    IsaWitness.Std.Exception.edscrB t.regs = IsaWitness.Std.Exception.edscrB s.regs := by
  have h1 : t.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR := congrArg Prod.fst h
  have h2 : t.regs.bank_BitVec_64 .MDCCSR_EL0 = s.regs.bank_BitVec_64 .MDCCSR_EL0 :=
    congrArg Prod.snd h
  unfold IsaWitness.Std.Exception.edscrB
  show Sail.BitVec.updateSubrange (t.regs.bank_BitVec_32 ._EDSCR) 30 29
      (BitVec.slice (t.regs.bank_BitVec_64 .MDCCSR_EL0) 29 2) =
    Sail.BitVec.updateSubrange (s.regs.bank_BitVec_32 ._EDSCR) 30 29
      (BitVec.slice (s.regs.bank_BitVec_64 .MDCCSR_EL0) 29 2)
  rw [h1, h2]

/-- **`PMUEvent ev` keeps the external `EDSCR` view.** -/
theorem pmuEvent_edscrB (ev : BitVec 16) {s t : State}
    (h : (PMUEvent ev : SailM Unit) s = .ok () t) :
    IsaWitness.Std.Exception.edscrB t.regs = IsaWitness.Std.Exception.edscrB s.regs := by
  have e := IsaWitness.Std.Debug.Off.QuietEdscr.pmu_ed ev s
  rw [h] at e
  exact edscrB_of e

/-- **`PMUEvent ev` keeps `EDSCR.HDE`, `EDSCR.TDA` and `EDSCR.STATUS`.** -/
theorem pmuEvent_edscr (ev : BitVec 16) {s t : State}
    (h : (PMUEvent ev : SailM Unit) s = .ok () t) :
    _get_EDSCR_Type_HDE (IsaWitness.Std.Exception.edscrB t.regs) =
        _get_EDSCR_Type_HDE (IsaWitness.Std.Exception.edscrB s.regs) ∧
      _get_EDSCR_Type_TDA (IsaWitness.Std.Exception.edscrB t.regs) =
        _get_EDSCR_Type_TDA (IsaWitness.Std.Exception.edscrB s.regs) ∧
      _get_EDSCR_Type_STATUS (IsaWitness.Std.Exception.edscrB t.regs) =
        _get_EDSCR_Type_STATUS (IsaWitness.Std.Exception.edscrB s.regs) := by
  rw [pmuEvent_edscrB ev h]; exact ⟨rfl, rfl, rfl⟩

/-- **`SPEPreExecution` keeps the external `EDSCR` view.** -/
theorem spePre_edscrB {s t : State} (h : (SPEPreExecution () : SailM Unit) s = .ok () t) :
    IsaWitness.Std.Exception.edscrB t.regs = IsaWitness.Std.Exception.edscrB s.regs := by
  have e := IsaWitness.Std.Debug.Off.QuietEdscr.spePre_ed () s
  rw [h] at e
  exact edscrB_of e

/-- **`SPEPreExecution` keeps `EDSCR.HDE`, `EDSCR.TDA` and `EDSCR.STATUS`.** -/
theorem spePre_edscr {s t : State} (h : (SPEPreExecution () : SailM Unit) s = .ok () t) :
    _get_EDSCR_Type_HDE (IsaWitness.Std.Exception.edscrB t.regs) =
        _get_EDSCR_Type_HDE (IsaWitness.Std.Exception.edscrB s.regs) ∧
      _get_EDSCR_Type_TDA (IsaWitness.Std.Exception.edscrB t.regs) =
        _get_EDSCR_Type_TDA (IsaWitness.Std.Exception.edscrB s.regs) ∧
      _get_EDSCR_Type_STATUS (IsaWitness.Std.Exception.edscrB t.regs) =
        _get_EDSCR_Type_STATUS (IsaWitness.Std.Exception.edscrB s.regs) := by
  rw [spePre_edscrB h]; exact ⟨rfl, rfl, rfl⟩

/-- The registers `Debug.Off` reads (`debugOffLocs`), each copied into `default`. -/
def offOut (s : State) : List Regs :=
  IsaWitness.ModelIface.Step.DebugOffAgree.debugOffLocs.map (fun l => l.copy s.regs default)

section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
source_projection_frame pmu_off : fun (ev : BitVec 16) => PMUEvent ev using offOut
end

private theorem agree_of_offOut {s t : State}
    (h : offOut t =
      offOut s) :
    IsaWitness.Std.Agree IsaWitness.ModelIface.Step.DebugOffAgree.debugOffLocs s.regs t.regs := by
  intro l hl
  have e : l.copy t.regs default = l.copy s.regs default := List.map_inj_left.1 h l hl
  rw [← IsaWitness.Std.UserView.LocAlg.copy_src l s.regs default t.regs, ← e,
    IsaWitness.Std.UserView.LocAlg.copy_src, IsaWitness.Std.UserView.LocAlg.copy_self]

section off
variable [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]

/-- **`PMUEvent ev` keeps `Debug.Off`** (G2b): every `.ok` run, every path. -/
theorem pmuEvent_keeps_off (ev : BitVec 16) {s t : State} (off : IsaWitness.Std.Debug.Off s)
    (h : (PMUEvent ev : SailM Unit) s = .ok () t) : IsaWitness.Std.Debug.Off t := by
  have e1 := pmu_off ev s
  have e2 := IsaWitness.Std.Debug.Off.QuietEdscr.pmu_mte ev s
  rw [h] at e1 e2
  obtain ⟨hde, htda, hst⟩ := pmuEvent_edscr ev h
  exact IsaWitness.ModelIface.Step.DebugOffAgree.debugOff_of_agree off
    (congrArg Prod.fst e2) (congrArg (fun p => p.2.1) e2) (congrArg (fun p => p.2.2) e2)
    (agree_of_offOut e1) hde htda hst

/-- **`SPEPreExecution` keeps `Debug.Off`** (G2b). -/
theorem spePre_keeps_off {s t : State} (off : IsaWitness.Std.Debug.Off s)
    (h : (SPEPreExecution () : SailM Unit) s = .ok () t) : IsaWitness.Std.Debug.Off t := by
  obtain ⟨u, hu, hregs, hmem, htags, hev⟩ := off.speOff s ⟨rfl, rfl, rfl, rfl⟩
  have hr : (SPEPreExecution () : SailM Unit) s = .ok () u := by
    unfold SPEPreExecution
    simp only [bind, EStateM.bind, hu, Bool.false_eq_true, ite_false, pure, EStateM.pure]
  obtain ⟨hde, htda, hst⟩ := spePre_edscr hr
  rw [hr] at h
  cases h
  exact IsaWitness.ModelIface.Step.DebugOffAgree.debugOff_of_agree off hmem htags hev
    (fun l _ => by rw [hregs]; exact IsaWitness.Std.UserView.LocAlg.copy_self l s.regs)
    hde htda hst

end off

end IsaWitness.ModelIface.Arch.QuietEdscr
