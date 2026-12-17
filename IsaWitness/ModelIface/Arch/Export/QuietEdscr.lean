/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.QuietEdscr
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run

/-!
# The quiet PMU / SPE hooks keep `EDSCR` (CT0 T6 (3) gap G2)

`PMUEvent ev` (every event, every path: the counter loop, a counter overflow setting
`PMOVSSET_EL0` and the PMU interrupt line, the instruction counter) and `SPEPreExecution` never
write `EDSCR` or `MDCCSR_EL0`. Both are proved by `source_projection_frame` over the model
source, for every result, with no hypothesis on the state. So the external view
`Exception.edscrB` and its `HDE`, `TDA` and `STATUS` fields are the same after any `.ok` run.

* `pmuEvent_edscrB`, `pmuEvent_edscr` (the three fields), `spePre_edscrB`, `spePre_edscr`.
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

end IsaWitness.ModelIface.Arch.QuietEdscr
