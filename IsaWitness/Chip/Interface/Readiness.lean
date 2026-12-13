/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section

/-! Signed text (vocabulary.lean.txt,
    section IsaWitness.Chip.Readiness); body verbatim (D593). Re-rooted per NAMEMAP (D591/D592). -/

namespace IsaWitness.Chip
open IsaWitness.ModelIface.Model IsaWitness.Std

/-- Log2 of the DC ZVA block size in words when the entire BS field is known. -/
def CoreProfile.zeroBlockLogWords (c : CoreProfile) : Option (BitVec 4) := do
  let bits ← c.idRegister .dczid
  if bits.mask.extractLsb' 0 4 == 15#4 then some (bits.value.extractLsb' 0 4) else none

/-- Breakpoint counts may still be in the model's unchosen reset state. -/
def DebugResources.Matches (counts : DebugResources) (r : Regs) : Prop :=
  (Register.NUM_BREAKPOINTS.get r = -1 ∨
    Register.NUM_BREAKPOINTS.get r = (counts.breakpoints : Int)) ∧
  (Register.NUM_WATCHPOINTS.get r = -1 ∨
    Register.NUM_WATCHPOINTS.get r = (counts.watchpoints : Int)) ∧
  (Register.__num_ctx_breakpoints.get r = -1 ∨
    Register.__num_ctx_breakpoints.get r = (counts.contextAwareBreakpoints : Int))

/-- Link each decided chip parameter to the register or parameter the frozen model reads. -/
structure CoreMatchesCensus (c : CoreProfile) (r : Regs) : Prop where
  paBits : ∀ width, c.microarchitecture.physicalAddressBits = some width →
    Register.__supported_pa_size.get r = (width : Int)
  pmuCounters : ∀ counts, c.microarchitecture.pmuEventCounterCounts = some counts →
    ∃ count ∈ counts, Register.NUM_PMU_COUNTERS.get r = (count : Int)
  debugResources : ∀ counts, c.microarchitecture.debugResources = some counts → counts.Matches r
  zeroBlock : ∀ bs, c.zeroBlockLogWords = some bs →
    _get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r) = bs

/-- Full L2 match with the readiness census parameters bound to the same physical PE. -/
def MatchesChipCensus (chip : ChipProfile) (r : Regs) : Prop :=
  ∃ i, CoreMatches (chip.core i) r ∧ CoreMatchesImpdef (chip.core i) r ∧ CoreMatchesCensus
      (chip.core i) r


end IsaWitness.Chip
