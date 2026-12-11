/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Memory.Internal.AtomicReads
public import IsaWitness.Std.Model.EndOfDecode
public import IsaWitness.Std.Kit.Tools.ProjectionFrame

public section

/-!
# LOAD/STORE kit: `BigEndian` at EL0

Evaluates `BigEndian acctype` at EL0 (`NormalEL0` / `MemReady`) when `acctype ≠ AccessType_NV2`:
bumps site `739`, skips `regime0Sites r ++ [667]` via `SCTLR_read__1 ()`, and reads
`_get_SCTLRType_E0E (sctlr0 r) != 0#1`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.BigEnd
noncomputable section

/-- Endianness at EL0 (`SCTLR.E0E != 0`). -/
@[expose]
def bigEnd0 (r : Regs) : Bool := _get_SCTLRType_E0E (sctlr0 r) != 0#1

/-- State after `BigEndian` at EL0 (for `acctype ≠ AccessType_NV2`). -/
@[expose]
def bigEndState (s : State) : State := bumpState 667 (skipState (regime0Sites s.regs) (bumpState 739 s))

/-- `BigEndian` at EL0 (for `acctype ≠ AccessType_NV2`) as a `Prog`, passing the boolean result to `k`. -/
@[expose]
def bigEndProg (k : Bool → Prog) : Prog :=
  .bump 739 <| .skip (fun r => regime0Sites r ++ [667]) <| .peek bigEnd0 k

/-- Minimal register precondition for `BigEndian acctype` at EL0 (`acctype ≠ AccessType_NV2`). -/
@[expose]
def bigEndPre (r : Regs) : Prop :=
  r.PSTATE.EL = 0#2 ∧ r.PSTATE.nRW = 0#1 ∧ noAArch32Above r ∧ featureAt r .FEAT_AA64EL0 = true

/-- The register file of a state (the projection `BigEndian` keeps). -/
def bigEndRegs (s : State) : Regs := s.regs

end
end IsaWitness.Std.LdstKit.BigEnd
