/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.S5
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
@[expose] public noncomputable section
/-!
# `Step.UserEndFrame`: the register frame of the cycle end `userEnd` (M1a P4b, D1746)

[F] (additive). With no SPE sample in flight and, when the single-step advance flag is set, the
debug routing of the S3 epilogue, `userEnd` changes no register location outside `userEndFp`:
`InGuardedPage`, `PSTATE.BTYPE`, `PSTATE.IT`, `BTypeNext` and `_PC`. In particular it keeps
`PSTATE.EL`, `PSTATE.nRW` and every configuration register. The instance is
`Step.Export.UserEndFrame`.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.SimdAccess
namespace IsaWitness.ModelIface.Step.UserEndFrame
set_option autoImplicit false

/-- The registers `userEnd` writes (under the epilogue routing; `SSAdvance` then writes none). -/
def userEndFp : Footprint :=
  [.bBool .InGuardedPage, .pstate .BTYPE, .pstate .IT, .field .BTypeNext, .field ._PC]

/-- [F] (D1746): the cycle-end frame. The routing conjunction is `StepInt.CycleEndRouting`
(`Step/Cycle/Internal/CycleEpilogue.lean`), inlined as in `S3SyncEnd.Facts`. -/
class Facts : Prop where
  userEnd_agree : ∀ (s t : State),
    Register.SPESampleInFlight.get s.regs = false →
    (Register.ShouldAdvanceSS.get s.regs = true →
      featureAt s.regs .FEAT_RME = false ∧
      haveEL s.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1 ∧
      noAArch32Above s.regs ∧
      featureAt s.regs .FEAT_AA64EL0 = true ∧
      (s.regs.PSTATE.EL = EL2 → el2At s.regs = true) ∧
      _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1) →
    userEnd s = .ok () t →
    ∀ l : Loc, (∀ w ∈ userEndFp, w.overlaps l = false) → Agree [l] s.regs t.regs

end IsaWitness.ModelIface.Step.UserEndFrame
