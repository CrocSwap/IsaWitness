/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.PairRetrySupplyDefs
public import IsaWitness.ModelIface.Arch.Interface.UserEntryFlags
public import IsaWitness.ModelIface.Arch.Interface.UserEntryVlow
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.SimdAccess
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.ModelIface.Model
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false
section QuantityDichotomy
variable [IsaWitness.ModelIface.Step.StepFacts]
end QuantityDichotomy
/-- Saved user PSTATE bits in `spsr` (`NZCV`, `IL`, plus `DIT`, `SSBS`, `BTYPE` when enabled). -/
def SavedUserSpsr (r : Regs) (spsr : BitVec 64) : Prop :=
  spsr.extractLsb' 31 1 = r.PSTATE.N ∧
  spsr.extractLsb' 30 1 = r.PSTATE.Z ∧
  spsr.extractLsb' 29 1 = r.PSTATE.C ∧
  spsr.extractLsb' 28 1 = r.PSTATE.V ∧
  spsr.extractLsb' 20 1 = r.PSTATE.IL ∧
  (featureAt r .FEAT_DIT = true → spsr.extractLsb' 24 1 = r.PSTATE.DIT) ∧
  (featureAt r .FEAT_SSBS = true → spsr.extractLsb' 12 1 = r.PSTATE.SSBS) ∧
  (featureAt r .FEAT_BTI = true → spsr.extractLsb' 10 2 = r.PSTATE.BTYPE ∨ spsr.extractLsb' 10 2 = 0#2)

/-- Full user-state + physical-memory projection of a synchronous data abort from `s` into `t`
at target exception level `el ∈ {EL1, EL2}` (no fixed handoff EL). -/
def AbortUserProjection (s : State) (c : Cfg) (acc : AccessDescriptor) (aligned : Bool)
    (va : BitVec 64) (t : State) : Prop :=
  ∃ (el : BitVec 2) (alt : Alt),
    (el = 1#2 ∨ el = 2#2) ∧
    alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts ∧
    (∃ kind level, alt.outcome = .fault kind level) ∧
    t.regs.PSTATE.EL = el ∧
    t.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
    SavedUserSpsr s.regs (t.regs.bank_BitVec_64 (spsrOf el)) ∧
    (∀ i : Fin 31, t.regs.gpr[i] = s.regs.gpr[i]) ∧
    t.regs.SP_EL0 = s.regs.SP_EL0 ∧
    t.regs.bank_BitVec_64 .TPIDR_EL0 = s.regs.bank_BitVec_64 .TPIDR_EL0 ∧
    t.regs.bank_BitVec_64 .TPIDRRO_EL0 = s.regs.bank_BitVec_64 .TPIDRRO_EL0 ∧
    t.regs.FPCR = s.regs.FPCR ∧
    t.regs.FPSR = s.regs.FPSR ∧
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
    t.mem = applyUpdate c.ee s.mem alt.update ∧
    t.tags = s.tags ∧
    (∀ q : Nat, (∀ lu, alt.update = some lu → ¬ (lu.addr ≤ q ∧ q < lu.addr + 8)) →
      t.mem.get? q = s.mem.get? q)

/-- `AbortUserProjection` together with `userEnd` epilogue readiness (so `userEnd` can run
immediately after `execHandler` catches `Error_ExceptionTaken ()`). -/
def AbortUserProjectionReady (s : State) (c : Cfg) (acc : AccessDescriptor) (aligned : Bool)
    (va : BitVec 64) (tE : State) : Prop :=
  AbortUserProjection s c acc aligned va tE ∧
  Register.ShouldAdvanceIT.get tE.regs = Register.ShouldAdvanceIT.get s.regs ∧
  tE.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∧
  Register.SPESampleInFlight.get tE.regs = false ∧
  (tE.regs.ShouldAdvanceSS = true →
    featureAt tE.regs .FEAT_RME = false ∧ haveEL tE.regs EL3 = true ∧
    _get_SCR_EL3_Type_NS (Register.SCR_EL3.get tE.regs) = 1#1 ∧
    noAArch32Above tE.regs ∧ featureAt tE.regs .FEAT_AA64EL0 = true ∧
    (tE.regs.PSTATE.EL = EL2 → el2At tE.regs = true) ∧
    _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get tE.regs) = 0#1)

end IsaWitness.Std.Translate.Proof
