/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemPolicyDefs
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Step.TwoRun.FetchPair.Defs

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- Single-state preconditions for AArch64 EL0 normal-return instruction fetch on backed public
code memory. -/
structure FetchReady (pubMem : Nat → Prop) (s : State) : Prop where
  aligned : s.regs._PC.toNat % 4 = 0
  a64 : s.regs.PSTATE.nRW = 0#1
  legal : s.regs.PSTATE.IL = 0#1
  el0 : s.regs.PSTATE.EL = EL0
  no32 : noAArch32Above s.regs
  secValid : SecurityEncodingValid s.regs
  nonSecure : security0 s.regs = .SS_NonSecure
  ssOff : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1
  mdeOff : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1
  hdeOff : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1
  tlbOff : Register.__tlb_enabled.get s.regs = false
  rmeOff : featureAt s.regs .FEAT_RME = false
  lse2On : featureAt s.regs .FEAT_LSE2 = true
  tables : TablesPublic pubMem { s with regs := fetchInstrRegs s.regs none }
  inScope : ∃ acc c pa upd,
    ifetchAcc s = some acc ∧
    acc.acctype = .AccessType_IFETCH ∧
    c.regime = .Regime_EL20 ∧
    InScope { s with regs := fetchInstrRegs s.regs none } s.regs._PC acc c ∧
    okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) ∧
    ∀ i < 4, isMMIO (pa + i) = false ∧ pubMem (pa + i) ∧
      ((applyUpdate c.ee s.mem upd).get? (pa + i)).isSome

end IsaWitness.Release.TwoRun
