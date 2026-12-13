/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.KitTranslate.Internal.SveKinds
public import IsaWitness.Arch.Interface.Translate.Equiv

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Translate
set_option autoImplicit false

omit hMF in
/-- The scope of v1 widened to SVE accesses (decision 274): `InScope` with `kind : TranslateKind
acc.acctype`;
every other field as in `InScope`. `InScope` itself (V1) is unchanged; `InScope.toV2` embeds it. -/
structure InScopeV2 (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop where
  cfg : cfgAt s va = some c
  el0 : acc.el = EL0
  nonsecure : acc.ss = SecurityState.SS_NonSecure
  /-- (d2.7) SIMD&FP data accesses (`AccessType_ASIMD`) are in scope: translation treats them as GPR
    data. -/
  kind : TranslateKind acc.acctype
  plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 =
      false ∧
    acc.tagaccess = false ∧ acc.a32lsmd = false
  s1on : runVal (AArch64_S1Enabled c.regime acc.acctype) s = some true
  /-- (d2.6, correction of the frozen d2.5 statement) The machine itself executes at EL0 in AArch64,
  in the access's
  security state. `acc.el` / `acc.ss` alone do not constrain PSTATE: with PSTATE.nRW = 1 the walk's
  `CreateAccDescS1TTW` fails the `GenMPAMatEL` UsingAArch32 assertion (ct-1's regression theorem
  `translateEquiv_d25_false`). -/
  execEL0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  /-- (d2.6.1) No Exception level above EL0 implements AArch32 (`Kit.noAArch32Above`, spelled out):
  with EL0 in
  AArch64 an AArch32 EL1 / EL2 / EL3 is an illegal configuration on which the walk's MPAM labelling
  and the regime
  queries assert. -/
  noA32 : featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  curSS : runVal (CurrentSecurityState ()) s = some acc.ss
  /-- No profiling sample in flight (no SPE counter writes). -/
  noSPE : Register.SPESampleInFlight.get s.regs = false
  /-- Debug is quiet: the model's own guard in `AArch64_CheckDebug` (debug exceptions generated and
  `MDSCR_EL1.MDE = 1`, or halting) is false, so the watchpoint and breakpoint checks are never
  entered (they would
  lazily write the debug-configuration registers). At EL0 under an OS this is `MDE = 0`: no hardware
  breakpoint or
  watchpoint installed. These queries read registers that translation does not write (proof
  obligation: the
  same at the point `CheckDebug` runs). -/
  debugQuiet : (∃ g, runVal (AArch64_GenerateDebugExceptions ()) s = some g ∧
      (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)) ∧
    runVal (HaltOnBreakpointOrWatchpoint ()) s = some false
  /-- Every descriptor the walk reads is in the model's memory and outside its MMIO pages (the GIC
  and UART
  pages, whose reads have side effects in this model; `GIC_BASE` and `UART_BASE` are 64 KiB page
  numbers). -/
  descMem : ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads, ∀ i < 8,
    (s.mem.get? (a + i)).isSome ∧ (a + i) >>> 16 ≠ GIC_BASE.toNat ∧ (a + i) >>> 16 ≠ UART_BASE.toNat

end IsaWitness.Std.Translate
end
