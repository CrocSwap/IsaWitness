/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Tools.STwoRun
public import IsaWitness.Release.TwoRun.TablesPres
public import IsaWitness.ModelIface.Step.Export.TwoRunMemRead
public import IsaWitness.Forms.Interface.STwoRunE
import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.SveV1.Step

/-! Public translation state and memory fault relations. -/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- System-register baseline: all registers outside EL0 user content (and `SEE`) match `r₀`. -/
@[expose] noncomputable def SysBaseline (r₀ r : Regs) : Prop :=
  UserContentRegsEq (Register.SEE.set (Register.SEE.get r) r₀) r

/-- Fault post-state relation for `SPairAtE`: public memory bytes (`memOf`) still agree. -/
@[expose] def FaultPostRel (pubMem : Nat → Prop) (t₁ t₂ : State) : Prop :=
  ∀ pa, pubMem pa → memOf t₁ pa = memOf t₂ pa


/-- OPEN premise (WS4 MED-1 / O7): strengthening the Data Abort fault post-state from
`FaultPostRel pubMem` (public memory agreement) to full `SLow S` (including post-exception
`choiceOcc` equality across `AArch64_Abort`). Currently `Exception*Agreement` is proved over
`SameNonRegs`, which does not track `choiceOcc` across differing secret memory. -/
@[expose] def FaultSLowPair (S : SLab) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (pair : Bool) : Prop :=
  ∀ s₁ s₂ t₁ t₂ : State, SLow S s₁ s₂ →
    (if pair then Mem_read__1 va n acc true s₁ else Mem_read va n acc s₁) =
      .error (.User (.Error_ExceptionTaken ())) t₁ →
    (if pair then Mem_read__1 va n acc true s₂ else Mem_read va n acc s₂) =
      .error (.User (.Error_ExceptionTaken ())) t₂ →
    SLow S t₁ t₂

/-- State-level invariant carried across aligned EL0 loads: `TablesPublic pubMem`, `SysBaseline`,
and the release walk/memory/abort controls (all preserved by `choiceOcc`, `SEE.set`, `writeX64`,
and hardware AF/DBM `applyUpdate`). -/
structure LoadTableInv (r₀ : Regs) (pubMem : Nat → Prop) (s : State) : Prop where
  tables : TablesPublic pubMem s
  baseline : SysBaseline r₀ s.regs
  el20 : ∀ t : State, SysBaseline r₀ t.regs →
    Translate.runVal (TranslationRegime EL0) t = some .Regime_EL20
  mde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1
  hde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1
  tlbOff : Register.__tlb_enabled.get s.regs = false
  rmeOff : featureAt s.regs .FEAT_RME = false
  memPrem : ∀ t : State, SysBaseline r₀ t.regs → MemPremises t
  abortReady : ∀ t : State, SysBaseline r₀ t.regs → DataAbortReady t
  noSPE : Register.SPESampleInFlight.get s.regs = false
  eeUniform : ∀ va₁ va₂ c₁ c₂, cfgAt s va₁ = some c₁ → cfgAt s va₂ = some c₂ → c₁.ee = c₂.ee

end IsaWitness.Release.TwoRun
