/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.EntryMachine
public import IsaWitness.Release.TwoRun.CalleeSummary.EntryReady
public import IsaWitness.Release.L6.L3A.W11.Debug
public import IsaWitness.Release.TwoRun.CoreFrameOff
public import IsaWitness.Release.Export.CardProgress

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.EntryW11
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release IsaWitness.Release
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.S3RebuildStart
open IsaWitness.Release.Export.CalleeSummary IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.LineCert IsaWitness.Release.Export.L6Retry
open IsaWitness.Release.Export.SveV1Closed IsaWitness.Release.L6.L3A
open IsaWitness.ModelIface.Arch.Export.QuietPoll
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] missingSysValid step_StepFacts

variable {tg : Bool}
variable (pc sp tls : BitVec 64) (g : Vector (BitVec 64) 31) (m : Std.ExtHashMap Nat (BitVec 8))
local notation "st" => initialAt tg pc sp tls g m

theorem initial_mem : (st).mem = m := rfl

theorem chip : ChipPremises st := by
  have h := W11.chip
  have c := h.census
  have e := c.encoding
  refine ⟨h.aa64el0,h.noAArch32Above,h.implementationParameters,h.securityEncoding,?_,
    h.intCfg,h.nonSecure,h.gcsEnRes0,h.ls64Dep,h.noMteStoreOnly,h.mte4PAuth2,h.el3SysTrapRes0⟩
  exact ⟨c.debugResources,c.pmuCounters,c.paMax,c.zeroBlock,c.brbeRecords,c.rmeDependencies,
    e.res0Walk,e.mairEncodings,e.gptConfig,e.realmEL2⟩

private theorem atomEq (a : Atom) (ha : a ∈ kernelMaintainedCfgAtoms) :
    a.holds (st).regs = a.holds W11.st.regs := by
  cases a with
  | sys64 k lo w v =>
    have hk : k ≠ .TPIDR_EL0 := by
      intro hk
      subst k
      simp [kernelMaintainedCfgAtoms] at ha
    have ht : k ≠ .TCR_EL2 := by
      intro ht
      subst k
      simp [kernelMaintainedCfgAtoms] at ha
    simp only [initialAt,Atom.holds,RegMap.set,hk,ht,ite_false]
  | _ => rfl

theorem software : KernelMaintainedCfg (st).regs :=
  ⟨fun a ha => (atomEq (tg := tg) pc sp tls g m a ha).trans (W11.software.atoms a ha),
    W11.software.edscrNonDebug,W11.software.mair,by
      change EL0E0pd1Of W11.st.regs.FeatureImpl (W11.st.regs.bank_BitVec_64 .SCR_EL3)
        (W11.st.regs.bank_BitVec_64 .HCR_EL2) (W11.st.regs.bank_BitVec_64 .TCR_EL1)
        (tcr tg) (W11.st.regs.bank_BitVec_32 .SCR)
      unfold EL0E0pd1Of
      cases tg <;> decide +kernel⟩

theorem off : Debug.Off st := by
  have h := chip (tg := tg) pc sp tls g m
  exact debugOff_transport W11.off
    ⟨rfl,rfl,h.noAArch32Above,h.securityEncoding,h.aa64el0,h.census.pmuCounters⟩
    h.nonSecure (software pc sp tls g m) rfl rfl rfl rfl rfl

theorem os (db : DataMemoryBacked st) : OsMaintainedPremises st := by
  have h := W11.maintained
  refine ⟨software pc sp tls g m,off pc sp tls g m,h.catchQuiet,
    ⟨h.cycleReady.emulatorOff,h.cycleReady.edesrZero⟩,h.syncCfg,⟨rfl,rfl,?_⟩,h.pmuUserOff,rfl,db⟩
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (db.cfg 0)
  obtain ⟨_,fc⟩ := arch_ArchFacts_Translate.cfgAt_facts hc
  rw [step_S3MemHelpers.alignmentEnforced_of_regime (t := st)
    rfl (chip (tg := tg) pc sp tls g m).noAArch32Above fc.v1 fc.regime]
  split
  · exact (show some (_get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get W11.st.regs) == 1#1) =
      some false by decide +kernel)
  · exact (show some (_get_SCTLR_EL1_Type_A (Register.SCTLR_EL1.get W11.st.regs) == 1#1) =
      some false by decide +kernel)

theorem reset : seeReset st = st := by
  have h : (st).regs.bank_Int .SEE = -1 := rfl
  have e : Register.SEE.set (-1) (st).regs = (st).regs := by
    simp only [Register.SEE, Regs.ref_Int_set]
    rw [← h, LocAlg.regmap_set_self]
  unfold seeReset
  rw [e]

theorem entryRun : EntryRun st := by
  obtain ⟨_,_,r,_,_⟩ := W11.fetch
  exact ⟨r.el0,r.aarch64,r.seeClean,r.noTx,r.hnoReset,r.hnoIllegal⟩

theorem quiet : QuietPend (st).regs := IsaWitness.Release.Export.CardProgress.quietPend_w11

theorem scope : CfgScope st := W11.cfgScope

theorem hyp {real : Type} [SailReal real] [SailReal.Laws real] {C : Summary}
    (facts : EntryFacts real fullInventory C) (pc0 : pc = C.entry) (pre : C.Pre st)
    (db : DataMemoryBacked st) (outside : ¬ C.Region g[30]) :
    Hyp I0 rfl real fullInventory C st := by
  refine ⟨pc0,pre,?_,quiet pc sp tls g m,outside⟩
  refine entryReady facts (s := st) pc0 pre ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [reset]
  · exact chip pc sp tls g m
  · exact os pc sp tls g m db
  · exact entryRun pc sp tls g m
  · exact scope pc sp tls g m
  · exact W11.maintained.cycleReady.emulatorOff
  · exact (show userP W11.st by unfold userP; decide +kernel)
  · obtain ⟨_,_,_,_,ls⟩ := W11.fetch
    exact ls
  · rfl
  · rfl

end IsaWitness.Release.TwoRun.CalleeSummary.EntryW11
