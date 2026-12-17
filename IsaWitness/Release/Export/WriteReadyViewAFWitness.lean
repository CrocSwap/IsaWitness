/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.WriteReadyViewAF
public import IsaWitness.Release.Export.IscStoreArm

/-!
# [X] `Release.Export.WriteReadyViewAFWitness`: D2049 witness for `WriteReadyViewAF` (D2169)

* `store_writeReady_af_at_iscVarW`: instantiates `store_writeReady_af` (without `hnu`) at
  `IscVarW.stS` to discharge `CardMemArm.storeUArm` on real cycles.
-/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.WriteReadyViewAFWitness
open Sail ArmFull
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.Release IsaWitness.Forms.Impl
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.S3RebuildStart
open IsaWitness.Release.Export.WriteReadyViewAF
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.L6Retry.fullInventory :=
  s3V2Facts_of_remaining IsaWitness.Release.Export.L6Retry.fullInstance rfl

/-- **`store_writeReady_af` (without `hnu`) discharges `CardMemArm.storeUArm`** at `IscVarW.stS`. -/
theorem store_writeReady_af_at_iscVarW (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real IsaWitness.Release.Export.L6Retry.fullInventory
        IscVarW.stS c acc 0xf900a008#32 sF ∧
      IsaWitness.Release.Export.CardCycle.FormRunOkAt real
        IsaWitness.Release.Export.L6Retry.fullInventory IscVarW.stS 0xf900a008#32 := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.L6Retry.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨c, acc, sF, B⟩ := IscStoreArm.startW real
  refine ⟨c, acc, sF, B, ?_⟩
  have H := B.H
  rw [IscVarW.seeReset_stS] at H
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hoff : Forms.LoadStore.StrImmU.offset IscStoreArm.strX = 0x140#64 := by decide +kernel
  have hd : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := rfl
  exact IsaWitness.Release.Export.CardMemArm.storeUArm
    (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
      (V := IsaWitness.Release.Export.L6Retry.quiet)) rfl
    (fun _ _ h => h) hS4 H 0xf900a008#32 Forms.LoadStore.StrImmU.data rfl IscStoreArm.clsW
    Forms.LoadStore.StrImmU.execSpec Forms.LoadStore.StrImmU.form.seeIndex [4525, 4526, 4527] rfl
    IscStoreArm.strX (by decide +kernel) 64 0#5 8#5 0x140#64 (by rw [← hoff]; rfl)
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
    (fun s0 ⟨sF, drawn, reach⟩ => by
      refine ⟨SvebM1b.site_bti hS4 _ H reach IscVarW.btype, fun h => absurd h (by decide), ?_⟩
      intro st D hr hm
      obtain ⟨-, -, hg⟩ := SvebM1b.site_view hCL hS4 H reach IscVarW.readDescDisjoint hr hm
      have hbase : KitStore.storeVAB 0#5 0x140#64 st.regs = 0x140#64 := by
        unfold KitStore.storeVAB KitLdpPost.baseVal IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
        rw [hg]
        have h31 : ¬ (0#5 : BitVec 5).toNat = 31 := by decide
        simp only [h31, ite_false]
        decide +kernel
      rw [hbase, hd]
      exact ⟨store_writeReady_af hCL hS4 H reach hr hm IscStoreArm.writableW (by decide)
        (.inr (.inr (.inr (.inl rfl)))) (fun h => by cases h) (by decide) _ D, by decide⟩)

end IsaWitness.Release.Export.WriteReadyViewAFWitness
