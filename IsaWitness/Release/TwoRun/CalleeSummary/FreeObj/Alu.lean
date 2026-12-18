/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Alu
public import IsaWitness.Release.Export.SvebCardKit
public import IsaWitness.Release.Export.KitL1Bitfield
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Flags
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export
open IsaWitness.Forms.Impl
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxRecDepth 100000

def lsrW8 : Forms.MaskImmediate.Fields := ⟨0#1, 0#1, 24#6, 31#6, 9#5, 8#5⟩
theorem encode_lsrW8 : Forms.Bitfield.Ubfm.data.encode lsrW8 = 0x53187d28#32 := by decide +kernel
theorem lsrW8_hm : (Forms.Bitfield.masks lsrW8).isSome = true := by decide +kernel
abbrev lsrW8W := ((Forms.Bitfield.masks lsrW8).get lsrW8_hm).1
abbrev lsrW8T := ((Forms.Bitfield.masks lsrW8).get lsrW8_hm).2
theorem lsrW8_prog : (Forms.Bitfield.execSpec false true).prog lsrW8 =
    regProg [] (Forms.Bitfield.writeResult false true lsrW8 lsrW8W lsrW8T)
      (Forms.Bitfield.footprint lsrW8) :=
  kit_bitfield_prog false true lsrW8 (by decide +kernel) lsrW8_hm

open Push (subsImm_prog)
open DecRef (bitfieldG_32 lsr32 operandG_32)
theorem lsrW8_val (g : Vector (BitVec 64) 31) :
    KitL1.bitfieldG false true lsrW8 lsrW8W lsrW8T g = ((g[9].setWidth 32) >>> 24).setWidth 64 := by
  rw [bitfieldG_32 lsrW8 (by decide +kernel)]
  rw [lsr32 _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)]
  rw [operandG_32 _ g (by decide)]
  simp [lsrW8]

def cmp247 : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨0#1, 31#5, 8#5, 247#12, 0#1⟩
theorem encode_cmp247 : IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data.encode cmp247 =
    0x7103dd1f#32 := by decide +kernel

def cmp245 : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨0#1, 31#5, 8#5, 245#12, 0#1⟩
theorem encode_cmp245 : IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data.encode cmp245 =
    0x7103d51f#32 := by decide +kernel

def cmp246 : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨0#1, 31#5, 8#5, 246#12, 0#1⟩
theorem encode_cmp246 : IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data.encode cmp246 =
    0x7103d91f#32 := by decide +kernel

section Alu
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws


theorem lsrW8Step (k : Nat) (hwk : words k = 0x53187d28#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    Step.RegOut (words k) s t 8
      (KitL1.bitfieldG false true lsrW8 lsrW8W lsrW8T (KitL1.gprVec (projRegs s)))
      (KitL1.userNZCV (projRegs s)) :=
  Step.nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
    Forms.Bitfield.Ubfm.data rfl (by rw [hwk]; decide +kernel) _ _ _
    (Forms.Bitfield.writeResult false true
      lsrW8 lsrW8W lsrW8T)
    (Forms.Bitfield.footprint lsrW8) lsrW8
    (encode_lsrW8.trans hwk.symm)
    (guardedCases_shape _ _ _ _ lsrW8 (by decide +kernel) _ _ _ lsrW8_prog real)
    (KitL1.bitfield_hW _ _ _ _ _) 8
    (fun u => KitL1.bitfieldG false true lsrW8 lsrW8W lsrW8T (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 8 (fun g => KitL1.bitfieldG false true lsrW8 lsrW8W lsrW8T g)
      (KitL1.bitfield_hWg _ _ _ _ _))
    KitL1.userNZCV (KitL1.hWf_keep _ (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).1))
    (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).2) hsl s t hR hcyc


theorem cmp247Step (k : Nat) (hwk : words k = 0x7103dd1f#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    Step.RegOut (words k) s t 31 (KitL1.addSubImmU true cmp247 (projRegs s)).1
      (KitL1.addSubImmU true cmp247 (projRegs s)).2 :=
  Step.nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data rfl
    (by rw [hwk]; decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true cmp247)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true cmp247) cmp247
        (encode_cmp247.trans hwk.symm)
    (SvebM1b.btiCases_shape
      _ _ _ cmp247 _ _ _ (subsImm_prog cmp247) real)
    (KitL1.addSubImm_hW true true cmp247) 31 (fun u => (KitL1.addSubImmU true cmp247 u).1)
    (KitL1.addSubImm_hWg true true cmp247) (fun u => (KitL1.addSubImmU true cmp247 u).2)
    (KitL1.addSubImm_hWf true cmp247) (KitL1.addSubImm_hK true true cmp247 (Or.inr rfl))
    hsl s t hR hcyc


theorem cmp245Step (k : Nat) (hwk : words k = 0x7103d51f#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    Step.RegOut (words k) s t 31 (KitL1.addSubImmU true cmp245 (projRegs s)).1
      (KitL1.addSubImmU true cmp245 (projRegs s)).2 :=
  Step.nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data rfl
    (by rw [hwk]; decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true cmp245)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true cmp245) cmp245
        (encode_cmp245.trans hwk.symm)
    (SvebM1b.btiCases_shape
      _ _ _ cmp245 _ _ _ (subsImm_prog cmp245) real)
    (KitL1.addSubImm_hW true true cmp245) 31 (fun u => (KitL1.addSubImmU true cmp245 u).1)
    (KitL1.addSubImm_hWg true true cmp245) (fun u => (KitL1.addSubImmU true cmp245 u).2)
    (KitL1.addSubImm_hWf true cmp245) (KitL1.addSubImm_hK true true cmp245 (Or.inr rfl))
    hsl s t hR hcyc


theorem cmp246Step (k : Nat) (hwk : words k = 0x7103d91f#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    Step.RegOut (words k) s t 31 (KitL1.addSubImmU true cmp246 (projRegs s)).1
      (KitL1.addSubImmU true cmp246 (projRegs s)).2 :=
  Step.nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data rfl
    (by rw [hwk]; decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true cmp246)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true cmp246) cmp246
        (encode_cmp246.trans hwk.symm)
    (SvebM1b.btiCases_shape
      _ _ _ cmp246 _ _ _ (subsImm_prog cmp246) real)
    (KitL1.addSubImm_hW true true cmp246) 31 (fun u => (KitL1.addSubImmU true cmp246 u).1)
    (KitL1.addSubImm_hWg true true cmp246) (fun u => (KitL1.addSubImmU true cmp246 u).2)
    (KitL1.addSubImm_hWf true cmp246) (KitL1.addSubImm_hK true true cmp246 (Or.inr rfl))
    hsl s t hR hcyc

end Alu

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
