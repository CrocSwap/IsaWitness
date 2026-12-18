/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Holds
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
open Push (subsImm_prog)
open DecRef (lsrX9 lsrX9W lsrX9T lsrX9_hm encode_lsrX9 lsrX9_prog
  ubfxX10 ubfxX10W ubfxX10T ubfxX10_hm encode_ubfxX10 ubfxX10_prog
  andX9 andX9_prog encode_andX9 movX1 movX1_prog encode_movX1 subsW8 encode_subsW8)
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


theorem lsrW8Keep (k : Nat) (hwk : words k = 0x53187d28#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      SvebM1b.ExtraKept s.regs t.regs :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _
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
    (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).2)
    (KitL1.bitfield_hWx _ _ _ _ _) hsl s t hR hcyc

theorem cmp247Keep (k : Nat) (hwk : words k = 0x7103dd1f#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      SvebM1b.ExtraKept s.regs t.regs :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _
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
    (KitL1.addSubImm_hWx _ _ _) hsl s t hR hcyc

theorem cmp245Keep (k : Nat) (hwk : words k = 0x7103d51f#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      SvebM1b.ExtraKept s.regs t.regs :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _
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
    (KitL1.addSubImm_hWx _ _ _) hsl s t hR hcyc

theorem cmp246Keep (k : Nat) (hwk : words k = 0x7103d91f#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      SvebM1b.ExtraKept s.regs t.regs :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _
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
    (KitL1.addSubImm_hWx _ _ _) hsl s t hR hcyc

theorem adrpX8Keep (k : Nat) (hwk : words k = 0xb0001a28#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      SvebM1b.ExtraKept s.regs t.regs :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _
      IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.data rfl
    (by rw [hwk]; decide +kernel) _ _ _ (KitL1.addrRelW true adrpX8O)
    (IsaWitness.Forms.Impl.GprResult.footprint adrpX8O.Rd) adrpX8 (encode_adrpX8.trans hwk.symm)
    (SvebM1b.btiCases_shape _ _ _ adrpX8 _ _ _
      (KitL1.addrRel_prog true IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.operands adrpX8)
      real)
    (KitL1.addrRel_hW true adrpX8O) 8 (KitL1.addrRelU true adrpX8O)
    (KitL1.addrRel_hWg true adrpX8O) KitL1.userNZCV (KitL1.addrRel_hWf_keep true adrpX8O)
    (KitL1.addrRel_hK true adrpX8O)
    (KitL1.addrRel_hWx _ _) hsl s t hR hcyc

theorem lsrX9Keep (k : Nat) (hwk : words k = 0xd35afc09#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      SvebM1b.ExtraKept s.regs t.regs :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _
    Forms.Bitfield.Ubfm.data rfl (by rw [hwk]; decide +kernel) _ _ _
    (Forms.Bitfield.writeResult false true
      lsrX9 lsrX9W lsrX9T)
    (Forms.Bitfield.footprint lsrX9) lsrX9
    (encode_lsrX9.trans hwk.symm)
    (guardedCases_shape _ _ _ _ lsrX9 (by decide +kernel) _ _ _ lsrX9_prog real)
    (KitL1.bitfield_hW _ _ _ _ _) 9
    (fun u => KitL1.bitfieldG false true lsrX9 lsrX9W lsrX9T (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 9 (fun g => KitL1.bitfieldG false true lsrX9 lsrX9W lsrX9T g)
      (KitL1.bitfield_hWg _ _ _ _ _))
    KitL1.userNZCV (KitL1.hWf_keep _ (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).1))
    (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).2)
    (KitL1.bitfield_hWx _ _ _ _ _) hsl s t hR hcyc

theorem ubfxX10Keep (k : Nat) (hwk : words k = 0xd350700a#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      SvebM1b.ExtraKept s.regs t.regs :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _
    Forms.Bitfield.Ubfm.data rfl (by rw [hwk]; decide +kernel) _ _ _
    (Forms.Bitfield.writeResult false true
      ubfxX10 ubfxX10W ubfxX10T)
    (Forms.Bitfield.footprint ubfxX10) ubfxX10
    (encode_ubfxX10.trans hwk.symm)
    (guardedCases_shape _ _ _ _ ubfxX10 (by decide +kernel) _ _ _ ubfxX10_prog real)
    (KitL1.bitfield_hW _ _ _ _ _) 10
    (fun u => KitL1.bitfieldG false true ubfxX10 ubfxX10W ubfxX10T (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 10 (fun g => KitL1.bitfieldG false true ubfxX10 ubfxX10W ubfxX10T g)
      (KitL1.bitfield_hWg _ _ _ _ _))
    KitL1.userNZCV (KitL1.hWf_keep _ (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).1))
    (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).2)
    (KitL1.bitfield_hWx _ _ _ _ _) hsl s t hR hcyc

theorem movX1Keep (k : Nat) (hwk : words k = 0xaa0003e1#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      SvebM1b.ExtraKept s.regs t.regs :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _
      Forms.LogicalShift.Orr.data rfl
    (by rw [hwk]; decide +kernel) _ _ _
    (Forms.LogicalShift.writeResult .LogicalOp_ORR false false (Forms.LogicalShift.Orr.operands
        movX1))
    (Forms.LogicalShift.footprint false (Forms.LogicalShift.Orr.operands movX1)) movX1
        (encode_movX1.trans hwk.symm)
    (SvebM1b.btiCases_shape
      _ _ _ movX1 _ _ _ movX1_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 1
    (fun u => (Forms.LogicalShift.result .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands
        movX1)
      (KitL1.onGpr (KitL1.gprVec u))).1)
    (KitL1.hWg_of_gpr _ 1 (fun g =>
        (Forms.LogicalShift.result .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands movX1)
            (KitL1.onGpr g)).1)
      (KitL1.logical_hWgA .LogicalOp_ORR false false (Forms.LogicalShift.Orr.operands movX1)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands
        movX1))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r)
    (KitL1.logical_hWx _ _ _ _) hsl s t hR hcyc

theorem andX9Keep (k : Nat) (hwk : words k = 0x927d8929#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      SvebM1b.ExtraKept s.regs t.regs :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _
    Forms.LogicalImm.And.data rfl (by rw [hwk]; decide +kernel) _ _ _
    (Forms.LogicalImm.resultRegs .LogicalOp_AND false 9#5 9#5 0x3ffffffff8#64)
    (Forms.LogicalImm.resultFootprint false 9#5) andX9 (encode_andX9.trans hwk.symm)
    (guardedCases_shape _ _ _ _ andX9 (by decide +kernel) _ _ _ andX9_prog real)
    (KitL1.logicalImm_hW _ _ _ _ _) 9
    (fun u => Sail.BitVec.zeroExtend
      (KitL1.logicalImmG .LogicalOp_AND 9#5 0x3ffffffff8#64 (KitL1.gprVec u)) 64)
    (KitL1.hWg_of_gpr _ 9 (fun g => Sail.BitVec.zeroExtend
      (KitL1.logicalImmG .LogicalOp_AND 9#5 0x3ffffffff8#64 g) 64)
      (KitL1.logicalImm_hWg _ _ _ _ _))
    KitL1.userNZCV (KitL1.hWf_keep _ (fun _ => rfl))
    (KitL1.logicalImm_kept _ _ _ _ _ (Or.inl (by decide)))
    (KitL1.logicalImm_hWx _ _ _ _ _) hsl s t hR hcyc

theorem subsW8Keep (k : Nat) (hwk : words k = 0x71000528#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      SvebM1b.ExtraKept s.regs t.regs :=
  Step.regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data rfl
    (by rw [hwk]; decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true subsW8)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true subsW8) subsW8
        (encode_subsW8.trans hwk.symm)
    (SvebM1b.btiCases_shape
      _ _ _ subsW8 _ _ _ (subsImm_prog subsW8) real)
    (KitL1.addSubImm_hW true true subsW8) 8 (fun u => (KitL1.addSubImmU true subsW8 u).1)
    (KitL1.addSubImm_hWg true true subsW8) (fun u => (KitL1.addSubImmU true subsW8 u).2)
    (KitL1.addSubImm_hWf true subsW8) (KitL1.addSubImm_hK true true subsW8 (by decide))
    (KitL1.addSubImm_hWx _ _ _) hsl s t hR hcyc

end Alu

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
