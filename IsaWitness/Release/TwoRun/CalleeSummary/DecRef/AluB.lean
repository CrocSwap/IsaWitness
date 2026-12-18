/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Alu
public import IsaWitness.Release.Export.SvebCardKit
public import IsaWitness.Release.Export.KitL1Bitfield
/-!
# `Release.TwoRun.CalleeSummary.DecRef.AluB`: bitfield and `and` words (D2309 C3)

As `Push.Alu` / `Alloc.Mask`, `Step.nzcvStep` instances at any index `k` (generic in `inv`, `words`,
`Site`):
* UBFM (`KitL1.bitfield_*`): `lsrW9Step` (`lsr w9, w8, #26`), `lsrX8Step` (`lsr x8, x8, #13`),
  `lsrX9Step` (`lsr x9, x0, #26`), `ubfxX10Step` (`ubfx x10, x0, #16, #13`);
* AND (immediate, `KitL1.logicalImm_*`): `andX22Step` (`and x22, x8, #0x7f8`), `andX9Step`
  (`and x9, x9, #0x3ffffffff8`).
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export
open IsaWitness.Forms.Impl
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxRecDepth 100000

def lsrW9 : Forms.MaskImmediate.Fields := ⟨0#1, 0#1, 26#6, 31#6, 8#5, 9#5⟩
theorem encode_lsrW9 : Forms.Bitfield.Ubfm.data.encode lsrW9 = 0x531a7d09#32 := by decide +kernel
theorem lsrW9_hm : (Forms.Bitfield.masks lsrW9).isSome = true := by decide +kernel
abbrev lsrW9W := ((Forms.Bitfield.masks lsrW9).get lsrW9_hm).1
abbrev lsrW9T := ((Forms.Bitfield.masks lsrW9).get lsrW9_hm).2
theorem lsrW9_prog : (Forms.Bitfield.execSpec false true).prog lsrW9 =
    regProg [] (Forms.Bitfield.writeResult false true lsrW9 lsrW9W lsrW9T)
      (Forms.Bitfield.footprint lsrW9) :=
  kit_bitfield_prog false true lsrW9 (by decide +kernel) lsrW9_hm

def lsrX8 : Forms.MaskImmediate.Fields := ⟨1#1, 1#1, 13#6, 63#6, 8#5, 8#5⟩
theorem encode_lsrX8 : Forms.Bitfield.Ubfm.data.encode lsrX8 = 0xd34dfd08#32 := by decide +kernel
theorem lsrX8_hm : (Forms.Bitfield.masks lsrX8).isSome = true := by decide +kernel
abbrev lsrX8W := ((Forms.Bitfield.masks lsrX8).get lsrX8_hm).1
abbrev lsrX8T := ((Forms.Bitfield.masks lsrX8).get lsrX8_hm).2
theorem lsrX8_prog : (Forms.Bitfield.execSpec false true).prog lsrX8 =
    regProg [] (Forms.Bitfield.writeResult false true lsrX8 lsrX8W lsrX8T)
      (Forms.Bitfield.footprint lsrX8) :=
  kit_bitfield_prog false true lsrX8 (by decide +kernel) lsrX8_hm

def lsrX9 : Forms.MaskImmediate.Fields := ⟨1#1, 1#1, 26#6, 63#6, 0#5, 9#5⟩
theorem encode_lsrX9 : Forms.Bitfield.Ubfm.data.encode lsrX9 = 0xd35afc09#32 := by decide +kernel
theorem lsrX9_hm : (Forms.Bitfield.masks lsrX9).isSome = true := by decide +kernel
abbrev lsrX9W := ((Forms.Bitfield.masks lsrX9).get lsrX9_hm).1
abbrev lsrX9T := ((Forms.Bitfield.masks lsrX9).get lsrX9_hm).2
theorem lsrX9_prog : (Forms.Bitfield.execSpec false true).prog lsrX9 =
    regProg [] (Forms.Bitfield.writeResult false true lsrX9 lsrX9W lsrX9T)
      (Forms.Bitfield.footprint lsrX9) :=
  kit_bitfield_prog false true lsrX9 (by decide +kernel) lsrX9_hm

def ubfxX10 : Forms.MaskImmediate.Fields := ⟨1#1, 1#1, 16#6, 28#6, 0#5, 10#5⟩
theorem encode_ubfxX10 : Forms.Bitfield.Ubfm.data.encode ubfxX10 = 0xd350700a#32 := by
  decide +kernel
theorem ubfxX10_hm : (Forms.Bitfield.masks ubfxX10).isSome = true := by decide +kernel
abbrev ubfxX10W := ((Forms.Bitfield.masks ubfxX10).get ubfxX10_hm).1
abbrev ubfxX10T := ((Forms.Bitfield.masks ubfxX10).get ubfxX10_hm).2
theorem ubfxX10_prog : (Forms.Bitfield.execSpec false true).prog ubfxX10 =
    regProg [] (Forms.Bitfield.writeResult false true ubfxX10 ubfxX10W ubfxX10T)
      (Forms.Bitfield.footprint ubfxX10) :=
  kit_bitfield_prog false true ubfxX10 (by decide +kernel) ubfxX10_hm

def andX22 : Forms.MaskImmediate.Fields := ⟨1#1, 1#1, 61#6, 7#6, 8#5, 22#5⟩
theorem encode_andX22 : Forms.LogicalImm.And.data.encode andX22 = 0x927d1d16#32 := by decide +kernel
theorem andX22_prog :
    (Forms.LogicalImm.execSpec .LogicalOp_AND false).prog andX22 =
      regProg [3943]
        (Forms.LogicalImm.resultRegs .LogicalOp_AND false 22#5 8#5 0x7f8#64)
        (Forms.LogicalImm.resultFootprint false 22#5) := by
  rw [KitL1.logicalImm_prog _ _ _ (by decide +kernel) (by decide +kernel)]
  have hm : ((Forms.LogicalImm.masks andX22).get (by decide +kernel)).1 = 0x7f8#64 := by
    apply BitVec.eq_of_toNat_eq
    decide +kernel
  rw [hm]
  rfl

def andX9 : Forms.MaskImmediate.Fields := ⟨1#1, 1#1, 61#6, 34#6, 9#5, 9#5⟩
theorem encode_andX9 : Forms.LogicalImm.And.data.encode andX9 = 0x927d8929#32 := by decide +kernel
theorem andX9_prog :
    (Forms.LogicalImm.execSpec .LogicalOp_AND false).prog andX9 =
      regProg [3943]
        (Forms.LogicalImm.resultRegs .LogicalOp_AND false 9#5 9#5 0x3ffffffff8#64)
        (Forms.LogicalImm.resultFootprint false 9#5) := by
  rw [KitL1.logicalImm_prog _ _ _ (by decide +kernel) (by decide +kernel)]
  have hm : ((Forms.LogicalImm.masks andX9).get (by decide +kernel)).1 = 0x3ffffffff8#64 := by
    apply BitVec.eq_of_toNat_eq
    decide +kernel
  rw [hm]
  rfl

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


theorem lsrW9Step (k : Nat) (hwk : words k = 0x531a7d09#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    Step.RegOut (words k) s t 9
      (KitL1.bitfieldG false true lsrW9 lsrW9W lsrW9T (KitL1.gprVec (projRegs s)))
      (KitL1.userNZCV (projRegs s)) :=
  Step.nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
    Forms.Bitfield.Ubfm.data rfl (by rw [hwk]; decide +kernel) _ _ _
    (Forms.Bitfield.writeResult false true
      lsrW9 lsrW9W lsrW9T)
    (Forms.Bitfield.footprint lsrW9) lsrW9
    (encode_lsrW9.trans hwk.symm)
    (guardedCases_shape _ _ _ _ lsrW9 (by decide +kernel) _ _ _ lsrW9_prog real)
    (KitL1.bitfield_hW _ _ _ _ _) 9
    (fun u => KitL1.bitfieldG false true lsrW9 lsrW9W lsrW9T (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 9 (fun g => KitL1.bitfieldG false true lsrW9 lsrW9W lsrW9T g)
      (KitL1.bitfield_hWg _ _ _ _ _))
    KitL1.userNZCV (KitL1.hWf_keep _ (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).1))
    (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).2) hsl s t hR hcyc

theorem lsrX8Step (k : Nat) (hwk : words k = 0xd34dfd08#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    Step.RegOut (words k) s t 8
      (KitL1.bitfieldG false true lsrX8 lsrX8W lsrX8T (KitL1.gprVec (projRegs s)))
      (KitL1.userNZCV (projRegs s)) :=
  Step.nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
    Forms.Bitfield.Ubfm.data rfl (by rw [hwk]; decide +kernel) _ _ _
    (Forms.Bitfield.writeResult false true
      lsrX8 lsrX8W lsrX8T)
    (Forms.Bitfield.footprint lsrX8) lsrX8
    (encode_lsrX8.trans hwk.symm)
    (guardedCases_shape _ _ _ _ lsrX8 (by decide +kernel) _ _ _ lsrX8_prog real)
    (KitL1.bitfield_hW _ _ _ _ _) 8
    (fun u => KitL1.bitfieldG false true lsrX8 lsrX8W lsrX8T (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 8 (fun g => KitL1.bitfieldG false true lsrX8 lsrX8W lsrX8T g)
      (KitL1.bitfield_hWg _ _ _ _ _))
    KitL1.userNZCV (KitL1.hWf_keep _ (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).1))
    (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).2) hsl s t hR hcyc

theorem lsrX9Step (k : Nat) (hwk : words k = 0xd35afc09#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    Step.RegOut (words k) s t 9
      (KitL1.bitfieldG false true lsrX9 lsrX9W lsrX9T (KitL1.gprVec (projRegs s)))
      (KitL1.userNZCV (projRegs s)) :=
  Step.nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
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
    (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).2) hsl s t hR hcyc

theorem ubfxX10Step (k : Nat) (hwk : words k = 0xd350700a#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    Step.RegOut (words k) s t 10
      (KitL1.bitfieldG false true ubfxX10 ubfxX10W ubfxX10T (KitL1.gprVec (projRegs s)))
      (KitL1.userNZCV (projRegs s)) :=
  Step.nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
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
    (fun r => (KitL1.bitfield_kept _ _ _ _ _ r).2) hsl s t hR hcyc

theorem andX22Step (k : Nat) (hwk : words k = 0x927d1d16#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    Step.RegOut (words k) s t 22
      (Sail.BitVec.zeroExtend
        (KitL1.logicalImmG .LogicalOp_AND 8#5 0x7f8#64 (KitL1.gprVec (projRegs s))) 64)
      (KitL1.userNZCV (projRegs s)) :=
  Step.nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
    Forms.LogicalImm.And.data rfl (by rw [hwk]; decide +kernel) _ _ _
    (Forms.LogicalImm.resultRegs .LogicalOp_AND false 22#5 8#5 0x7f8#64)
    (Forms.LogicalImm.resultFootprint false 22#5) andX22 (encode_andX22.trans hwk.symm)
    (guardedCases_shape _ _ _ _ andX22 (by decide +kernel) _ _ _ andX22_prog real)
    (KitL1.logicalImm_hW _ _ _ _ _) 22
    (fun u => Sail.BitVec.zeroExtend
      (KitL1.logicalImmG .LogicalOp_AND 8#5 0x7f8#64 (KitL1.gprVec u)) 64)
    (KitL1.hWg_of_gpr _ 22 (fun g => Sail.BitVec.zeroExtend
      (KitL1.logicalImmG .LogicalOp_AND 8#5 0x7f8#64 g) 64)
      (KitL1.logicalImm_hWg _ _ _ _ _))
    KitL1.userNZCV (KitL1.hWf_keep _ (fun _ => rfl))
    (KitL1.logicalImm_kept _ _ _ _ _ (Or.inl (by decide))) hsl s t hR hcyc

theorem andX9Step (k : Nat) (hwk : words k = 0x927d8929#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    Step.RegOut (words k) s t 9
      (Sail.BitVec.zeroExtend
        (KitL1.logicalImmG .LogicalOp_AND 9#5 0x3ffffffff8#64 (KitL1.gprVec (projRegs s))) 64)
      (KitL1.userNZCV (projRegs s)) :=
  Step.nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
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
    (KitL1.logicalImm_kept _ _ _ _ _ (Or.inl (by decide))) hsl s t hR hcyc

end Alu
end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
