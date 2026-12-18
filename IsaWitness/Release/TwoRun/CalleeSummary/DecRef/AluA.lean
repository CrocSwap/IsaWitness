/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Alu
/-!
# `Release.TwoRun.CalleeSummary.DecRef.AluA`: the Local path's `orr`/`subs` words (D2309 C3)

As `Push.Alu`, each a `Step.nzcvStep` instance at any trace index `k` whose word is the named
encoding (generic in `inv`, `words`, `Site`):
* `cmpW9Step` (`cmp w9, #0x3c`, `0x7100f13f`) and `subsW8Step` (`subs w8, w9, #1`, `0x71000528`);
* `movX19ZStep` (`mov x19, xzr`, `0xaa1f03f3`), `movX1Step` (`mov x1, x0`, `0xaa0003e1`),
  `movX0Step` (`mov x0, x19`, `0xaa1303e0`).
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export
open Push (subsImm_prog)
open IsaWitness.Forms.Impl
set_option linter.unusedSectionVars false
set_option autoImplicit false

def cmpW9 : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨0#1, 31#5, 9#5, 0x3c#12, 0#1⟩
def subsW8 : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨0#1, 8#5, 9#5, 1#12, 0#1⟩
theorem encode_cmpW9 : IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data.encode cmpW9 =
    0x7100f13f#32 := by decide +kernel
theorem encode_subsW8 : IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data.encode subsW8 =
    0x71000528#32 := by decide +kernel

/-- The fields of `mov x19, xzr` (`orr`, shifted register). -/
def movX19Z : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 31#5, 0#6, 31#5, 19#5⟩
theorem encode_movX19Z : Forms.LogicalShift.Orr.data.encode movX19Z = 0xaa1f03f3#32 := by
    decide +kernel
theorem movX19Z_prog :
    (Forms.LogicalShift.execSpec .LogicalOp_ORR false false Forms.LogicalShift.Orr.operands).prog
        movX19Z =
      SvebM1b.regProg Forms.LogicalShift.sites
        (Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (Forms.LogicalShift.Orr.operands movX19Z))
        (Forms.LogicalShift.footprint false (Forms.LogicalShift.Orr.operands movX19Z)) := rfl

/-- The fields of `mov x1, x0` (`orr`, shifted register). -/
def movX1 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 0#5, 0#6, 31#5, 1#5⟩
theorem encode_movX1 : Forms.LogicalShift.Orr.data.encode movX1 = 0xaa0003e1#32 := by decide +kernel
theorem movX1_prog :
    (Forms.LogicalShift.execSpec .LogicalOp_ORR false false Forms.LogicalShift.Orr.operands).prog
        movX1 =
      SvebM1b.regProg Forms.LogicalShift.sites
        (Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (Forms.LogicalShift.Orr.operands movX1))
        (Forms.LogicalShift.footprint false (Forms.LogicalShift.Orr.operands movX1)) := rfl

/-- The fields of `mov x0, x19` (`orr`, shifted register). -/
def movX0 : Forms.LogicalShift.Orr.Fields := ⟨1#1, 0#2, 19#5, 0#6, 31#5, 0#5⟩
theorem encode_movX0 : Forms.LogicalShift.Orr.data.encode movX0 = 0xaa1303e0#32 := by decide +kernel
theorem movX0_prog :
    (Forms.LogicalShift.execSpec .LogicalOp_ORR false false Forms.LogicalShift.Orr.operands).prog
        movX0 =
      SvebM1b.regProg Forms.LogicalShift.sites
        (Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (Forms.LogicalShift.Orr.operands movX0))
        (Forms.LogicalShift.footprint false (Forms.LogicalShift.Orr.operands movX0)) := rfl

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


theorem cmpW9Step (k : Nat) (hwk : words k = 0x7100f13f#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    Step.RegOut (words k) s t 31 (KitL1.addSubImmU true cmpW9 (projRegs s)).1
      (KitL1.addSubImmU true cmpW9 (projRegs s)).2 :=
  Step.nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data rfl
    (by rw [hwk]; decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true cmpW9)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true cmpW9) cmpW9
        (encode_cmpW9.trans hwk.symm)
    (SvebM1b.btiCases_shape
      _ _ _ cmpW9 _ _ _ (subsImm_prog cmpW9) real)
    (KitL1.addSubImm_hW true true cmpW9) 31 (fun u => (KitL1.addSubImmU true cmpW9 u).1)
    (KitL1.addSubImm_hWg true true cmpW9) (fun u => (KitL1.addSubImmU true cmpW9 u).2)
    (KitL1.addSubImm_hWf true cmpW9) (KitL1.addSubImm_hK true true cmpW9 (Or.inr rfl))
    hsl s t hR hcyc

theorem subsW8Step (k : Nat) (hwk : words k = 0x71000528#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    Step.RegOut (words k) s t 8 (KitL1.addSubImmU true subsW8 (projRegs s)).1
      (KitL1.addSubImmU true subsW8 (projRegs s)).2 :=
  Step.nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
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
    hsl s t hR hcyc

theorem movX19ZStep (k : Nat) (hwk : words k = 0xaa1f03f3#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    Step.RegOut (words k) s t 19
      (Forms.LogicalShift.result .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands movX19Z)
        (KitL1.onGpr (KitL1.gprVec (projRegs s)))).1
      (KitL1.userNZCV (projRegs s)) :=
  Step.nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
      Forms.LogicalShift.Orr.data rfl
    (by rw [hwk]; decide +kernel) _ _ _
    (Forms.LogicalShift.writeResult .LogicalOp_ORR false false (Forms.LogicalShift.Orr.operands
        movX19Z))
    (Forms.LogicalShift.footprint false (Forms.LogicalShift.Orr.operands movX19Z)) movX19Z
        (encode_movX19Z.trans hwk.symm)
    (SvebM1b.btiCases_shape
      _ _ _ movX19Z _ _ _ movX19Z_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 19
    (fun u => (Forms.LogicalShift.result .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands
        movX19Z)
      (KitL1.onGpr (KitL1.gprVec u))).1)
    (KitL1.hWg_of_gpr _ 19 (fun g =>
        (Forms.LogicalShift.result .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands movX19Z)
            (KitL1.onGpr g)).1)
      (KitL1.logical_hWgA .LogicalOp_ORR false false (Forms.LogicalShift.Orr.operands movX19Z)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands
        movX19Z))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) hsl s t hR hcyc

theorem movX1Step (k : Nat) (hwk : words k = 0xaa0003e1#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    Step.RegOut (words k) s t 1
      (Forms.LogicalShift.result .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands movX1)
        (KitL1.onGpr (KitL1.gprVec (projRegs s)))).1
      (KitL1.userNZCV (projRegs s)) :=
  Step.nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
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
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) hsl s t hR hcyc

theorem movX0Step (k : Nat) (hwk : words k = 0xaa1303e0#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    Step.RegOut (words k) s t 0
      (Forms.LogicalShift.result .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands movX0)
        (KitL1.onGpr (KitL1.gprVec (projRegs s)))).1
      (KitL1.userNZCV (projRegs s)) :=
  Step.nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
      Forms.LogicalShift.Orr.data rfl
    (by rw [hwk]; decide +kernel) _ _ _
    (Forms.LogicalShift.writeResult .LogicalOp_ORR false false (Forms.LogicalShift.Orr.operands
        movX0))
    (Forms.LogicalShift.footprint false (Forms.LogicalShift.Orr.operands movX0)) movX0
        (encode_movX0.trans hwk.symm)
    (SvebM1b.btiCases_shape
      _ _ _ movX0 _ _ _ movX0_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 0
    (fun u => (Forms.LogicalShift.result .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands
        movX0)
      (KitL1.onGpr (KitL1.gprVec u))).1)
    (KitL1.hWg_of_gpr _ 0 (fun g =>
        (Forms.LogicalShift.result .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands movX0)
            (KitL1.onGpr g)).1)
      (KitL1.logical_hWgA .LogicalOp_ORR false false (Forms.LogicalShift.Orr.operands movX0)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false (Forms.LogicalShift.Orr.operands
        movX0))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) hsl s t hR hcyc

end Alu
end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
