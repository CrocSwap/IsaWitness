/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.RegCycle
public import IsaWitness.Release.Function.IsCanonical.Avoid2
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Flags
public import IsaWitness.ModelIface.Arch.Export.KitIscZ
/-!
# `Release.Function.IsCanonical.Tst`: the early exit's guard `tst` (D2496 Ph1)

Step 11, `tst x16, #0xffffffff00000000` (`ANDS` immediate into `xzr`): the GPRs are kept and `Z`
is set from the masked OR of the limb slots, which the early-exit guard makes nonzero, so the
`b.eq` at step 12 falls through (`ne_of_flags`).
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false


/-- **`B.EQ` fails** when `Z = 0`. -/
theorem ne_of_flags (p : ProcState) (h : p.Z = 0#1) :
    IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 p = false := by
  rw [KitL1.holds_nzcv, h]
  rcases Push.bit1_cases p.N with hn | hn <;> rcases Push.bit1_cases p.C with hc | hc <;>
    rcases Push.bit1_cases p.V with hv | hv <;> rw [hn, hc, hv] <;> decide

/-- **The logical flags' `Z`** is `0` at a nonzero 64-bit result. -/
theorem flagsZ_ne {v : BitVec 64} (h : v ≠ 0#64) :
    Sail.BitVec.extractLsb (IsaWitness.Forms.Impl.Forms.LogicalImm.flags v) 2 2 = 0#1 := by
  unfold IsaWitness.Forms.Impl.Forms.LogicalImm.flags
  have h' : (v == 0) = false := beq_false_of_ne h
  rw [IsaWitness.ModelIface.KitIscZ.isZeroBit64, h']
  generalize BitVec.setWidth 1 _ = n
  rcases Push.bit1_cases n with rfl | rfl <;> decide

/-- Word 11's fields' mask. -/
theorem tst_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalImm.execSpec .LogicalOp_AND true).prog x11 =
      regProg [3943] (IsaWitness.Forms.Impl.Forms.LogicalImm.resultRegs .LogicalOp_AND true 31#5
          16#5 0xffffffff00000000#64)
        (IsaWitness.Forms.Impl.Forms.LogicalImm.resultFootprint true 31#5) := by
  rw [KitL1.logicalImm_prog _ _ _ (by decide +kernel) (by decide +kernel)]
  have hm : ((IsaWitness.Forms.Impl.Forms.LogicalImm.masks x11).get (by decide +kernel)).1 =
      0xffffffff00000000#64 := by
    apply BitVec.eq_of_toNat_eq
    decide +kernel
  rw [hm]
  rfl

section HM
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
  {real : Type} [SailReal real] [SailReal.Laws real]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

/-- **Trace step 11** (`tst x16, #0xffffffff00000000`). -/
theorem hM11 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 11 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 12 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 11 _
    IsaWitness.Forms.Impl.Forms.LogicalImm.Ands.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalImm.resultRegs .LogicalOp_AND true 31#5 16#5
        0xffffffff00000000#64)
    (IsaWitness.Forms.Impl.Forms.LogicalImm.resultFootprint true 31#5) x11 enc_11
    (guardedCases_shape _ _ _ _ x11 (by decide +kernel) _ _ _ tst_prog real)
    (KitL1.logicalImm_hW _ _ _ _ _) 31
    (fun u => Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND 16#5 0xffffffff00000000#64
        (KitL1.gprVec u)) 64)
    (KitL1.hWg_of_gpr _ 31 (fun g => Sail.BitVec.zeroExtend
      (KitL1.logicalImmG .LogicalOp_AND 16#5 0xffffffff00000000#64 g) 64)
      (KitL1.logicalImm_hWg _ _ _ _ _))
    (fun u => IsaWitness.Forms.Impl.Forms.LogicalImm.flags (KitL1.logicalImmG .LogicalOp_AND 16#5
        0xffffffff00000000#64 (KitL1.gprVec u)))
    (KitL1.logicalImm_hWf .LogicalOp_AND 31#5 16#5 0xffffffff00000000#64)
    (KitL1.logicalImm_kept _ _ _ _ _ (Or.inr rfl)) (fun u h => h) s t hR hcyc
  have hv : KitL1.logicalImmG .LogicalOp_AND 16#5 0xffffffff00000000#64 (KitL1.gprVec (projRegs s))
      =
      e.oAll &&& 0xffffffff00000000#64 := by
    rw [KitL1.gprVec_projRegs]
    show s.regs.gpr[16] &&& _ = _
    rw [hInv.gpr, e.g11_16]
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 11 hInv hR hav_11 hcyc hout
    ?_ (fun _ => ne_of_flags _ ?_)⟩
  · rw [Push.set31, hInv.gpr]
    rfl
  · obtain ⟨-, -, ⟨-, hZ, -, -⟩, -⟩ := hout
    rw [hZ, hv]
    exact flagsZ_ne hok.hi

end HM

end IsaWitness.Release.Function.IsCanonical
