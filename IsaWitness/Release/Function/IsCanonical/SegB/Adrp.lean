/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Adrp
public import IsaWitness.Release.Export.KitL1Adrp
public import IsaWitness.Release.Export.KitL1Frame
/-!
# `Release.Function.IsCanonical.SegB.Adrp`: `adrp x10, 0x45a000` (word 27, I3b)

`Step.Adrp`'s `adrpX8` pattern for `isCanonical`'s GOT page: `adrpX10` (`immlo 0`, `immhi 0x9f`,
`Rd 10`, word `0x900013ea` at link `0x1de4dc`), `adrpX10_val_base` (at `pc = base + 0x1de4dc`,
4 KiB-aligned `base`, the value is `base + 0x45a000`), `adrpX10Step`, `adrpX10Keep`, `adrpX10At`.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
namespace IsaWitness.Release.Function.IsCanonical.SegB
open IsaWitness.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- The fields of `adrp x10, 0x45a000` (at `0x1de4dc`). -/
def adrpX10 : IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.Fields := ⟨0#2, 0x9f#19, 10#5⟩

/-- Its operands. -/
abbrev adrpX10O : IsaWitness.Forms.Impl.Forms.AddressRelative.Operands :=
  IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.operands adrpX10

theorem encode_adrpX10 :
    IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.data.encode adrpX10 = 0x900013ea#32 := by
  decide +kernel

private theorem adrpX10_page :
    KitL1.pageOf 0x1de4dc#64 +
        IsaWitness.Forms.Impl.Forms.AddressRelative.displacement true adrpX10O = 0x45a000#64 := by
  decide +kernel

/-- At `pc = 0x1de4dc` the `ADRP` value is `0x45a000`. -/
theorem adrpX10_val (u : UserRegs) (h : u.pc = 0x1de4dc#64) :
    KitL1.addrRelU true adrpX10O u = 0x45a000#64 := by
  have e := KitL1.adrpU_page adrpX10O u 0#64 0x1de4dc#64 (by rw [h]; decide) (by decide)
  rw [e, adrpX10_page]
  decide

/-- At `pc = base + 0x1de4dc` (4 KiB-aligned `base`) the value is `base + 0x45a000`. -/
theorem adrpX10_val_base (u : UserRegs) (base : BitVec 64) (h : u.pc = base + 0x1de4dc#64)
    (hb : base.toNat % 4096 = 0) :
    KitL1.addrRelU true adrpX10O u = base + 0x45a000#64 := by
  rw [KitL1.adrpU_page adrpX10O u base 0x1de4dc#64 h hb, adrpX10_page]

section Adrp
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

/-- **`adrp x10, 0x45a000`** at index `k`: PC + 4, `X10 := addrRelU`, flags/SP/TLS kept, and the
reach/memory pair. -/
theorem adrpX10Step (k : Nat) (hwk : words k = 0x900013ea#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    RegOut (words k) s t 10 (KitL1.addrRelU true adrpX10O (projRegs s))
      (KitL1.userNZCV (projRegs s)) :=
  nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
      IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.data rfl
    (by rw [hwk]; decide +kernel) _ _ _ (KitL1.addrRelW true adrpX10O)
    (IsaWitness.Forms.Impl.GprResult.footprint adrpX10O.Rd) adrpX10 (encode_adrpX10.trans hwk.symm)
    (SvebM1b.btiCases_shape _ _ _ adrpX10 _ _ _
      (KitL1.addrRel_prog true IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.operands adrpX10)
      real)
    (KitL1.addrRel_hW true adrpX10O) 10 (KitL1.addrRelU true adrpX10O)
    (KitL1.addrRel_hWg true adrpX10O) KitL1.userNZCV (KitL1.addrRel_hWf_keep true adrpX10O)
    (KitL1.addrRel_hK true adrpX10O) hsl s t hR hcyc

/-- The user frame of `adrpX10Step` (`Step.regKeep`). -/
theorem adrpX10Keep (k : Nat) (hwk : words k = 0x900013ea#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      SvebM1b.ExtraKept s.regs t.regs :=
  regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _
      IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.data rfl
    (by rw [hwk]; decide +kernel) _ _ _ (KitL1.addrRelW true adrpX10O)
    (IsaWitness.Forms.Impl.GprResult.footprint adrpX10O.Rd) adrpX10 (encode_adrpX10.trans hwk.symm)
    (SvebM1b.btiCases_shape _ _ _ adrpX10 _ _ _
      (KitL1.addrRel_prog true IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.operands adrpX10)
      real)
    (KitL1.addrRel_hW true adrpX10O) 10 (KitL1.addrRelU true adrpX10O)
    (KitL1.addrRel_hWg true adrpX10O) KitL1.userNZCV (KitL1.addrRel_hWf_keep true adrpX10O)
    (KitL1.addrRel_hK true adrpX10O) (KitL1.addrRel_hWx true adrpX10O) hsl s t hR hcyc

/-- **`adrpX10Step` at `_PC = base + 0x1de4dc`** (a 4 KiB-aligned load `base`; the signer is
PIE): `X10 := base + 0x45a000` (EL0 from `Ready`). -/
theorem adrpX10At (k : Nat) (hwk : words k = 0x900013ea#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) (base : BitVec 64) (hb : base.toNat % 4096 = 0)
    (hpc : s.regs._PC = base + 0x1de4dc#64) :
    RegOut (words k) s t 10 (base + 0x45a000#64) (KitL1.userNZCV (projRegs s)) := by
  have h := adrpX10Step I hI inv words Site hCL hS4 hP hClean hDraws k hwk hsl s t hR hcyc
  obtain ⟨-, -, -, -, -, -, -, hel, -⟩ := hR
  have hel' : s.regs.PSTATE.EL = 0#2 := hel
  have hu : (projRegs s).pc = base + 0x1de4dc#64 := by simp [projRegs, hel', hpc]
  rwa [adrpX10_val_base _ base hu hb] at h

end Adrp
end IsaWitness.Release.Function.IsCanonical.SegB
