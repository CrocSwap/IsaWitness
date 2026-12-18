/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Reg
public import IsaWitness.Release.Export.KitL1Adrp
public import IsaWitness.Release.Export.KitL1Frame
/-!
# `Release.TwoRun.CalleeSummary.Step.Adrp`: `ADRP` at any trace index (boss: C3 step 18)

`ADRP` writes `X[Rd] := pageOf PC + displacement` (`KitL1.addrRelU true`); its value reads the
user view's `pc`, so it is a `Step.nzcvStep` / `Step.regKeep` instance, like `Push.Alu`'s words.
* `adrpX8` (`adrp x8, 0x473000` at `0x2f17c8`, word `0xd0000c08`: `immlo 2`, `immhi 0x60`,
  page displacement `0x182000`), `encode_adrpX8`;
* `adrpX8_val`: at `pc = 0x2f17c8` the value is `0x473000`; `adrpX8_val_base`: at
  `pc = base + 0x2f17c8` (4 KiB-aligned `base`) it is `base + 0x473000` (`KitL1.adrpU_page`);
* `adrpX8_val_aslr`: the base form at a nonzero 4 KiB-aligned load base (`0xaaaad5a40000`), so
  the base path is exercised (reviewer-2 MED-1: the signer is PIE, so a run's `pc` is
  `loadBase + 0x2f17c8`, never the bare link address);
* `adrpX8Step` (PC + 4, `X8 := addrRelU`, flags/SP/TLS kept, reach and memory), `adrpX8Keep`
  (vector halves, `ExtraKept`), `adrpX8At` (`adrpX8Step` with `X8 := base + 0x473000` when the
  step's `_PC` is `base + 0x2f17c8` for a 4 KiB-aligned load `base`; EL0 from `Ready`). A
  link-address model is its `base = 0` instance.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
namespace IsaWitness.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- The fields of `adrp x8, 0x473000` (at `0x2f17c8`). -/
def adrpX8 : IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.Fields := ⟨2#2, 0x60#19, 8#5⟩

/-- Its operands. -/
abbrev adrpX8O : IsaWitness.Forms.Impl.Forms.AddressRelative.Operands :=
  IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.operands adrpX8

theorem encode_adrpX8 :
    IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.data.encode adrpX8 = 0xd0000c08#32 := by
  decide +kernel

private theorem adrpX8_page :
    KitL1.pageOf 0x2f17c8#64 +
        IsaWitness.Forms.Impl.Forms.AddressRelative.displacement true adrpX8O = 0x473000#64 := by
  decide +kernel

/-- At `pc = 0x2f17c8` the `ADRP` value is `0x473000`. -/
theorem adrpX8_val (u : UserRegs) (h : u.pc = 0x2f17c8#64) :
    KitL1.addrRelU true adrpX8O u = 0x473000#64 := by
  have e := KitL1.adrpU_page adrpX8O u 0#64 0x2f17c8#64 (by rw [h]; decide) (by decide)
  rw [e, adrpX8_page]
  decide

/-- At `pc = base + 0x2f17c8` (4 KiB-aligned `base`) the value is `base + 0x473000`. -/
theorem adrpX8_val_base (u : UserRegs) (base : BitVec 64) (h : u.pc = base + 0x2f17c8#64)
    (hb : base.toNat % 4096 = 0) :
    KitL1.addrRelU true adrpX8O u = base + 0x473000#64 := by
  rw [KitL1.adrpU_page adrpX8O u base 0x2f17c8#64 h hb, adrpX8_page]

/-- `adrpX8_val_base` at a nonzero (ASLR-style) load base: its hypotheses hold and the value is
`0xaaaad5eb3000`. -/
theorem adrpX8_val_aslr :
    KitL1.addrRelU true adrpX8O
        { projRegs default with pc := 0xaaaad5a40000#64 + 0x2f17c8#64 } = 0xaaaad5eb3000#64 :=
  (adrpX8_val_base _ 0xaaaad5a40000#64 rfl (by decide)).trans (by decide)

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

/-- **`adrp x8, 0x473000`** at index `k`: PC + 4, `X8 := addrRelU`, flags/SP/TLS kept, and the
reach/memory pair. -/
theorem adrpX8Step (k : Nat) (hwk : words k = 0xd0000c08#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    RegOut (words k) s t 8 (KitL1.addrRelU true adrpX8O (projRegs s))
      (KitL1.userNZCV (projRegs s)) :=
  nzcvStep I hI inv words Site hCL hS4 hP hClean hDraws k _
      IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.data rfl
    (by rw [hwk]; decide +kernel) _ _ _ (KitL1.addrRelW true adrpX8O)
    (IsaWitness.Forms.Impl.GprResult.footprint adrpX8O.Rd) adrpX8 (encode_adrpX8.trans hwk.symm)
    (SvebM1b.btiCases_shape _ _ _ adrpX8 _ _ _
      (KitL1.addrRel_prog true IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.operands adrpX8)
      real)
    (KitL1.addrRel_hW true adrpX8O) 8 (KitL1.addrRelU true adrpX8O)
    (KitL1.addrRel_hWg true adrpX8O) KitL1.userNZCV (KitL1.addrRel_hWf_keep true adrpX8O)
    (KitL1.addrRel_hK true adrpX8O) hsl s t hR hcyc

/-- The user frame of `adrpX8Step` (`Step.regKeep`). -/
theorem adrpX8Keep (k : Nat) (hwk : words k = 0xd0000c08#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      SvebM1b.ExtraKept s.regs t.regs :=
  regKeep I hI inv words Site hCL hS4 hP hClean hDraws k _
      IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.data rfl
    (by rw [hwk]; decide +kernel) _ _ _ (KitL1.addrRelW true adrpX8O)
    (IsaWitness.Forms.Impl.GprResult.footprint adrpX8O.Rd) adrpX8 (encode_adrpX8.trans hwk.symm)
    (SvebM1b.btiCases_shape _ _ _ adrpX8 _ _ _
      (KitL1.addrRel_prog true IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.operands adrpX8)
      real)
    (KitL1.addrRel_hW true adrpX8O) 8 (KitL1.addrRelU true adrpX8O)
    (KitL1.addrRel_hWg true adrpX8O) KitL1.userNZCV (KitL1.addrRel_hWf_keep true adrpX8O)
    (KitL1.addrRel_hK true adrpX8O) (KitL1.addrRel_hWx true adrpX8O) hsl s t hR hcyc

/-- **`adrpX8Step` at `_PC = base + 0x2f17c8`** (a 4 KiB-aligned load `base`; the signer is
PIE): `X8 := base + 0x473000` (EL0 from `Ready`). -/
theorem adrpX8At (k : Nat) (hwk : words k = 0xd0000c08#32)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) (base : BitVec 64) (hb : base.toNat % 4096 = 0)
    (hpc : s.regs._PC = base + 0x2f17c8#64) :
    RegOut (words k) s t 8 (base + 0x473000#64) (KitL1.userNZCV (projRegs s)) := by
  have h := adrpX8Step I hI inv words Site hCL hS4 hP hClean hDraws k hwk hsl s t hR hcyc
  obtain ⟨-, -, -, -, -, -, -, hel, -⟩ := hR
  have hel' : s.regs.PSTATE.EL = 0#2 := hel
  have hu : (projRegs s).pc = base + 0x2f17c8#64 := by simp [projRegs, hel', hpc]
  rwa [adrpX8_val_base _ base hu hb] at h

end Adrp
end IsaWitness.Release.TwoRun.CalleeSummary.Step
