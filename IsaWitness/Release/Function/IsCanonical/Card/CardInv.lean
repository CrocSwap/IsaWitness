/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.RegCycle
public import IsaWitness.Release.Export.CalleeSummary.Defs
public import IsaWitness.Release.Export.ReadReadyView
/-!
# `Release.Function.IsCanonical.Card.CardInv`: the card's cycle-boundary invariant (D2496 Ph1 I3)

The composition's state type is `{s // CardInv s}` with `UserCycle real invF` on `.1` (D2497,
pipeline and concurrency): `callRule` and the callees' `SatisfiesSafeW` (concurrency's
`satisfiesSafeW_of_holds`) are stated over it.

`CardInv lb imgs s`: `s` is a cycle boundary of the card: a rebuild `Start` fetching the word at
the PC, whose next-word facts hold, `BTYPE` and `BTypeNext` clear, no interrupt pending, and the
code images `imgs` in place at load base `lb` (`CodeInv`: the callees' `Pre` reads its code image
from here, the view-level contract pre cannot give it). Each card cycle
re-establishes it (`S3RebuildMem.s3RebuildFull` with the next word's facts; its preservation by
every step is the S2.5 non-interference row, D2505 R3).

`ready_of_cardInv`: at a callee's entry, `CardInv` and the callee's `EntryFacts` under its `Pre`
give `Ready … 0`: the cycle-start bundle `Hyp` asks for.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical.Card
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false


open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open IsaWitness.Release.Export.CodeFetchView (codeWord fetchWord_of_code)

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

/-- The card's code images at load base `lb`: each `(link, len, img)` in place. -/
def CodeInv (lb : BitVec 64) (imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))) (s : State) :
    Prop :=
  ∀ r ∈ imgs, Step.CodeImg (seeReset s) (IsaWitness.Release.Export.KitPie.atB lb r.1) r.2.1 r.2.2

/-- The reference translation configuration and system registers of the process map. -/
structure MapRef where
  cfg0 : BitVec 64 → Option Translate.Cfg
  sys0 : Regs

/-- Every byte of `[va, va + n)` is untagged (below `2^55`). -/
def LowRange (va : BitVec 64) (n : Nat) : Prop :=
  ∀ j < n, KitMem.Untagged (va + BitVec.ofNat 64 j)

/-- Every byte of `[va, va + n)` is EL0-writable. -/
def WritableRange (s : State) (va : BitVec 64) (n : Nat) : Prop :=
  ∀ j < n, (Translate.el0Write? s (va + BitVec.ofNat 64 j)).isSome

/-- **The process map invariant** (D2497, pipeline/concurrency): descriptor reads disjoint, the
configuration and system registers the reference's, EL0-writable low ranges unaliased (tag-aware
`KitMem.WriteNoAlias`, TBI0 = 1), EL0-readable low bytes on Normal leaves (no Device mapping at
EL0). Its preservation by every cycle is part of the S2.5 row. -/
def MapInv (R : MapRef) (s : State) : Prop :=
  IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s) ∧
    (∀ q, Translate.cfgAt (seeReset s) q = R.cfg0 q) ∧ Agree sysLocs R.sys0 (seeReset s).regs ∧
    (∀ va n, LowRange va n → WritableRange (seeReset s) va n →
      KitMem.WriteNoAlias (seeReset s) va n) ∧
    (∀ va, KitMem.Untagged va → (Translate.el0ReadPA? (seeReset s) va).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) va)

/-- **The card's cycle-boundary invariant** at load base `lb`, with code images `imgs` (the card's
own text and its callees' at `lb`, D2497) and process map `R`. -/
def CardInv (R : MapRef) (lb : BitVec 64) (imgs : List (BitVec 64 × Nat × (Nat → BitVec 8)))
    (s : State) : Prop :=
  (∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State) (e0 e1 e2 e3 : BitVec 8),
    Start real invF s c acc (codeWord e0 e1 e2 e3) sF ∧
    NextWordFacts invF (seeReset s) e0 e1 e2 e3) ∧
    Register.BTypeNext.get (seeReset s).regs = 0#2 ∧
    (seeReset s).regs.PSTATE.BTYPE = 0#2 ∧ QuietPend s.regs ∧ CodeInv lb imgs s ∧
    MapInv R s

/-- **`Ready … 0` at a callee's entry** from `CardInv` and the callee's `EntryFacts`. -/
theorem ready_of_cardInv (C : Summary) (hE : EntryFacts real invF C) (u : State)
    {R : MapRef} {lb : BitVec 64} {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))}
    (hC : CardInv (real := real) R lb imgs u) (hpc : u.regs._PC = C.entry) (hpre : C.Pre u) :
    Ready I hI (real := real) invF C.words C.Site 0 (seeReset u) := by
  obtain ⟨⟨c, acc, sF, e0, e1, e2, e3, B, N⟩, hbn, hbt, -⟩ := hC
  obtain ⟨⟨f0, f1, f2, f3, hw, N'⟩, hsite⟩ := hE u hpc hpre
  have heq : codeWord e0 e1 e2 e3 = codeWord f0 f1 f2 f3 := by
    have h1 := fetchWord_of_code N.hcode
    have h2 := fetchWord_of_code N'.hcode
    rw [h1] at h2
    exact Option.some.inj h2
  have B' : Start real invF u c acc (C.words 0) sF := by
    rw [← hw, ← heq]
    exact B
  exact ready_of_start I hI invF C.words C.Site 0 u B (heq.trans hw) N
    (hsite c acc sF B' hbt) hbn hbt

end HM

end IsaWitness.Release.Function.IsCanonical.Card
