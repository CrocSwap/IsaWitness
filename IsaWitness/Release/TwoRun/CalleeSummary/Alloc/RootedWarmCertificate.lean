/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Holds
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Access
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
set_option linter.unusedSectionVars false
set_option autoImplicit false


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
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases →
        ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

open IsaWitness.Release.Export.CalleeSummary.Alloc (Entry tpidr)
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')

/-- Rooted warm certificate in the Sail user-cycle semantics. The selected active
head is X0 at return. The result heap uses the exact seven writes, and every
data access on the trajectory is covered by the entry heap's permissions. -/
theorem rootedWarmCertificate
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {α : Type} {s t : State} {heap : Rep.Heap α} {root : Rep.Root} {caller : List Rep.Root}
    {pg : Rep.Page} {rest : List Rep.Page} {spec : Rep.ScalarCtor α} {m : ByteMap}
    {base : BitVec 64} {tail : List (BitVec 64)}
    {lb : BitVec 64} (hb : IsaWitness.Release.Export.KitPie.Aligned lb)
    (hl : IsaWitness.Release.Export.KitPie.LowImage lb hiAlloc)
    (hyp : Hyp I hI real invF (summary α lb) s)
    (low : LowVAs (bytesOf' heap)) (mir : Mirrors s m (bytesOf' heap))
    (he : Entry heap root caller pg rest spec (machOf s m) s.regs.SP_EL0 (tpidr s))
    (active : pg.active = base :: tail)
    (run : RunG (UserCycle real invF) 27 s t) :
    let after := heap.allocateAtHead pg rest base tail spec
    let bytes := warmMap (machOf s m) s.regs.SP_EL0 (tpidr s)
    after.Related (machOf t bytes) ∧ Mirrors t bytes (bytesOf' after) ∧
    (∀ r ∈ (chosen lb s).loads ++ (chosen lb s).stores, ∀ i < r.2,
      heap.permissions.readable (r.1 + BitVec.ofNat 64 i) ∧
      heap.permissions.writable (r.1 + BitVec.ofNat 64 i)) ∧
    t.regs.gpr[0] = base ∧ readLE bytes pg.base 8 = readLE m pg.base 8 ∧
    Returns (summary α lb) s t ∧ Resumes real invF s t := by
  have proof := holds I hI hCL hS4 hP hClean hDraws α hcanon lb hb hl
  have result := (proof.2.1 s 27 t hyp (Nat.le_refl _) run).2 rfl
  have post : AllocatedX α s t := result.1.2.1
  obtain ⟨xs, hx, -, hm, hr, owner, -⟩ := post heap root caller pg rest spec m low mir he
  obtain ⟨rfl, rfl⟩ := List.cons.inj (active.symm.trans hx)
  exact ⟨hr, hm, accesses he mir hyp.2.1.2.2.2.1, rfl, owner, result⟩

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
