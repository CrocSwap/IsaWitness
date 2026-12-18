/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.SegB.LessSite
public import IsaWitness.Release.Function.IsCanonical.Card.St
/-!
# Segment B calls lessThanBit at the relocated address of 0x1ca878.

Word 35 is a direct BL. The callee contract, reservation and precondition remain explicit.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical.SegB
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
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
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

open IsaWitness.Std.Cycle.Call IsaWitness.Std.UserView.Abi IsaWitness.Release.Export.CallRule
open IsaWitness.Release.Export.UserCallView (userCallView)
open IsaWitness.Release.Function.IsCanonical.Card

omit I hI hCL hS4 hP hClean hDraws in
/-- **The view decodes word 35** (`bl`) at `pc0 + 140` to the lessThanBit's entry. -/
theorem blTarget_less (e : Ent) (t : State)
    (hcode : Step.CodeImg (seeReset t) e.pc0 codeLen img)
    (hpc : t.regs._PC = e.pc0 + BitVec.ofNat 64 140) :
    blTarget (userCallView t).toCallView = some (lessAt e) := by
  have hb : ∀ i, i < codeLen →
      Translate.el0ReadByte? t (e.pc0 + BitVec.ofNat 64 i) = some (img i) :=
    fun i hi => by
      rw [← IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]
      exact (hcode i hi).1
  have a : ∀ n : Nat, addr (e.pc0 + BitVec.ofNat 64 n) 1 = e.pc0 + BitVec.ofNat 64 (n + 1) :=
    fun n => by
      unfold addr
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have hm : ∀ p, (userCallView t).toCallView.toView.mem p = Translate.el0ReadByte? t p :=
    fun _ => rfl
  have hr : readLE (userCallView t).toCallView.toView (userCallView t).toCallView.pc 4 =
      some 0x97ffb0df := by
    show readLE _ t.regs._PC 4 = _
    rw [hpc]
    simp only [readLE, hm, a, hb 140 (by decide), hb 141 (by decide), hb 142 (by decide),
      hb 143 (by decide), Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    decide +kernel
  unfold blTarget
  rw [hr]
  simp only
  split
  · show some (t.regs._PC + _) = _
    rw [hpc, BitVec.add_assoc]
    exact congrArg (fun x => some (e.pc0 + x)) (by decide +kernel)
  · next h => exact (h (by decide +kernel)).elim

/-- **The lessThanBit call through `callRule`**: at a card state `s` on segment B's `bl` (step 9),
for a contract `C` satisfied at `lessAt e`, every `StepWithCallsW` from `s` is an ordinary
step without a contracted BL, a terminal, or returns to `pc + 4` with the contract's `ReturnFactsW`. -/
theorem lessCall (e : Ent) (hok : e.Ok) (hspAl : e.sp.toNat % 16 = 0) (s0 : State) {R : MapRef} {lb : BitVec 64}
    {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))} (s : CardSt (real := real) R lb imgs)
    (hpc : s.1.regs._PC = e.pcAt 9)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 9 s.1)
    {σ : Type} {content : CardSt (real := real) R lb imgs → VA → Option (BitVec 8)}
    {KW : VA → Prop} {Resv : CallViewW → Nat → Prop}
    {Terminal : CardSt (real := real) R lb imgs → Prop}
    {calls : List (VA × Σ σ : Type, CallContractW σ)} {C : CallContractW σ} {g : σ}
    (hS : SatisfiesSafeW cardStep cardProj content KW Resv Terminal (lessAt e) C)
    (hres : ∀ u, InstrCycle real invF (seeReset s.1) u → Resv (userCallView u) C.stack)
    (hpre : ∀ u, InstrCycle real invF (seeReset s.1) u → C.pre (userCallView u) g) :
    ∀ t, StepWithCallsW cardStep cardProj Terminal calls s t →
      (cardStep s t ∧ ¬ BlStepW cardProj calls s t) ∨ Terminal t ∨
      ((cardProj t).pc = (cardProj s).pc + 4 ∧
        ∃ u, cardStep s u ∧ BlStepW cardProj calls s u ∧
          ReturnFactsW cardProj content KW C u g t) :=
  callRule hS (blTarget_less e s.1 hT.1.code hpc)
    (blEntryW_lift (blEntry_less I hI hCL hS4 hP hClean hDraws e hok hspAl s0 s.1 hpc hT
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hres hpre))

end HM

end IsaWitness.Release.Function.IsCanonical.SegB
