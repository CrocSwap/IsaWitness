/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.SveV1.C.Mid
public import IsaWitness.UserView.Interface.SveV1.V

public section
namespace IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions Cycle UserView
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)

private noncomputable def snap (s : State) (r : Regs) :=
  (r.PSTATE, r._PC, r.gpr, r.SP_EL0, r._Z, r._P, r._FFR,
    SimdLength.lengthAt r, projRegsSve {s with regs := r})

private theorem copySnap (s : State) (r t : Regs) (l : Loc) (hl : l ∈ userMidFp) :
    snap s (l.copy r t) = snap s t := by
  simp only [userMidFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem restored (s : State) (r t : Regs) (fp : Footprint)
    (sub : ∀ l ∈ fp, l ∈ userMidFp) (eq : fp.restore r t = r) :
    snap s t = snap s r := by
  induction fp generalizing t with
  | nil => exact congrArg (snap s) eq
  | cons l ls ih =>
    exact (copySnap s r t l (sub l (.head _))).symm.trans
      (ih (l.copy r t) (fun k hk => sub k (.tail _ hk)) eq)

private theorem prefAux (s : State) (r : Regs) (v : BitVec 32) :
    snap s { Register._EDSCR.set v r with ShouldAdvanceIT := false, ShouldAdvanceSS := true } =
      snap s r := rfl

private theorem pref (s : State) (r : Regs) :
    snap s (Cycle.Proof.S3V2.prefixRegFn r) = snap s r :=
  prefAux s r (_update_EDSCR_Type_PipeAdv (Exception.edscrB r) 1#1)

private theorem fetchAux (s : State) (r : Regs) (gp : Bool) :
    snap s (Register.InGuardedPage.set gp
      (Register.__InstructionStep.set false (Register.BTypeCompatible.set false r))) =
    snap s r := rfl

private theorem fet (s m : State) (pc : BitVec 64) :
    snap s (fetchRegs m pc) = snap s m.regs := fetchAux s m.regs (fetchGuarded m pc)

private theorem stateEq (s t : State) (r : Regs) : snap s r = snap t r := rfl

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [fa : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [ec : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

theorem prefixView (s4 : Cycle.s4_fetchInstr_stmt)
    {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w) :
    x.regs.PSTATE = s.regs.PSTATE ∧ x.regs._PC = s.regs._PC ∧
    x.regs.gpr = s.regs.gpr ∧ x.regs.SP_EL0 = s.regs.SP_EL0 ∧
    x.regs._Z = s.regs._Z ∧ x.regs._P = s.regs._P ∧ x.regs._FFR = s.regs._FFR ∧
    SimdLength.lengthAt x.regs = SimdLength.lengthAt s.regs ∧
    projRegsSve x = projRegsSve s := by
  obtain ⟨m, rf, fetch, mid⟩ := reach
  obtain ⟨fr, ready, _, mr, _⟩ := fetchInstrOk fa.singleAlt s4 H rf fetch
  obtain ⟨y, run, _, _, _, _, _, restore⟩ := ec.userMid_step f .__A64 w ready
  have e := (EStateM.Result.ok.inj (run.symm.trans mid)).2
  subst y
  have h := restored s f.regs x.regs _ (fun _ h => h) restore

  rw [fr, fet, mr, pref] at h
  have result := (stateEq x s x.regs).trans h
  simp only [snap, Prod.mk.injEq] at result
  exact result

end IsaWitness.Std.SveV1
