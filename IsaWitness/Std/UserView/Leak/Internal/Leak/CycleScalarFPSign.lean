/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPCompare
public import IsaWitness.Std.Forms.ScalarFP.SignForms
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPCompare
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPOccurrence
import all IsaWitness.Std.Forms.ScalarFP.Control
import all IsaWitness.Std.Forms.ScalarFP.Unpack
import all IsaWitness.Std.Forms.ScalarFP.SignValue
import all IsaWitness.Std.Forms.ScalarFP.Effects

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.Forms.ScalarFP
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private theorem pairAlternate {left right : Bool → Prog}
    (tail : ∀ alt, PureProgramPair (left alt) (right alt)) :
    PureProgramPair (.peek (fun r => featureAt r .FEAT_AFP) left)
      (.peek (fun r => featureAt r .FEAT_AFP) right) := by
  intro s1 s2 t1 t2 eq rest h1 h2
  simp only [Prog.run_peek] at h1 h2
  rw [← publicFeature .FEAT_AFP eq] at h2
  exact (tail _).paired s1 s2 t1 t2 eq rest h1 h2

private theorem itePure {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if p then Effects.pure a else Effects.pure b) = Effects.pure (if p then a else b) := by
  split <;> rfl

private theorem unpackWithoutException_pair {real : Type} [SailReal real]
    (fmt : Format) (left right : BitVec fmt.bits) (fpcr : BitVec 64)
    (k1 k2 : FPType × BitVec 1 × real → Prog)
    (tail : ∀ a b, PureProgramPair (k1 a) (k2 b)) :
    PureProgramPair ((unpackWithExceptions fmt left fpcr false).lower k1)
      ((unpackWithExceptions fmt right fpcr false).lower k2) := by
  cases fmt <;>
    simp (config := {decide := true}) only [unpackWithExceptions, unpackBase, unpackBits,
      Bind.bind, Effects.bind, Pure.pure, Effects.sample, Effects.alternateFP, Effects.lower,
      Sail.BitVec.length, Format.bits, ↓reduceIte, Bool.not_false, Bool.and_true,
      Bool.or_false, itePure]
  all_goals
    refine PureProgramPair.choose (site := 915) Unpack.fpTypePure (fun _ => ?_)
    refine PureProgramPair.choose (site := 916) (undef_pure (Undef.bits 1) True.intro) (fun _ => ?_)
    refine PureProgramPair.choose (site := 917) (undef_pure (Undef.real) True.intro) (fun _ => ?_)
    refine PureProgramPair.choose (site := 909) Unpack.fpTypePure (fun _ => ?_)
    refine PureProgramPair.choose (site := 910) (undef_pure (Undef.bits 1) True.intro) (fun _ => ?_)
    refine PureProgramPair.choose (site := 911) (undef_pure (Undef.real) True.intro) (fun _ => ?_)
    refine PureProgramPair.choose (site := 900) (undef_pure (Undef.bits 5) True.intro) (fun _ => ?_)
    refine PureProgramPair.choose (site := 901) (undef_pure (Undef.bits 11) True.intro) (fun _ => ?_)
    refine PureProgramPair.choose (site := 902) (undef_pure (Undef.bits 10) True.intro) (fun _ => ?_)
    refine PureProgramPair.choose (site := 903) (undef_pure (Undef.bits 52) True.intro) (fun _ => ?_)
    refine pairAlternate (fun alt => ?_)
    refine PureProgramPair.choose (site := 904) (undef_pure (Undef.real) True.intro) (fun _ => ?_)
    refine PureProgramPair.choose (site := 905) (undef_pure (Undef.bits 1) True.intro) (fun _ => ?_)
    refine PureProgramPair.choose (site := 906) Unpack.fpTypePure (fun _ => ?_)
  case single =>
    refine PureProgramPair.choose (site := 907) (undef_pure (Undef.bits 8) True.intro) (fun _ => ?_)
    refine PureProgramPair.choose (site := 908) (undef_pure (Undef.bits 23) True.intro) (fun _ => ?_)
    exact tail _ _
  all_goals exact tail _ _

private theorem lower_bind {α β : Type} (effect : Effects α) (f : α → Effects β)
    (k : β → Prog) :
    (effect.bind f).lower k = effect.lower (fun value => (f value).lower k) := by
  induction effect <;> simp only [Effects.bind, Effects.lower, *]

private theorem signEffects_pair (real : Type) [SailReal real] (neg : Bool) (fmt : Format)
    (a b : BitVec fmt.bits) (fpcr : BitVec 64) (left right : BitVec fmt.bits → Prog)
    (tail : ∀ va vb, PureProgramPair (left va) (right vb)) :
    PureProgramPair ((Sign.value real neg fmt a fpcr).lower left)
      ((Sign.value real neg fmt b fpcr).lower right) := by
  simp only [Sign.value, Effects.lower, Bind.bind, Effects.alternateFP, Effects.bind]
  apply PureProgramPair.bump
  apply pairAlternate
  intro alternate
  by_cases active : (alternate && (_get_FPCRType_AH fpcr == 1#1)) = true
  · simp only [active, ↓reduceIte, lower_bind, Pure.pure, Effects.lower]
    exact unpackWithoutException_pair fmt a b fpcr _ _ (fun va vb => tail _ _)
  · simp only [ite_eq_right active, Pure.pure]
    exact tail _ _

private theorem signWrite_pair (real : Type) [SailReal real] (neg : Bool) (fmt : Format)
    (d : Fin 32) (fpcr : BitVec 64) (a b : BitVec fmt.bits) :
    PureProgramPair (fixedFPWrite fmt d d fpcr (Sign.value real neg fmt a fpcr))
      (fixedFPWrite fmt d d fpcr (Sign.value real neg fmt b fpcr)) := by
  intro s1 s2 t1 t2 regs rest h1 h2
  have same : mergePlan fpcr s1.regs = mergePlan fpcr s2.regs := by
    have ctrl (full : Bool) : mergeIfFull fpcr full s1.regs = mergeIfFull fpcr full s2.regs := by
      unfold mergeIfFull
      rw [publicFeature .FEAT_AFP regs]
    unfold mergePlan
    rw [publicStreaming regs, sameFullA64Plan regs, ctrl true, ctrl (fullA64Plan s2.regs).1]
  let plan := mergePlan fpcr s1.regs
  let u1 := BtiStep.bumpsState plan.2 s1
  let u2 := BtiStep.bumpsState plan.2 s2
  simp only [fixedFPWrite, askMerging_run] at h1 h2
  rw [← same] at h2
  change (if plan.1 then .peek (SimdReg.readV d 128)
      (fun seed => (Sign.value real neg fmt a fpcr).lower (finish fmt d seed))
    else (Sign.value real neg fmt a fpcr).lower (finish fmt d 0)).run u1 = _ at h1
  change (if plan.1 then .peek (SimdReg.readV d 128)
      (fun seed => (Sign.value real neg fmt b fpcr).lower (finish fmt d seed))
    else (Sign.value real neg fmt b fpcr).lower (finish fmt d 0)).run u2 = _ at h2
  have finishPair (seed1 seed2 : BitVec 128) (va vb : BitVec fmt.bits) :
      PureProgramPair (finish fmt d seed1 va) (finish fmt d seed2 vb) :=
    writeV_publicPair d _ _
  cases merged : plan.1
  · simp only [merged, Bool.false_eq_true, ↓reduceIte] at h1 h2
    have controls := signEffects_pair real neg fmt a b fpcr _ _ (finishPair 0 0)
    exact (PureProgramPair.bumps plan.2 controls).paired s1 s2 t1 t2 regs rest
      (by rw [BtiStep.run_bumps]; exact h1) (by rw [BtiStep.run_bumps]; exact h2)
  · simp only [merged, ↓reduceIte, Prog.run_peek] at h1 h2
    let seed1 := SimdReg.readV d 128 u1.regs
    let seed2 := SimdReg.readV d 128 u2.regs
    have controls := signEffects_pair real neg fmt a b fpcr _ _ (finishPair seed1 seed2)
    exact (PureProgramPair.bumps plan.2 controls).paired s1 s2 t1 t2 regs rest
      (by rw [BtiStep.run_bumps]; exact h1) (by rw [BtiStep.run_bumps]; exact h2)

private theorem signProgram_pair (real : Type) [SailReal real] (neg : Bool) (fmt : Format) (d n : Fin 32)
    (s1 s2 t1 t2 : State) (fpcr : PublicFPControl s1 s2)
    (regs : UserContentRegsEq s1.regs s2.regs)
    (rest : {s1 with regs := s2.regs, mem := s2.mem, events := s2.events} = s2)
    (left : (Sign.program real neg fmt d n).run s1 = .ok () t1)
    (right : (Sign.program real neg fmt d n).run s2 = .ok () t2) :
    UserContentRegsEq t1.regs t2.regs ∧
      {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2 := by
  rw [Sign.program, calculation_readback] at left right
  rw [← fpcr.fpcrAt_eq] at right
  exact (PureProgramPair.checkFpen (signWrite_pair real neg fmt d _ _ _)).paired
    s1 s2 t1 t2 regs rest left right


private theorem signValid_pair (real : Type) [SailReal real] (neg : Bool) (fmt : Format) (d n : Fin 32)
    (bti : Bool) (site : Nat) (s1 s2 t1 t2 : State) (fpcr : PublicFPControl s1 s2)
    (regs : UserContentRegsEq s1.regs s2.regs)
    (rest : {s1 with regs := s2.regs, mem := s2.mem, events := s2.events} = s2)
    (left : (BtiStep.bumps [site] (EodCases.eodW bti (Sign.program real neg fmt d n))).run s1 = .ok () t1)
    (right : (BtiStep.bumps [site] (EodCases.eodW bti (Sign.program real neg fmt d n))).run s2 = .ok () t2) :
    UserContentRegsEq t1.regs t2.regs ∧
      {t1 with regs := t2.regs, mem := t2.mem, events := t2.events} = t2 := by
  rw [BtiStep.run_bumps] at left right
  let u1 := BtiStep.bumpsState [site] s1
  let u2 := BtiStep.bumpsState [site] s2
  have fpcr' : PublicFPControl u1 u2 := fpcr
  have regs' : UserContentRegsEq u1.regs u2.regs := regs
  exact signProgram_pair real neg fmt d n u1 u2 t1 t2 fpcr' regs' (bumpsState_rest_eq [site] s1 s2 rest)
    (run_eodTail bti _ _ _ left) (run_eodTail bti _ _ _ right)

theorem fabs_formStepSoundOn :
    FormStepSoundOn (classifyForm Fabs.witness) Fabs.witness (fun _ => PublicFPControl) := by
  refine pureRealEod_formStepSoundOn Fabs.witness Fabs.body rfl (Or.inr rfl) _
    (fun _ _ _ h => h) ?_
  intro real _ bti x s1 s2 t1 t2 fpcr regs rest left right
  exact selectedEod_publicPair x.ftype bti (fun fmt => Fabs.valid real bti fmt x)
    s1 s2 t1 t2 regs
    (fun fmt _ => signValid_pair real false fmt (Fabs.dst x) (Fabs.src x) bti 4107 s1 s2 t1 t2 fpcr regs rest)
    left right

theorem fneg_formStepSoundOn :
    FormStepSoundOn (classifyForm Fneg.witness) Fneg.witness (fun _ => PublicFPControl) := by
  refine pureRealEod_formStepSoundOn Fneg.witness Fneg.body rfl (Or.inr rfl) _
    (fun _ _ _ h => h) ?_
  intro real _ bti x s1 s2 t1 t2 fpcr regs rest left right
  exact selectedEod_publicPair x.ftype bti (fun fmt => Fneg.valid real bti fmt x)
    s1 s2 t1 t2 regs
    (fun fmt _ => signValid_pair real true fmt (Fneg.dst x) (Fneg.src x) bti 4109 s1 s2 t1 t2 fpcr regs rest)
    left right


/-- With AFP present, AH selects whether FNEG reads the first unpack
choice. Both programs below use the same positive-zero operand. -/
theorem fnegZero_controlSelectsUnpack (real : Type) [SailReal real] (s : State)
    (afp : featureAt s.regs .FEAT_AFP = true) :
    ((Sign.value real true .single 0#32 0#64).lower (fun _ => .done)).run s =
      .ok () (bumpState 1081 s) ∧
    ∃ tail : FPType → Prog,
      ((Sign.value real true .single 0#32 2#64).lower (fun _ => .done)).run s =
        (.choose 915 (Undef.model .«FPType») tail : Prog).run (bumpState 1081 s) := by
  constructor
  · simp only [Sign.value, Sign.site, ↓reduceIte, Effects.lower,
      Effects.alternateFP, Bind.bind, Effects.bind, Prog.run_bump, Prog.run_peek]
    have noAH : (_get_FPCRType_AH 0#64 == 1#1) = false := by decide +kernel
    simp only [noAH, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  · have hasAH : (_get_FPCRType_AH 2#64 == 1#1) = true := by decide +kernel
    have active : featureAt (bumpState 1081 s).regs .FEAT_AFP = true := afp
    simp only [Sign.value, Sign.site, ↓reduceIte, Effects.lower,
      Effects.alternateFP, Bind.bind, Effects.bind, Prog.run_bump, Prog.run_peek, active, hasAH,
      Bool.and_self]
    exact ⟨_, rfl⟩


end IsaWitness.Std.Leak
end
