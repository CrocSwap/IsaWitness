/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarFpEffectOutcome
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpRoundedNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarFpEffectOutcome
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpBtt
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpEffectNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Forms.ScalarFP IsaWitness.Std.SimdAccess
open IsaWitness.Std.UserView.Decode

namespace IsaWitness.Std.UserView.Decode.ScalarFpSafety
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

theorem fpCheckProgram_outcome (p : Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (access : DecoderOutcome (AArch64_CheckFPEnabled ()) s)
    (rest : ∀ t, AArch64_CheckFPEnabled () s = .ok () t → CycleExecReady t → DecoderOutcome p.run t) :
    DecoderOutcome (checkFpen p).run s := by
  apply decoderOutcome_of_eq (checkFpen_run p s cfg.el0 cfg.noAArch32Above cfg.aa64el0).symm
  exact decoderOutcome_bind _ _ _ access (fun v t h phase => by cases v; exact rest t h phase)

theorem vectorWrite_outcome {n : Nat} (dst : Fin 32) (value : Regs → BitVec n) (s : State)
    (phase : CycleExecReady s) : DecoderOutcome (SimdReg.writeV dst value).run s := by
  obtain ⟨t, actual, ready⟩ := cycleExecReady_writeV dst value s phase
  exact cycleDecodeOutcome_of_ok actual ready

variable {P : Regs → Prop}
private theorem formatDecode_outcome (ftype : BitVec 2) (valid : Format → Prog) (invalid : Prog)
    (s : State) (accept : ∀ fmt, DecoderOutcome (valid fmt).run s)
    (reject : DecoderOutcome invalid.run s) :
    let body := match Format.select ftype with
      | none => invalid
      | some .half => testRegs (fun r => featureAt r .FEAT_FP16) (valid .half) invalid
      | some .single => valid .single
      | some .double => valid .double
    DecoderOutcome body.run s := by
  cases h : Format.select ftype with
  | none => exact reject
  | some fmt =>
    cases fmt
    · cases hp : featureAt s.regs .FEAT_FP16
      · exact decoderOutcome_of_eq
          (show (testRegs (fun r => featureAt r .FEAT_FP16) (valid .half) invalid).run s =
            invalid.run s by simp only [testRegs, Prog.run_test, hp, Bool.false_eq_true, ↓reduceIte]) reject
      · exact decoderOutcome_of_eq
          (show (testRegs (fun r => featureAt r .FEAT_FP16) (valid .half) invalid).run s =
            (valid .half).run s by simp only [testRegs, Prog.run_test, hp, ↓reduceIte]) (accept .half)
    · exact accept .single
    · exact accept .double


theorem calculation_outcome {α : Type} (fmt : Format) (dst mergeSource : Fin 32)
    (operands : Regs → α) (arith : α → BitVec 64 → Effects (BitVec fmt.bits))
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : DecoderOutcome (AArch64_CheckFPEnabled ()) s)
    (edges : FpOutcomeEdges P) (scope : P s.regs) (raises : ∀ args ctrl, SafeRaises (arith args ctrl)) :
    DecoderOutcome (calculation fmt dst mergeSource operands arith).run s := by
  apply fpCheckProgram_outcome _ s cfg access
  intro t passed phaseT
  have regs := checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 passed
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := regs.symm ▸ cfg
  let merge := mergePlan (fpcrAt t.regs) t.regs
  let after := BtiStep.bumpsState merge.2 t
  let seed := if merge.1 then SimdReg.readV mergeSource 128 after.regs else Zeros (n := 128)
  have cfgAfter : ReadyBtiStep.ExecutionConfig after.regs := (BtiStep.bumpsState_regs _ _).symm ▸ cfgT
  let effects := arith (operands t.regs) (fpcrAt after.regs)
  have exactRun : ((Prog.peek operands fun args => .peek fpcrAt fun control =>
      accumulate fmt dst control mergeSource (arith args)).run) t =
      (effects.lower (finish fmt dst seed)).run after := by
    simp only [Prog.run_peek, accumulate, askMerging_run, merge, after, effects]
    cases h : (mergePlan (fpcrAt t.regs) t.regs).1 <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, Prog.run_peek, seed, merge, after]
  apply decoderOutcome_of_eq exactRun
  have phaseAfter := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs
    (t := after) (s := t) (BtiStep.bumpsState_regs _ _) phaseT
  have pAfter : P after.regs := ((BtiStep.bumpsState_regs _ _).trans regs) ▸ scope
  refine Effects.lower_outcome effects _ after cfgAfter phaseAfter edges pAfter (raises _ _) ?_
  intro value out _ phaseOut
  unfold finish
  exact vectorWrite_outcome _ _ _ phaseOut

theorem formatProgram_outcome (ftype : BitVec 2) (p : Format → Prog) (s : State) (phase : CycleExecReady s)
    (each : ∀ fmt, DecoderOutcome (p fmt).run s) :
    DecoderOutcome (formatProgram ftype p).run s :=
  formatDecode_outcome ftype p (.raise (fun _ => .Error_Undefined ())) s each (cycleDecodeOutcome_of_undefined rfl phase)



end IsaWitness.Std.UserView.Decode.ScalarFpSafety
end
