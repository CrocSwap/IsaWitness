/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarFpProgramOutcome
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpMoveNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpMoveNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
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
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms

namespace IsaWitness.Std.UserView.Decode.ScalarFpSafety
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000


theorem decodeProgram_outcome {real : Type} [SailReal real] (word : BitVec 32) (s : State)
    (phase : CycleExecReady s) (p : Prog) (t : State)
    (dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat word : SailM Unit) s = p.run t)
    (result : DecoderOutcome p.run t) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 word) s := by
  have clean : NoSee (__DecodeA64 (real := real) s.regs._PC.toNat word s) := dispatch.symm ▸ result.2.1
  exact decoderOutcome_of_eq ((decodeExecute_eq_of_noSee word s ((cycleExecReady_iff s).1 phase).1.off clean).trans dispatch) result
theorem moveCheck_outcome (fmt : Format) (dst : Fin 32) (source : Move.Source)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : DecoderOutcome (AArch64_CheckFPEnabled ()) s) :
    DecoderOutcome (Move.program fmt dst source).run s := by
  apply fpCheckProgram_outcome _ s cfg access
  intro t _ phaseT
  apply decoderOutcome_of_eq (BtiStep.run_bumps _ _ _)
  exact vectorWrite_outcome dst _ _ (IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs (BtiStep.bumpsState_regs _ _) phaseT)

theorem fmovCheck_outcome (fmt : Format) (dst src : Fin 32)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : DecoderOutcome (AArch64_CheckFPEnabled ()) s) :
    DecoderOutcome (Fmov.move fmt dst src).run s := by
  apply fpCheckProgram_outcome _ s cfg access
  intro t _ phaseT
  apply decoderOutcome_of_eq (Prog.run_peek (SimdReg.readV src fmt.bits) (finish fmt dst 0) t)
  unfold finish
  exact vectorWrite_outcome _ _ _ phaseT

theorem fmovGenWrite_outcome (kind : FmovGen.Kind) (dst : BitVec 5)
    (value : BitVec kind.fw) (s : State) (phase : CycleExecReady s) :
    DecoderOutcome (FmovGen.writeF kind dst value).run s := by
  cases kind <;> simp only [FmovGen.writeF] <;> exact vectorWrite_outcome _ _ _ phase

theorem fmovGenProgram_outcome (kind : FmovGen.Kind) (itoF : Bool) (dst src : BitVec 5)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : DecoderOutcome (AArch64_CheckFPEnabled ()) s) :
    DecoderOutcome (FmovGen.program kind itoF dst src).run s := by
  apply fpCheckProgram_outcome _ s cfg access
  intro t _ phaseT
  let start := BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t
  let after := BtiStep.bumpsState [4196, 4197] start
  have exactRun : (Prog.peek fpcrAt (fun fpcr => askMerging (fun _ => fpcr) fun _ =>
      BtiStep.bumps [4196, 4197] (FmovGen.movBody kind itoF dst src))).run t =
      (FmovGen.movBody kind itoF dst src).run after := by
    simp only [Prog.run_peek, askMerging_run, BtiStep.run_bumps, start, after]
  apply decoderOutcome_of_eq exactRun
  have phaseAfter : CycleExecReady after := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs
    ((BtiStep.bumpsState_regs _ _).trans (BtiStep.bumpsState_regs _ _)) phaseT
  cases itoF
  · let value := Sail.BitVec.zeroExtend (FmovGen.readF kind src after.regs) 64
    have actual : (FmovGen.movBody kind false dst src).run after =
        .ok () {after with regs := AddSubShift.writeX64 dst value after.regs} :=
      GprResult.run [] dst (fun _ => value) after
    exact cycleDecodeOutcome_of_ok actual (cycleExecReady_writeX64 after phaseAfter dst value)
  · let value := Sail.BitVec.castWidth (m := kind.fw)
      (Sail.BitVec.extractLsb (FmovGen.readI kind src after.regs) (kind.fw - 1) 0)
    have output : (FmovGen.movBody kind true dst src).run after =
      (FmovGen.writeF kind dst value).run after := rfl
    exact decoderOutcome_of_eq output (fmovGenWrite_outcome kind dst value after phaseAfter)

end IsaWitness.Std.UserView.Decode.ScalarFpSafety
end
