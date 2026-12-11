/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SveAccess.Program
public import IsaWitness.Std.Kit.VectorEnable
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.VectorEnable
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.AlwaysErr
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig0
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig1
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig2
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig3
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig4
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig5
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig6
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig7
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig8
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig9
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig10
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig11
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig12
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig13
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig14
public import IsaWitness.Std.Kit.SveAccess.Modes.Orig15
public import IsaWitness.Std.Kit.SveAccess.Modes.StreamHost
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream0
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream1
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream2
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream3
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream4
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream5
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream6
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream7
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream8
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream9
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream10
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream11
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream12
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream13
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream14
public import IsaWitness.Std.Kit.SveAccess.Modes.Stream15

@[expose] public section
namespace IsaWitness.Std.SveAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess Regime
set_option autoImplicit false

/-! `CheckOriginalSVEEnabled` / `CheckSMEEnabled` as their `checkVectorMode` programs. The proofs are split by the
top-level case (EL3 controls x host for SVE, host x CPACR_EL1 SMEN/FPEN for SME) into `Modes/*` for the 60 s
module budget; each case module runs the original script with that case fixed. -/

theorem originalAccess_run (next : Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (sve : featureAt s.regs .FEAT_SVE = true) :
    (CheckOriginalSVEEnabled () >>= fun _ => next.run) s =
      (checkVectorMode false next).run s := by
  by_cases h3 : hasEL3 s.regs = true <;> by_cases ez3 : _get_CPTR_EL3_Type_EZ (s.regs.bank_BitVec_64 .CPTR_EL3) = 0#1 <;>
    by_cases tfp3 : _get_CPTR_EL3_Type_TFP (s.regs.bank_BitVec_64 .CPTR_EL3) = 1#1 <;> by_cases h : hostAt s.regs = true
  all_goals first
    | exact Internal.originalAccess_run_c0 next s cfg sve h3 ez3 tfp3 h
    | exact Internal.originalAccess_run_c1 next s cfg sve h3 ez3 tfp3 h
    | exact Internal.originalAccess_run_c2 next s cfg sve h3 ez3 tfp3 h
    | exact Internal.originalAccess_run_c3 next s cfg sve h3 ez3 tfp3 h
    | exact Internal.originalAccess_run_c4 next s cfg sve h3 ez3 tfp3 h
    | exact Internal.originalAccess_run_c5 next s cfg sve h3 ez3 tfp3 h
    | exact Internal.originalAccess_run_c6 next s cfg sve h3 ez3 tfp3 h
    | exact Internal.originalAccess_run_c7 next s cfg sve h3 ez3 tfp3 h
    | exact Internal.originalAccess_run_c8 next s cfg sve h3 ez3 tfp3 h
    | exact Internal.originalAccess_run_c9 next s cfg sve h3 ez3 tfp3 h
    | exact Internal.originalAccess_run_c10 next s cfg sve h3 ez3 tfp3 h
    | exact Internal.originalAccess_run_c11 next s cfg sve h3 ez3 tfp3 h
    | exact Internal.originalAccess_run_c12 next s cfg sve h3 ez3 tfp3 h
    | exact Internal.originalAccess_run_c13 next s cfg sve h3 ez3 tfp3 h
    | exact Internal.originalAccess_run_c14 next s cfg sve h3 ez3 tfp3 h
    | exact Internal.originalAccess_run_c15 next s cfg sve h3 ez3 tfp3 h

theorem streamingAccess_run (next : Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (CheckSMEEnabled () >>= fun _ => next.run) s =
      (checkVectorMode true next).run s := by
  by_cases h : hostAt s.regs = true
  · exact Internal.streamingAccess_run_host next s cfg h
  rcases bit2_cases (_get_CPACR_EL1_Type_SMEN (s.regs.bank_BitVec_64 .CPACR_EL1)) with hz | hz | hz | hz <;>
    rcases bit2_cases (_get_CPACR_EL1_Type_FPEN (s.regs.bank_BitVec_64 .CPACR_EL1)) with hf | hf | hf | hf
  all_goals first
    | exact Internal.streamingAccess_run_e0 next s cfg h hz hf
    | exact Internal.streamingAccess_run_e1 next s cfg h hz hf
    | exact Internal.streamingAccess_run_e2 next s cfg h hz hf
    | exact Internal.streamingAccess_run_e3 next s cfg h hz hf
    | exact Internal.streamingAccess_run_e4 next s cfg h hz hf
    | exact Internal.streamingAccess_run_e5 next s cfg h hz hf
    | exact Internal.streamingAccess_run_e6 next s cfg h hz hf
    | exact Internal.streamingAccess_run_e7 next s cfg h hz hf
    | exact Internal.streamingAccess_run_e8 next s cfg h hz hf
    | exact Internal.streamingAccess_run_e9 next s cfg h hz hf
    | exact Internal.streamingAccess_run_e10 next s cfg h hz hf
    | exact Internal.streamingAccess_run_e11 next s cfg h hz hf
    | exact Internal.streamingAccess_run_e12 next s cfg h hz hf
    | exact Internal.streamingAccess_run_e13 next s cfg h hz hf
    | exact Internal.streamingAccess_run_e14 next s cfg h hz hf
    | exact Internal.streamingAccess_run_e15 next s cfg h hz hf

end IsaWitness.Std.SveAccess
end
