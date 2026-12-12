/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCyclePost
public import IsaWitness.Std.Cycle.Proof.S3UndefinedV2
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false

/-- The handler only needs entry controls on the undefined-instruction route.
All other non-taken exceptions propagate from the decoder unchanged. -/
theorem sve_handler_ready {real : Type} [SailReal real] {s : State} {w : BitVec 32}
    (drawn : __InstrEnc × BitVec 32)
    (out : DecoderOutcome (__DecodeExecute (real := real) .__A64 w) s)
    (frame : ∀ ex t, (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User ex) t →
      (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true →
      CycleSynchronousEntryConfig t.regs ∧ KernelMaintainedCfg t.regs)
    (ex : exception) (t : State)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User ex) t)
    (nt : IsExceptionTaken ex ≠ true) (phase : CycleExecReady t) :
    NoME (execHandler drawn.1 drawn.2 ex) t ∧ AvoidsSErrorAt (execHandler drawn.1 drawn.2 ex) t ∧
      CycleEpilogueReady (stateOf (execHandler drawn.1 drawn.2 ex t)) := by
  by_cases trap : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true
  · obtain ⟨controls,kernel⟩ := frame ex t ran trap
    obtain ⟨u,actual,_,_,epi⟩ := undefined_entryV2 t phase controls kernel drawn.1 drawn.2 ex trap
    refine ⟨noME_iff.mpr ?_,?_,by rw [actual]; exact epi⟩
    · intro e z err
      rw [actual] at err
      cases err
      exact ⟨_,rfl⟩
    · intro b z err
      rw [actual] at err
      cases err
  · have noSee := out.2.1
    rw [ran] at noSee
    change IsSEE ex = false at noSee
    have actual : execHandler drawn.1 drawn.2 ex t = .error (.User ex) t := by
      simp only [execHandler,noSee,Bool.false_or,ite_eq_right trap,ite_eq_right nt]
      rfl
    refine ⟨noME_iff.mpr ?_,?_,by rw [actual]; exact exec_to_end phase⟩
    · intro e z err
      rw [actual] at err
      cases err
      exact ⟨_,rfl⟩
    · intro b z err
      rw [actual] at err
      exact out.1 b z (ran.trans err)

end IsaWitness.Chip.GB10
end
