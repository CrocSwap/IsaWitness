/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneCycle
public import IsaWitness.Chip.GB10.SveObservedView
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchWord
import all IsaWitness.Std.Cycle.OutcomeDefs

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception.SvcDecode IsaWitness.Chip
set_option autoImplicit false

/-- The interrupt entry preempts any word observation, regardless of alignment. -/
theorem sve_taken_no_word {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {req : InterruptReq} (H : SveFetchHyp s c acc) (draw : cycleDraws s = .ok req s)
    (taken : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    cycleA64Word s = none := by
  cases obs : cycleA64Word s with
  | none => rfl
  | some w =>
    obtain ⟨_,_,_,_,⟨_,_,_,_,_,hd,hp,_⟩,_⟩ := sve_observed_reach H obs
    rw [draw] at hd
    cases hd
    rw [taken] at hp
    cases hp

/-- With a readable aligned word, absence of an observation characterizes
an interrupt. Its entry state is the actual final state of the cycle. -/
theorem gb10_sve_observed_none {real : Type} [SailReal real]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w) :
    cycleA64Word s = none ↔
      ∃ req t, cycleDraws s = .ok req s ∧
        TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t ∧
        (__TopLevel (real := real) () : SailM Unit) s = .ok () t := by
  constructor
  · intro absent
    obtain ⟨req,t,draw,poll | taken⟩ := gb10_sve_poll H matched
    · have seen := (sve_observed_view H draw poll aligned w).2 view
      rw [absent] at seen
      cases seen
    · exact ⟨req,t,draw,taken,topLevel_eq_interruptEntry H.ready.cfg.debugOff draw taken⟩
  · rintro ⟨req,t,draw,taken,_⟩
    exact sve_taken_no_word H draw taken

end IsaWitness.Chip.GB10
end
