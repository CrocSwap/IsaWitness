/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveEmptyBase
public import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Forms.Sve.Bytes
open IsaWitness.Chip IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

theorem sve_sp_bad_outcome (p : Prog) (s : State) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs) (bad : spBad s.regs = true) :
    DecoderOutcome (spCheckProg p).run s := by
  let t := skipState (regime0Sites (bumpState 1352 s).regs ++ [667]) (bumpState 1352 s)
  have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have actual : spBad t.regs = true := same.symm ▸ bad
  obtain ⟨z, ran, ep⟩ := gb10_spAlignmentFault_outcome t
    (Decode.cycleExecReady_sameRegs same phase) (same.symm ▸ matched)
  apply cycleDecodeOutcome_of_taken (t := z) _ ep
  unfold t at actual ran
  simp only [spCheckProg, Prog.run_bump, Prog.run_skip, Prog.run_test, actual, ite_true,
    Prog.run_call, Call.run, Exc.run, ran]

theorem sve_idle_outcome (rn : BitVec 5) (idle fetch : Prog) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (go : ∀ t : State, t.regs = s.regs → CycleExecReady t → DecoderOutcome idle.run t) :
    DecoderOutcome (selectBase rn false idle fetch).run s := by
  by_cases ok : rn.toNat ≠ 31 ∨ spBad s.regs = false
  · obtain ⟨t, same, _, _, eq⟩ := sve_empty_base rn idle fetch s ok
    exact decoderOutcome_of_eq eq (go t same (Decode.cycleExecReady_sameRegs same phase))
  have sp : rn.toNat = 31 := Classical.byContradiction fun h => ok (.inl h)
  have bad : spBad s.regs = true := by cases h : spBad s.regs with
    | false => exact False.elim (ok (.inr h))
    | true => rfl
  let a := bumpState 514 s
  obtain ⟨check, took⟩ := undef_pure .bool trivial (nextLabel 514 s) a
  have same : a.regs = s.regs := rfl
  have ph := Decode.cycleExecReady_sameRegs (t := a) same phase
  refine decoderOutcome_of_eq (q := (if check then spCheckProg idle else idle).run) (t := a) ?_ ?_
  · simp only [selectBase, Bool.not_false, ite_true, sp, beq_self_eq_true]
    rw [Prog.run_choose, took]
  cases check
  · exact go a same ph
  · exact sve_sp_bad_outcome idle a ph matched bad

end IsaWitness.Chip.GB10
end
