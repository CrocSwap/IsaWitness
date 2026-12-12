/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultRelease
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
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

theorem sve_idle_terminal (rn : BitVec 5) (idle fetch : Prog) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (go : ∀ t : State, t.regs = s.regs → CycleExecReady t → CntdTerminal idle.run t) :
    CntdTerminal (selectBase rn false idle fetch).run s := by
  by_cases ok : rn.toNat ≠ 31 ∨ spBad s.regs = false
  · obtain ⟨t, same, _, _, eq⟩ := sve_empty_base rn idle fetch s ok
    exact CntdTerminal.transfer same eq (go t same (Decode.cycleExecReady_sameRegs same phase))
  have sp : rn.toNat = 31 := Classical.byContradiction fun h => ok (.inl h)
  have bad : spBad s.regs = true := by cases h : spBad s.regs with
    | false => exact False.elim (ok (.inr h))
    | true => rfl
  let a := bumpState 514 s
  obtain ⟨check, took⟩ := undef_pure .bool trivial (nextLabel 514 s) a
  have same : a.regs = s.regs := rfl
  have ph := Decode.cycleExecReady_sameRegs (t := a) same phase
  refine CntdTerminal.transfer (b := (if check then spCheckProg idle else idle).run) (t := a) same ?_ ?_
  · simp only [selectBase, Bool.not_false, ite_true, sp, beq_self_eq_true]
    rw [Prog.run_choose, took]
  cases check
  · exact go a same ph
  · exact sve_sp_bad_terminal idle a ph matched bad

end IsaWitness.Chip.GB10
end
