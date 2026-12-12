/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveProgAccess
public import IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Chip.GB10.SveCntdTerminal
public import IsaWitness.Chip.GB10.SveCntdAccess
public import IsaWitness.Chip.GB10.SveCntdTrap
import all IsaWitness.Chip.GB10.FpEntryLiveness
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdShiftRetry
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.GprResult

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.SveCount IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

theorem sve_prog_terminal (x : Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (user : Debug.UserCtx s)
    (halted : haltedAt s.regs = false) (quiet : CatchQuiet s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (normal : ∀ t, CntdTerminal x.run t) : CntdTerminal (checkSVE x).run s := by
  have quietAt (t : State) (same : t.regs = s.regs) : CatchQuiet t := by
    unfold CatchQuiet at *
    rwa [same]
  cases sve_prog_access_path x s matched with
  | normal t same eq => exact CntdTerminal.transfer same eq (normal t)
  | undef t same eq =>
    refine terminalUser eq (by rfl) ?_
    intro valid
    rw [eq]
    exact same.symm ▸ valid
  | vector t same el possible eq =>
    exact CntdTerminal.transfer same eq (vectorTerminal el t (same.symm ▸ cfg) (userCtx_congr user same)
      (same.symm ▸ halted) (quietAt t same) (same.symm ▸ encoding) (same.symm ▸ matched) possible)
  | fp t same el possible eq =>
    exact CntdTerminal.transfer same eq (fpTerminal el t (same.symm ▸ cfg) (userCtx_congr user same)
      (same.symm ▸ halted) (quietAt t same) (same.symm ▸ encoding) (same.symm ▸ matched) possible)

end IsaWitness.Chip.GB10
end
