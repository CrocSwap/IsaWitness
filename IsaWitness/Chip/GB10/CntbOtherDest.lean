/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbStageOneFrame
public import IsaWitness.Chip.GB10.SveProgAccess
import all IsaWitness.Chip.GB10.SveMemoryTerminal
import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
public import IsaWitness.Chip.GB10.SveMemoryRelease
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarMemoryExecuteBtt
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Chip.GB10.SveLengthTerminal
public import IsaWitness.Chip.GB10.SveMemoryDecode
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import all IsaWitness.Chip.GB10.BtiLiveness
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
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
public import IsaWitness.Chip.GB10.SveSeeProfile
public import IsaWitness.Chip.GB10.SvePathProfile
public import IsaWitness.Chip.GB10.SveEodProfile
public import IsaWitness.Chip.GB10.CntbSelectedRelease
import all IsaWitness.Std.Forms.Sve.Cntb.Encode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
public import IsaWitness.Chip.GB10.CntbExecuteOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Forms.Sve.Cntb.Binding
import IsaWitness.Std.Forms.Sve.Cntb.Decode
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Chip.GB10.SveAccessProfile
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

open BtiStep
open IsaWitness.Std.Forms.Sve.Cntb IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open Cycle Cycle.Proof
theorem gb10_cntb_other_dest {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some cntbKey) (ready : Ready cntb s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (_inv : ExecInvW [] s s) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    z.regs._P = s.regs._P ∧ z.regs._Z = s.regs._Z ∧
    ∀ i : Fin 31, i.val ≠ (q.word.extractLsb' 0 5).toNat →
      z.regs.gpr[i.val] = s.regs.gpr[i.val] := by
  obtain ⟨active,_⟩ := sve_selected_word q cntb
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) sel ready
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran ⊢
  rw [field_rd,(gb10_cntb_stage_one_frame x s ready phase latch matched z ran).1]
  unfold Forms.AddSubShift.writeX64
  split
  · exact ⟨rfl,rfl,fun _ _ => rfl⟩
  · refine ⟨rfl,rfl,?_⟩
    intro i hi
    simp only [Vector.getElem_setIfInBounds,Ne.symm hi,ite_false]
    <;> rfl

end IsaWitness.Chip.GB10
end
