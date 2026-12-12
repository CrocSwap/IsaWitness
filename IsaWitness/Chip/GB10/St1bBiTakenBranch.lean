/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Chip.GB10.SveAbortBranch
public import IsaWitness.Chip.GB10.St1bBiAbortTrace
import IsaWitness.Chip.GB10.SveGateEnd
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Base.Readiness
public import IsaWitness.Chip.GB10.St1bBiEntryRelease
import IsaWitness.Std.Forms.Sve.St1bBi.Binding
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBi Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof SveAccess SimdAccess

theorem gb10_st1bBi_taken_branch {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : Ready st1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false)
    (z : State) (ran : (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s =
      .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.__BranchTaken = true := by
  rcases gb10_st1bBi_abort_trace x s ready phase latch matched ram mem inv safe z ran with
    gateRun | ⟨u,hr,_,live,_,_,v,seed,vr,_,_,_,_,_,_,_,_,_,_,_,_,trace⟩
  · let t := {s with regs := Register.SEE.set st1bBi.seeIndex s.regs}
    have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
    exact sve_memory_gate_branch (featureAt t.regs .FEAT_BTI) t (v2_see_config ready _)
      (cycleExecReady_see s st1bBi.seeIndex phase) enc matched gateRun
  · rw [vr] at trace
    exact sve_abort_branch trace rfl live (by rw [hr]; exact matched)
end IsaWitness.Chip.GB10
end
