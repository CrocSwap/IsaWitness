/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAbortTrace
import all IsaWitness.Std.Arch.Exception.Internal.Stmts
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Std.Cycle.Proof.EntryEsrClass
public import IsaWitness.Chip.GB10.SveGateReturn
import all IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
public import IsaWitness.Chip.GB10.SveGateReceipt
public import IsaWitness.Chip.GB10.SveAccessTrace
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Defs
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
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
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.SveCount IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

open Forms.Sve LdstKit

open BtiStep
open IsaWitness.Std.Exception

/-- The decoder cannot report both a gate exception and a byte abort.
Their exception classes differ in the same target ESR. -/
theorem sve_gate_not_abort {s z : State} {i j : Int} {va : BitVec 64} {acc : AccessDescriptor}
    (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs)
    (gate : SveGateReceipt (Register.SEE.set i s.regs) z)
    (abort : SveAbortTrace va acc (Register.SEE.set j s.regs) z) : False := by
  obtain ⟨_,_,hook,recorded,rec,target,_,_,_,_,hr,log,kind,levels,level,_,receipt⟩ := abort
  have rr : recorded.regs = Register.SEE.set j s.regs := by cases log; exact hr
  have ctx (k : Int) (v : State) (r : v.regs = Register.SEE.set k s.regs) : Debug.UserCtx v :=
    userCtx_congr ((cycleExecReady_iff _).1 (cycleExecReady_see s k phase)).1.user r
  obtain ⟨el,ec⟩ := Cycle.Proof.entryEsr_class_of_receipt receipt levels (ctx j _ rr)
    (by rw [rr]; exact enc.not_t16) (ec := 0x24) (by rw [kind]; rfl) (by rw [kind]; rfl)
    (by unfold reports; rw [kind]; rfl)
  obtain ⟨_,_,before,other,br,which,entry⟩ := sve_gate_return gate
  have targetLevels : z.regs.PSTATE.EL = 1#2 ∨ z.regs.PSTATE.EL = 2#2 := by rw [el]; exact levels
  have distinct : ∃ n, ecLower other.exceptype = some n ∧
      (BitVec.ofInt 6 (n : Int)).toNat ≠ (BitVec.ofInt 6 0x24).toNat ∧
      (other.exceptype == .Exception_NV2DataAbort) = false ∧ reports other = true := by
    unfold reports
    rcases which with h | h | h | ⟨_,h⟩
    · rw [h]; exact ⟨0x0d,rfl,by decide,rfl,rfl⟩
    · rw [h]; exact ⟨0x19,rfl,by decide,rfl,rfl⟩
    · rw [h]; exact ⟨0x07,rfl,by decide,rfl,rfl⟩
    · rw [h]; exact ⟨0,rfl,by decide,rfl,rfl⟩
  obtain ⟨n,hk,ne,nv,report⟩ := distinct
  have otherEc := (Cycle.Proof.entryEsr_class_of_receipt entry targetLevels (ctx i _ br)
    (by rw [br]; exact enc.not_t16) hk nv report).2
  exact ne (otherEc.symm.trans ec)

end IsaWitness.Chip.GB10
end
