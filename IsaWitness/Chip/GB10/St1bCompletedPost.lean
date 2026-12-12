/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCntdTerminal
public import IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
public import IsaWitness.Std.Forms.Sve.Bytes.StoreCompleted
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak.Sve
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode Forms.Sve.Bytes
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem completed_inv {s u t : State} {acc : AccessDescriptor} {is : List Nat}
    (addr : Int → BitVec 64) (value : Int → BitVec 8)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s)
    (hq : ∀ x : State, SveByteWriteQ x 1 acc)
    (done : Completed (fun i => Mem_set (addr i) 1 acc (value i)) is u t)
    (inv : ExecInvW [] s u) : ExecInvW [] s t := by
  induction done with
  | nil => exact inv
  | @cons i is u v a t ok _ ih =>
    cases v
    have pre := memWritePremiseV2_of_sveByteWriteQ (va := addr i) witFp ha ram mem inv (value i) (hq u)
    have good := memWrite_runOK2_of_premiseV2 witFp ha ram inv pre
    rw [ok] at good
    exact ih ((runOK2_ok _ _).mp good)

/-- Every successful ST1B walk preserves the decoder invariant and the branch
state, independently of the address function, lane count and predicate. -/
public theorem st1b_completed_post {p vl : Nat} {mask : BitVec p} {src : BitVec vl}
    {w lanes : Nat} {addr : Int → BitVec 64} {acc : AccessDescriptor} {s t : State}
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s)
    (inv : ExecInvW [] s s) (hq : SveByteWriteQ s 1 acc)
    (ok : (store mask src w lanes addr acc).run s = .ok () t) :
    DecoderOutcome (store mask src w lanes addr acc).run s ∧
    CntdTerminal (store mask src w lanes addr acc).run s := by
  have done := (store_completed ..).mp ok
  have after := completed_inv addr (lowByte src w) ha ram mem (write_fixed inv hq) done inv
  have same : t.regs = s.regs := after.2
  refine ⟨cycleDecodeOutcome_of_ok ok after.1.1.1,⟨noME_of_ok ok,by rw [ok]; trivial⟩,?_⟩
  intro h
  rw [ok]
  exact same.symm ▸ h

end IsaWitness.Chip.GB10
