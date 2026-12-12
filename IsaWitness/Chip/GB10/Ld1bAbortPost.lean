/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bCompletedPost
public import IsaWitness.Chip.GB10.Ld1bByteTerminal
public import IsaWitness.Std.Forms.Sve.Bytes.TransferFault
public import IsaWitness.Chip.GB10.Ld1bBiOneLanePhase
public import IsaWitness.Chip.GB10.Ld1bBiExactTransfer
import all IsaWitness.Chip.GB10.Ld1bBiOneLanePhase
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Base.Memory.Call
import all IsaWitness.Std.Base.Schema.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.Leak.Sve
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {W : Footprint} {sX s t : State} {acc : AccessDescriptor} {p vl : Nat}

private theorem prefix_inv (addr : Int → BitVec 64) (hw : WriteFpOK W)
    (ha : sX.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (inv : ExecInvW W sX s) (hq : SveByteReadQ s 1 acc)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) {done : List Nat}
    (completed : Completed (fun i => Mem_read (addr i) 1 acc) done s t) :
    ExecInvW W sX t ∧ t.regs = s.regs := by
  induction completed with
  | nil => exact ⟨inv,rfl⟩
  | @cons j js u v w z ok rest ih =>
    rcases ld1b_byte_terminal ram mem inv hq latch matched (addr j) with
      ⟨_,_,h,regs⟩ | ⟨_,h,_⟩
    · rw [ok] at h
      cases h
      have pre := memReadPremiseV2_of_sveByteReadQ (va := addr j) ram mem inv hq
      have good := memRead_runOK2_of_premiseV2 hw ha inv pre
      rw [ok] at good
      have next := ih ((runOK2_ok _ _).mp good) (read_fixed inv hq w)
        (regs.symm ▸ latch) (regs.symm ▸ matched)
      exact ⟨next.1,next.2.trans regs⟩
    · rw [ok] at h
      cases h

public theorem ld1b_walk_post (mask : BitVec p) (zt : Fin 32) (data : BitVec 8) (result : BitVec vl)
    (lanes : Nat) (addr : Int → BitVec 64)
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (inv : ExecInvW W sX s) (hq : SveByteReadQ s 1 acc)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    let action := (load mask zt lanes addr acc data result).run
    DecoderOutcome action s ∧ CntdTerminal action s := by
  cases ran : (load mask zt lanes addr acc data result).run s with
  | ok v z => exact ld1b_completed_post mask zt data result lanes addr hw ha ram mem inv hq ran
  | error e z =>
    obtain ⟨_,j,_,u,_,done,bad⟩ := (load_fault mask zt lanes addr acc data result s e z).mp ran
    change Mem_read (addr j) 1 acc u = .error e z at bad
    obtain ⟨next,regs⟩ := prefix_inv addr hw ha ram mem inv hq latch matched done
    rcases ld1b_byte_terminal ram mem next (read_fixed inv hq u) (regs.symm ▸ latch)
        (regs.symm ▸ matched) (addr j) with ⟨_,_,ok,_⟩ | ⟨_,err,ep,bt⟩
    · rw [bad] at ok
      cases ok
    · rw [bad] at err
      cases err
      refine ⟨cycleDecodeOutcome_of_taken ran ep,⟨noME_iff.2 ?_,?_⟩,?_⟩
      · intro e t h
        rw [ran] at h
        cases h
        exact ⟨_,rfl⟩
      · rw [ran]
        rfl
      · intro _
        rw [ran]
        exact bt

end IsaWitness.Chip.GB10
