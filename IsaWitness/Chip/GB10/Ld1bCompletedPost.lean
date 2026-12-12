/- SPDX-License-Identifier: Apache-2.0 -/
module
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
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {W : Footprint} {sX s t : State} {acc : AccessDescriptor} {p vl : Nat}

private theorem completed_phase (mask : BitVec p) (zt : Fin 32) (data : BitVec 8) (result : BitVec vl)
    (lanes : Nat) (addr : Int → BitVec 64)
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (inv : ExecInvW W sX s) (hq : SveByteReadQ s 1 acc)
    (ran : (load mask zt lanes addr acc data result).run s = .ok () t) : CycleExecReady t := by
  unfold load at ran
  generalize (0 : Nat) = start at ran
  generalize (data, result) = b at ran
  induction lanes generalizing start b s with
  | zero =>
    obtain ⟨z,w,_,_,hp⟩ := Ld1bRegistry.write_phase s inv.1.1.1 zt b.2
    rw [walk,w] at ran
    cases ran
    exact hp
  | succ n ih =>
    rw [walk,loadStep] at ran
    cases act : Mask.active mask 8 start
    · simp only [act, Bool.false_eq_true, ite_false] at ran
      exact ih inv hq _ _ ran
    · simp only [act, ite_true, Prog.run_call, Call.run, Mem.Call.run] at ran
      cases hm : Mem_read (addr start) 1 acc s with
      | error => rw [hm] at ran; cases ran
      | ok v u =>
        rw [hm] at ran
        have pre := memReadPremiseV2_of_sveByteReadQ (va := addr start) ram mem inv hq
        have good := memRead_runOK2_of_premiseV2 hw ha inv pre
        rw [hm] at good
        exact ih ((runOK2_ok _ _).mp good) (read_fixed inv hq u) (start+1) (v,Fill.put start v b.2) ran

public theorem ld1b_completed_post (mask : BitVec p) (zt : Fin 32) (data : BitVec 8) (result : BitVec vl)
    (lanes : Nat) (addr : Int → BitVec 64)
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (inv : ExecInvW W sX s) (hq : SveByteReadQ s 1 acc)
    (ran : (load mask zt lanes addr acc data result).run s = .ok () t) :
    let action := (load mask zt lanes addr acc data result).run
    DecoderOutcome action s ∧ CntdTerminal action s := by
  have hp := completed_phase mask zt data result lanes addr hw ha ram mem inv hq ran
  refine ⟨cycleDecodeOutcome_of_ok ran hp,⟨noME_of_ok ran,?_⟩,?_⟩
  · rw [ran]
    trivial
  · intro _
    rw [ran]
    exact ((cycleExecReady_iff t).1 hp).1.btt

end IsaWitness.Chip.GB10
