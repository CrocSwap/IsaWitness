/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.Ld1bBrTransferWitness
import IsaWitness.Chip.GB10.SveEmptyMask
public import IsaWitness.Chip.GB10.Ld1bEmptyWalk
import all IsaWitness.Chip.GB10.Ld1bBrLane
import all IsaWitness.Chip.GB10.Ld1bBrReady
import all IsaWitness.Chip.GB10.S3StraddleSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Base.Memory.Call
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

public import IsaWitness.Chip.GB10.Ld1bBrFaultRelease
public import IsaWitness.Chip.GB10.Ld1bCompletedPost
import all IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Std.Forms.Sve.Bytes.TransferFault
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
open IsaWitness.Std.Cycle IsaWitness.Std.Leak.Sve
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Chip
namespace IsaWitness.Chip.GB10.Ld1bBrRegistry
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

public theorem completed_run (m : BitVec 16) (addr : Int → BitVec 64) (acc : AccessDescriptor)
    (n k : Nat) (b : BitVec 8 × BitVec 128) (s r : State)
    (done : Completed (fun j => Mem_read (addr j) 1 acc)
        ((List.range' k n).filter fun (j : Nat) => Mask.active m 8 j) s r) :
    ∃ t, (walk (loadStep m addr acc) (fun v => Write.writeZ 0 v.2) n k b).run s = .ok () t := by
  induction n generalizing k b s with
  | zero =>
    obtain ⟨t,ok,_⟩ := write_ok b.2 s
    exact ⟨t,ok⟩
  | succ n ih =>
    rw [List.range', List.filter_cons] at done
    rw [walk,loadStep]
    cases act : Mask.active m 8 k
    · simp only [act,Bool.false_eq_true,ite_false] at done ⊢
      exact ih _ _ _ done
    · simp only [act,ite_true,Prog.run_call,Call.run,Mem.Call.run] at done ⊢
      cases done with
      | cons ok rest =>
        rw [ok]
        exact ih _ _ _ rest

public theorem one_hot_release (m : BitVec 16) (b : BitVec 64) (i : Nat)
    (lanes : ((List.range' 0 16).filter fun (j : Nat) => Mask.active m 8 j) = [i])
    (addr : address (b,b) i = 0#64 ∨ address (b,b) i = 4096#64) :
    let s := start m b
    (decoder Empty).select query = some ld1bBrKey ∧ Ready ld1bBr s ∧ CycleExecReady s ∧
    ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    (∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e query.word s) ∧
    ∀ (real : Type) [SailReal real], DecoderOutcome (__DecodeExecute (real := real) .__A64 query.word) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 query.word) s := by
  refine sparse_release m b ?_
  intro _ u hr hm _ live acc hq data init
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; exact (ready m b).aarch64
  have ram := Ld1bRegistry.ram_setup m b 1899 (some 123) hr hm
  have mem := Ld1bRegistry.mem_setup m b 1899 (some 123) hr
  have inv := Ld1bRegistry.inv_setup m b 1899 (some 123) hr []
  rcases addr with a | a
  · obtain ⟨v,r,ok,_⟩ := Ld1bRegistry.mapped_offset m b 1899 (some 123) hr hm hq
    rw [← a] at ok
    obtain ⟨t,ran⟩ := completed_run m (address (b,b)) acc 16 0 (data,init) u r
      (by rw [lanes]; exact .cons ok (.nil _))
    exact ld1b_completed_post m 0 data init 16 (address (b,b)) witFp ha ram mem inv hq ran
  · obtain ⟨t,bad,epi,btt⟩ := sve_load_abort (Ld1bRegistry.cfg_setup m b 1899 (some 123) hr)
      hm ha ram mem inv hq live (by rw [hr]; exact thisInstrA64_iff.2 rfl)
      (by rw [hr]; exact start_matches m b)
    rw [← a] at bad
    have ran : (load m 0 16 (address (b,b)) acc data init).run u =
        .error (.User (.Error_ExceptionTaken ())) t :=
      (load_fault ..).mpr ⟨[],i,[],u,lanes,.nil _,bad⟩
    exact ⟨cycleDecodeOutcome_of_taken ran epi, terminalUser ran rfl (by intro _; rw [ran]; exact btt)⟩

end IsaWitness.Chip.GB10.Ld1bBrRegistry
