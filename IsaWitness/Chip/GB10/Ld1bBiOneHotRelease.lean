/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiFaultRelease
import IsaWitness.Chip.GB10.Ld1bBrOneHotRelease
import IsaWitness.Chip.GB10.Ld1bMappedOffset
import all IsaWitness.Std.Forms.Sve.Mask.Active
import all IsaWitness.Std.Forms.Sve.Mask.Defs
import IsaWitness.Chip.GB10.Ld1bCompletedPost
import all IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Chip.GB10.Ld1bRegistryGate
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.Bytes.TransferFault
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.Forms.Sve.Bytes
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Chip
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

private theorem one_hot_post (m : BitVec 16) (b : BitVec 64) (i : Nat)
    (lanes : ((List.range' 0 16).filter fun (j : Nat) => Mask.active m 8 j) = [i])
    (act : Mask.anyActive m 8 = true)
    (addr : address 0 16 b i = 0#64 ∨ address 0 16 b i = 4096#64) :
    ExactTransferPost fields (start m b) := by
  have vl := (transfer_ready m b).2.2.2
  unfold ExactTransferPost
  rw [vl]
  intro vl0 n mask t tr tm te _ _ u init data acc ur um ue _ p eq
  obtain ⟨w,a,d,v,wr,wm,_,q,go⟩ := finish_to_load m b act t tr tm te
  have same := eq.symm.trans go
  have ha : w.regs.PSTATE.nRW = 0#1 := by rw [wr]; rfl
  have hi := inv m b wr []
  rcases addr with ok | fault
  · obtain ⟨x,r,rd,_⟩ := mapped_offset m b 1960 none wr wm q
    rw [← ok] at rd
    obtain ⟨z,ran⟩ := Ld1bBrRegistry.completed_run m (address 0 16 b) a 16 0 (d,v) w r
      (by rw [lanes]; exact .cons rd (.nil _))
    have post := ld1b_completed_post m 0 d v 16 (address 0 16 b) witFp ha
      (ram m b wr wm) (mem m b wr) hi q ran
    exact ⟨decoderOutcome_of_eq same post.1,CntdTerminal.transfer (wr.trans ur.symm) same post.2⟩
  · obtain ⟨z,bad,ep,bt⟩ := sve_load_abort (same_cfg m b wr) wm ha (ram m b wr wm)
      (mem m b wr) hi q hi.1.1.1 (by rw [wr]; exact thisInstrA64_iff.2 rfl)
      (by rw [wr]; exact (transfer_ready m b).2.2.1)
    rw [← fault] at bad
    have ran : p.run u = .error (.User (.Error_ExceptionTaken ())) z :=
      same.trans ((load_fault ..).mpr ⟨[],i,[],w,lanes,.nil _,bad⟩)
    exact ⟨cycleDecodeOutcome_of_taken ran ep, terminalUser ran rfl (by intro _; rw [ran]; exact bt)⟩

/-- Each of the sixteen predicate bits can be the sole active byte, with its
effective address either mapped or the first byte of the unmapped page. -/
public theorem one_hot_release {real : Type} [SailReal real] (i : Fin 16) (fault : Bool) :
    let m := 1#16 <<< i.val
    let va := if fault then 4096#64 else 0#64
    let b := va - BitVec.ofNat 64 i.val
    ((List.range' 0 16).filter fun (j : Nat) => Mask.active m 8 j) = [i.val] ∧
    Mask.anyActive m 8 = true ∧ address 0 16 b i.val = va ∧
    (decoder Empty).select query = some ld1bBiKey ∧
    (∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e query.word (start m b)) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 query.word) (start m b) ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 query.word) (start m b) := by
  have all : ∀ (j : Fin 16) (bad : Bool),
      let bits := 1#16 <<< j.val
      let target := if bad then 4096#64 else 0#64
      ((List.range' 0 16).filter fun (l : Nat) => Mask.active bits 8 l) = [j.val] ∧
      Mask.anyActive bits 8 = true ∧
      address 0 16 (target - BitVec.ofNat 64 j.val) j.val = target := by decide +kernel
  intro m va b
  obtain ⟨one,active,ptr⟩ := all i fault
  have addr : address 0 16 b i.val = 0#64 ∨ address 0 16 b i.val = 4096#64 := by
    have he : address 0 16 b i.val = va := ptr
    rw [he]
    unfold va
    split <;> simp
  exact ⟨one, active, ptr, selected_transfer m b (one_hot_post m b i.val one active addr)⟩

end IsaWitness.Chip.GB10.Ld1bRegistry
