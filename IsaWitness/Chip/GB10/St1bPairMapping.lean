/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveStoreFaultSat
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveCrossMapping
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
public import IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
import all IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
import all IsaWitness.Std.Arch.Fetch.FetchReadAgree

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.St1bRegistry.Pair
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Leak.Sve IsaWitness.Std.Forms.Sve.Bytes

variable {s u : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}

private theorem wrFirst : okResult (translate wCfg (memOf (st false)) wrAccess 4092#64) =
    some (0x20ffc, none) := by
  have h : (match okResult (translate wCfg (memOf (st false)) wrAccess 4092#64) with
    | some (pa, none) => pa == 0x20ffc | _ => false) = true := by rw [memOf_st]; decide +kernel
  generalize okResult (translate wCfg (memOf (st false)) wrAccess 4092#64) = o at h ⊢
  cases o with
  | none => cases h
  | some p =>
    obtain ⟨pa, u⟩ := p
    cases u with
    | some _ => cases h
    | none =>
      change (pa == 0x20ffc) = true at h
      rw [beq_iff_eq.mp h]

private theorem wrSecond : okResult (translate wCfg (fun a => if a == 0x20ffc then 0xab#8 else memOf (st false) a) wrAccess 4094#64) =
    some (0x20ffe, none) := by
  have h : (match okResult (translate wCfg (fun a => if a == 0x20ffc then 0xab#8 else memOf (st false) a) wrAccess 4094#64) with
    | some (pa, none) => pa == 0x20ffe | _ => false) = true := by rw [memOf_st]; decide +kernel
  generalize okResult (translate wCfg (fun a => if a == 0x20ffc then 0xab#8 else memOf (st false) a) wrAccess 4094#64) = o at h ⊢
  cases o with
  | none => cases h
  | some p =>
    obtain ⟨pa, u⟩ := p
    cases u with
    | some _ => cases h
    | none =>
      change (pa == 0x20ffe) = true at h
      rw [beq_iff_eq.mp h]

private theorem later_store {pa : Nat} (ram : DataMemoryBacked s) (mem : MemPremises s)
    (inv : ExecInvW [] s u) (hq : SveByteWriteQ u 1 acc) (hc : cfgAt u va = some c)
    (ok : okResult (translate c (memOf u) wrAccess va) = some (pa, none)) (v : BitVec 8) :
    ∃ t, Mem_set va 1 acc v u = .ok () t ∧ t.mem = u.mem.insert pa v := by
  obtain ⟨c', sc⟩ := sveByteWriteQ_scope ram inv hq va
  have eq := Option.some.inj (sc.cfg.symm.trans hc)
  subst c'
  rw [← access_write hq] at ok
  obtain ⟨a, ng, gp, one⟩ := UserView.okResult_some ok
  obtain ⟨_, k, _, _, hat, _⟩ := hq
  have hk : DataKind acc.acctype := .inr (.inr k)
  have backed := quantityBacked_of_execInvW ram inv sc.cfg
    (dataKind_accessOf_fetch true hk) (.inl rfl) (byte_inQuantity va)
  have little := bigEndian_false_of_execInvW ram inv _ (dataKind_notNV2 hk)
  have runs := memSet2_alignedTransfer_runV2 (n := 1) false false v sc hk hat (memPremises_of_execInvW ram inv mem) (.inl rfl)
    (isAligned_one _) (byte_inQuantity va) (by simp) little (by
      intro alt ha
      have he := ha
      rw [one, List.mem_singleton] at he
      subst alt
      have b := backed _ ha pa a ng gp rfl
      exact ⟨pa, a, ng, gp, rfl, b.1, b.2.1⟩) (by rw [k]; rfl)
  obtain ⟨⟨⟩, t, done, alt, ha, pa2, _, _, _, ho, _, same, _⟩ := runs
  rw [one, List.mem_singleton] at ha
  subst alt
  cases ho
  refine ⟨t, ?_, ?_⟩
  · rw [Mem_set.eq_def, Sail.BitVec.castWidth_eq, done]
  · change t.mem = u.mem.insert pa (v.extractLsb' 0 8) at same
    simpa using same

end IsaWitness.Chip.GB10.St1bRegistry.Pair
