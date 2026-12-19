/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public noncomputable section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
private theorem peel81 {α β : Type} {f : SailM α} {g : α → SailM β}
    {s t : State} {x : β} (h : (f >>= g) s = .ok x t) :
    ∃ y u, f s = .ok y u ∧ g y u = .ok x t := by
  cases e : f s with
  | ok y u => exact ⟨y,u,rfl,by simpa only [bind,EStateM.bind,e] using h⟩
  | error => simp only [bind,EStateM.bind,e] at h; cases h

private theorem top81 {a : BitVec 64} {el : BitVec 2} {s t : State} {n : Int}
    (h : AddrTop a true el s = .ok n t) : n = 31 ∨ n = 55 ∨ n = 63 := by
  unfold AddrTop at h
  obtain ⟨_,_,_,h⟩ := peel81 h
  obtain ⟨_,_,_,h⟩ := peel81 h
  obtain ⟨_,_,_,h⟩ := peel81 h
  obtain ⟨b,_,_,h⟩ := peel81 h
  cases b with
  | true => cases h; exact .inl rfl
  | false =>
    obtain ⟨v,_,_,h⟩ := peel81 h
    cases h
    split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

theorem branchLowNine {a pc : BitVec 64} {el : BitVec 2} {s t : State}
    (h : AArch64_BranchAddr a el s = .ok pc t) :
    pc.extractLsb' 0 9 = a.extractLsb' 0 9 := by
  unfold AArch64_BranchAddr at h
  obtain ⟨_,_,_,h⟩ := peel81 h
  obtain ⟨_,_,_,h⟩ := peel81 h
  obtain ⟨n,_,hTop,h⟩ := peel81 h
  split at h
  · cases h; rfl
  obtain ⟨_,_,_,h⟩ := peel81 h
  obtain ⟨b,_,_,h⟩ := peel81 h
  cases h
  rcases top81 hTop with rfl|rfl|rfl <;> cases b <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  all_goals
    have h31 : i < 32 := by omega
    have h55 : i < 56 := by omega
    have h63 : i < 64 := by omega
    simp [h31, h55, h63, hi, Sail.BitVec.zeroExtend, sign_extend, Sail.BitVec.signExtend,
      Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.zeroExtend,
      show Sail.Int.toNatChecked 31 = 31 by rfl, show Sail.Int.toNatChecked 55 = 55 by rfl,
      show Sail.Int.toNatChecked 63 = 63 by rfl, BitVec.getElem_signExtend]

theorem branchBits81 {a pc : BitVec 64} {el : BitVec 2} {s t : State}
    (h : AArch64_BranchAddr a el s = .ok pc t) :
    pc.extractLsb' 7 2 = a.extractLsb' 7 2 := by

  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have low := congrArg (fun x : BitVec 9 => x.getLsbD (7 + i)) (branchLowNine h)
  have hi9 : 7 + i < 9 := by omega
  simpa [BitVec.getLsbD_extractLsb', hi, hi9] using low

theorem receiptSyncLow {s t : State} {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {sub : SubFootprints}
    (receipt : Iesb.Receipt sub el rec ret 0 s t) :
    t.regs._PC.extractLsb' 0 9 = 0#9 := by
  obtain ⟨q,_,read,_,_,_,pc,_⟩ := receipt
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨u,run,_⟩,_⟩ := read
  rw [pc,branchLowNine run]
  unfold vectorAddr
  rw [BitVec.setWidth_eq,BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  unfold vectorOffset
  split <;> split <;> rfl

theorem receiptBits81 {s t : State} {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int} {sub : SubFootprints}
    (receipt : Iesb.Receipt sub el rec ret off s t)
    (offset : off = 0x80 ∨ off = 0x100 ∨ off = 0x180) :
    t.regs._PC.extractLsb' 7 2 = (BitVec.ofInt 11 off).extractLsb' 7 2 := by
  obtain ⟨q,_,read,_,_,_,pc,_⟩ := receipt
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨u,run,_⟩,_⟩ := read
  rw [pc,branchBits81 run]
  unfold vectorAddr
  rw [BitVec.setWidth_eq,BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  unfold vectorOffset
  rcases offset with rfl|rfl|rfl <;> split <;> split <;> rfl

end IsaWitness.Std.Exception
end
