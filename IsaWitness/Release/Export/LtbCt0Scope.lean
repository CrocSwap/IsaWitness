/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.LtbCt0Ready
import IsaWitness.Release.Export.SveV1.Step
/-!
# [X] CT0's entry scope at the two witness states (CT0 non-vacuity, part 4)

For the card's CT0 label at entry (phasec `CT0LessThanBit`'s `ltbLab base pa pb sec 0`) with
`base = 0x80`, `pa = 0`, `pb = 0x40` and `sec = secK` (PA `[0x20008, 0x20028)` and
`[0x20048, 0x20068)`, the two objects' limb bytes): `scope_stK` gives the scope `LtbScope … 0`
spelled out (PC at the card, `x0 = pa`, `x1 = pb`, the limb PAs in `sec`, `Debug.Off`,
`Debug.UserCtx`, no FEAT_NMI, `QuietPend`, no FEAT_TME, `BttNotReset`, `EdesrZero`,
`FetchReady` on `¬ sec`, `ProfInv` unfolded) at both states, and `mem_stK_low`: the two states' memories
agree off `sec`. The registers are equal (`regs_stK`) and the draw state too (`stK_choice`,
`stK_occ`); the limbs differ (`limbA_stK`, `limbB_stK`).
-/
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open IsaWitness.Release.Export.LtbWitness (stC byteC)
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.LtbCt0Witness
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier
set_option maxRecDepth 20000

/-- The secret PAs: the two objects' limb bytes. -/
def secK (p : Nat) : Prop := (0x20008 ≤ p ∧ p < 0x20028) ∨ (0x20048 ≤ p ∧ p < 0x20068)

/-- Off `secK` the two states' memories agree. -/
theorem mem_stK_low (k k' : Bool) (p : Nat) (h : ¬ secK p) :
    (stK k).mem.get? p = (stK k').mem.get? p :=
  mem_stK_agree k k' p (by unfold secK at h; omega) (by unfold secK at h; omega)

/-- The EL0 read of VA `i < 0x180` at `stK k` goes to PA `0x20000 + i` (as at `stC`). -/
theorem readPA_stK (k : Bool) (i : Nat) (hi : i < 0x180) (c : Cfg)
    (hc : cfgAt (stK k) (BitVec.ofNat 64 i) = some c) (pa : Nat) (u : Option LeafUpdate)
    (hr : okResult (translate c (memOf (stK k)) ⟨false, true, false, true⟩
      (BitVec.ofNat 64 i)) = some (pa, u)) : pa = 0x20000 + i := by
  rw [cfgAt_stK] at hc
  rw [translate_stK k _ c hc, LtbWitness.mem] at hr
  have hk : LtbWitness.chkC i (cfgAt stC (BitVec.ofNat 64 i)) = true := by
    rw [LtbWitness.cfgAt_low i hi]
    exact List.all_eq_true.mp LtbWitness.chkAll i (List.mem_range.mpr hi)
  rw [hc] at hk
  simp only [LtbWitness.chkC, Bool.and_eq_true] at hk
  obtain ⟨⟨hk, -⟩, -⟩ := hk
  rw [hr] at hk
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  exact hk.1

/-- The limb bytes' EL0 read PAs are secret (phasec `LimbPAs`), for both objects. -/
theorem limbPAs (k : Bool) (p : BitVec 64) (o : Nat) (hp : p = BitVec.ofNat 64 o)
    (ho : o = 0 ∨ o = 0x40) :
    ∀ i, i < 32 → ∀ c, cfgAt (stK k) (p + 8 + BitVec.ofNat 64 i) = some c →
      ∀ pa u, okResult (translate c (memOf (stK k))
        { fetch := false, read := true, write := false, aligned := true }
        (p + 8 + BitVec.ofNat 64 i)) = some (pa, u) → secK pa.toNat := by
  intro i hi c hc pa u hr
  have e : p + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (o + 8 + i) := by
    subst hp; rcases ho with rfl | rfl <;> (apply BitVec.eq_of_toNat_eq; simp)
  rw [e] at hc hr
  have h := readPA_stK k (o + 8 + i) (by omega) c hc pa u hr
  subst h
  change secK (0x20000 + (o + 8 + i))
  unfold secK
  omega

private theorem gcsB : featureAt regsK .FEAT_GCS = false := by decide +kernel
private theorem btypeB : regsK.PSTATE.BTYPE = 0#2 := by decide +kernel

/-- `ProfInv` (phasec's scope conjunct, `Forms.TwoRun.ProfInv`) spelled out: BTYPE 0, no GCS. -/
theorem profInv : regsK.PSTATE.BTYPE = 0#2 ∧ featureAt regsK .FEAT_GCS = false := ⟨btypeB, gcsB⟩

/-- **CT0's entry scope at both witness states** (phasec `LtbScope 0x80 0 0x40 secK 0`, spelled
out). -/
theorem scope_stK (k : Bool) :
    (stK k).regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * 0) ∧
    (0 = 0 → (stK k).regs.gpr[0] = 0#64 ∧ (stK k).regs.gpr[1] = 0x40#64) ∧
    (∀ i, i < 32 → ∀ c, cfgAt (stK k) (0#64 + 8 + BitVec.ofNat 64 i) = some c →
      ∀ pa u, okResult (translate c (memOf (stK k))
        { fetch := false, read := true, write := false, aligned := true }
        (0#64 + 8 + BitVec.ofNat 64 i)) = some (pa, u) → secK pa.toNat) ∧
    (∀ i, i < 32 → ∀ c, cfgAt (stK k) (0x40#64 + 8 + BitVec.ofNat 64 i) = some c →
      ∀ pa u, okResult (translate c (memOf (stK k))
        { fetch := false, read := true, write := false, aligned := true }
        (0x40#64 + 8 + BitVec.ofNat 64 i)) = some (pa, u) → secK pa.toNat) ∧
    Debug.Off (stK k) ∧ Debug.UserCtx (stK k) ∧ featureAt (stK k).regs .FEAT_NMI = false ∧
    IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend (stK k).regs ∧
    featureAt (stK k).regs .FEAT_TME = false ∧ BttNotReset (stK k).regs ∧
    IsaWitness.Std.EdesrZero (stK k).regs ∧
    IsaWitness.Release.TwoRun.FetchReady (fun p => ¬ secK p) (stK k) ∧
    ((stK k).regs.PSTATE.BTYPE = 0#2 ∧ featureAt (stK k).regs .FEAT_GCS = false) :=
  ⟨by rw [regs_stK, pc]; rfl, fun _ => ⟨x0, x1⟩,
    limbPAs k 0#64 0 rfl (.inl rfl), limbPAs k 0x40#64 0x40 rfl (.inr rfl),
    off k, user k, noNmi, quiet, noTme, bttNotReset, edesr,
    fetchReady_stK k _ (fun p h => by unfold secK; omega), profInv⟩

end IsaWitness.Release.Export.LtbCt0Witness
end
