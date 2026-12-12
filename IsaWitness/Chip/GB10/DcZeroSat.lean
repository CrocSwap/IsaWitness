module
public import IsaWitness.Chip.GB10.DcMappedSat
public import IsaWitness.Std.Cycle.Proof.DcVa.Zva
import IsaWitness.Std.Cycle.Proof.DcVa.DcZeroScope
import IsaWitness.Std.Cycle.Proof.DcVa.DcZvaFrame
import IsaWitness.Std.Arch.Translate.Internal.L2.DcS1Closed
import IsaWitness.Std.Arch.Translate.Internal.L2.DcMappedAddr
import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
import all IsaWitness.Std.Cycle.Proof.DcVa.Zva
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Model.Regime

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.DcVa
namespace IsaWitness.Chip.GB10.DcMappedSat
set_option autoImplicit false

private theorem zero_align (r : Regs) : Align_bits 0#64 (zvaSize r) = 0#64 := by
  have hpos : 0 < zvaSize r := by
    rw [zvaSize_eq]
    exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  apply BitVec.eq_of_toNat_eq
  rw [Mem.Store.alignBits_toNat_n _ _ hpos]
  simp

/-- A real fetch reaches the DC ZVA premises. The constructor and the translation
succeed, the block is nonempty, and every byte is in the protected store frame. -/
public theorem dc_zero_mapped_sat :
    ∃ (W : Footprint) (sX t u : State) (acc : AccessDescriptor) (md : AddressDescriptor) (v : State),
      GapCtx W sX ∧ ExecInvW W sX sX ∧
      CreateAccDescDCZero false true sX = .ok acc t ∧ u = bumpState 1677 t ∧
      ExecInvW W sX u ∧ DcZeroDesc u.regs acc ∧ 0 < zvaSize u.regs ∧
      AArch64_TranslateAddress (Align_bits 0#64 (zvaSize u.regs)) acc true (zvaSize u.regs : Int) u = .ok md v ∧
      IsFault md = false ∧ md.paddress.address.toNat = 0x20000 ∧
      ∀ i < zvaSize u.regs, ZvaByteOK sX (md.paddress.address + BitVec.ofNat 56 i) := by
  obtain ⟨W, sX, c, hC, hI, hc, mapped⟩ := mapped_reach
  have uc := SysOpsW.userCtx_of_strong hI.1.1
  obtain ⟨acc, t, ht, hr, hm, htags⟩ := Mem.createAccDescDCZero_same false true sX uc.el0
    uc.noAArch32Above uc.aa64el0 uc.securityEncoding uc.aarch64 hI.1.1.2.1.1.2.1
  let u := bumpState 1677 t
  have hu : ExecInvW W sX u := execInvW_same (s := sX) (t := u) hr hm htags hI
  have hd : DcZeroDesc u.regs acc := ⟨sX, t, hr.symm, ht⟩
  obtain ⟨c', sc, hz⟩ := dcZero_scope hC hu 0#64 acc hd
  have ec : c' = c := Option.some.inj (sc.cfg.symm.trans ((cfgAt_regs_only sX u 0#64 hr).trans hc))
  subst c'
  have hw : acc.write = true := by
    rcases sc.kind.2 with h | h | h
    · rw [hz] at h; cases h.1
    · rw [hz] at h; cases h.1
    · exact h.2
  have ae : accessOf acc true = ⟨false, false, true, true⟩ := by
    unfold accessOf
    rw [sc.kind.1, hw, hz]
    rfl
  have me : memOf u = memOf sX := by
    have h : u.mem = sX.mem := hm
    unfold memOf
    rw [h]
  obtain ⟨md, v, hrun, hnf, hpa⟩ := dcMapped_run (pa := 0x20000) sc
    (by rw [me, ae]; exact mapped true) (zvaSize u.regs)
  rw [← zero_align u.regs] at hrun
  have frame := zvaStoreFrame_of_scope s1translate_cache hC (dcZero_scope hC)
  exact ⟨W, sX, t, u, acc, md, v, hC, hI, ht, rfl, hu, hd,
    by rw [zvaSize_eq]; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),
    hrun, hnf, hpa, frame acc 0#64 u md v hu hd hrun hnf⟩

end IsaWitness.Chip.GB10.DcMappedSat
