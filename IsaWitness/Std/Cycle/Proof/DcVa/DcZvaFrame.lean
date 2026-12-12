module
public import IsaWitness.Std.Cycle.Proof.DcVa.Zva
public import IsaWitness.Std.Arch.Translate.Internal.L2.DcTopAddr
import all IsaWitness.Std.Cycle.Proof.DcVa.Zva
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Arch.Translate.Internal.L2.DcScope
import IsaWitness.Std.Cycle.Proof.S3PacKeyed
import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Arch.Translate.Internal.PropsAddr

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

-- CORE: every permitted block size divides a page.
private theorem block_dvd {r : Regs} (h : ZeroBlockWellFormed r) :
    0 < zvaSize r ∧ zvaSize r ∣ 4096 := by
  let b := (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r)).toNat
  have e : zvaSize r = 2 ^ (2 + b) := by rw [zvaSize_eq, Nat.pow_add]
  have le : zvaSize r ≤ 2048 := by rw [zvaSize_eq]; exact h.1
  rw [e] at le ⊢
  exact ⟨Nat.pow_pos (by decide), Nat.pow_dvd_pow 2
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (show 2 ^ (2+b) ≤ 2 ^ 12 by omega))⟩

-- CORE: the unused suffix of the page is a positive multiple of the block size.
private theorem block_fit {n pa : Nat} (hn : n ∣ 4096) (ha : n ∣ pa) (i : Nat) (hi : i < n) :
    pa % 4096 + i < 4096 := by
  have hd := Nat.dvd_sub hn ((Nat.dvd_mod_iff hn).mpr ha)
  have := Nat.le_of_dvd (by omega) hd
  omega

-- CORE: translation keeps the granule offset. Backing excludes wrap and UART for each byte.
private theorem zva_byte {sX : State} (hb : DataMemoryBacked sX) {r : Regs} (hz : ZeroBlockWellFormed r)
    {x : BitVec 64} {c : Translate.Cfg} {a : Translate.Access}
    (cfg : Translate.cfgAt sX (Align_bits x (zvaSize r)) = some c) (hf : a.fetch = false) (hw : a.write = true)
    {alt : Translate.Alt}
    (mem : alt ∈ (Translate.translate c (Translate.memOf sX) a (Align_bits x (zvaSize r))).alts)
    {pa : BitVec 56} {attrs : Translate.Attrs} {ng gp : Bool}
    (ok : alt.outcome = .ok pa.toNat attrs ng gp) (i : Nat) (hi : i < zvaSize r) :
    ZvaByteOK sX (pa + BitVec.ofNat 56 i) := by
  obtain ⟨pos, dvd⟩ := block_dvd hz
  have kept := Translate.offsetKept c _ _ _ _ _ _ _ _ mem ok
  have gran : 4096 ∣ 2 ^ Translate.granuleBits c.tgx :=
    Nat.pow_dvd_pow 2 (Translate.granuleBits_ge c.tgx)
  have align : zvaSize r ∣ pa.toNat := by
    rw [← Nat.dvd_mod_iff (Nat.dvd_trans dvd gran), kept, Nat.dvd_mod_iff (Nat.dvd_trans dvd gran),
      Mem.Store.alignBits_toNat_n x _ pos]
    exact Nat.dvd_mul_left _ _
  have fit := block_fit dvd align i hi
  obtain ⟨bound, backed⟩ := hb.pageBacked _ _ cfg a hf alt mem _ _ _ _ ok
  unfold pageBase at bound backed
  have mm := (backed _ fit).2
  rw [show pa.toNat / 4096 * 4096 + (pa.toNat % 4096 + i) = pa.toNat + i by omega] at mm
  have sum : (pa + BitVec.ofNat 56 i).toNat = pa.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^56 by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨Mem.Store.slice_ne _ _ ?_, _, c, a, cfg, hf, hw, alt, mem, _, _, _, _, ok, ?_⟩
  · rw [sum, show (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)).toNat =
        UART_BASE.toNat by decide]
    intro eq
    simp [Translate.isMMIO, eq] at mm
  · rw [sum]; omega

-- CORE: recover the actual successful aligned write and transport it to the instruction start.
public theorem zvaStoreFrame_of_scope {W : Footprint} {sX : State} (step : Translate.Proof.StDcS1)
    (hC : GapCtx W sX)
    (scope : ∀ {u : State}, ExecInvW W sX u → ∀ (va : BitVec 64) (acc : AccessDescriptor),
      DcZeroDesc u.regs acc → ∃ c, Translate.Proof.DcScope u va acc c ∧ acc.acctype = .AccessType_DCZero) :
    ZvaStoreFrame W sX := by
  intro acc x u md t hu hd hr hnf i hi
  let va := Align_bits x (zvaSize u.regs)
  obtain ⟨c, sc, hz⟩ := scope hu va acc hd
  obtain ⟨ad, v, hres, o, up, evs, hag, _, hev, _⟩ :=
    Translate.Proof.translateAddress_cache step sc (zvaSize u.regs)
  rw [hr] at hres
  cases hres
  cases o with
  | fault k l =>
    have code : md.fault.statuscode = k.code := hag.2.1
    rw [IsFault, code] at hnf
    cases k <;> contradiction
  | ok pa ats ng gp =>
    have hp : md.paddress.address.toNat = pa := hag.2.2.1
    subst pa
    obtain ⟨alt, hm, ho⟩ := hev.2.1 hz _ _ _ _ rfl
    obtain ⟨_, _, _, _, cfg, inv⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hu).1).1
    have cfgX : Translate.cfgAt sX va = some c := (cfg va).symm.trans sc.cfg
    obtain ⟨alt0, mem, ok⟩ := (takenInv_translate inv cfgX (Translate.accessOf acc true)).2 alt hm _ _ _ _ ho
    have hf : (Translate.accessOf acc true).fetch = false := by
      change (acc.acctype == AccessType.AccessType_IFETCH) = false
      rw [hz]; rfl
    have hw : (Translate.accessOf acc true).write = true := by
      change acc.write = true
      rcases sc.kind.2 with h | h | h
      · cases h.1.symm.trans hz
      · cases h.1.symm.trans hz
      · exact h.2
    exact zva_byte (dataMemoryBacked_of_gapCtx hC) (zeroBlock_of_gapCtx hC hu) (x := x) cfgX hf hw mem ok i hi

end IsaWitness.Std.Cycle.Proof.DcVa

