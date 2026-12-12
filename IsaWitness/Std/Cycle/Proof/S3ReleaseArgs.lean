/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3WriteV2Bridge
public import IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs
import all IsaWitness.Std.Cycle.Proof.S3GapStraddleArgs
public import IsaWitness.Std.Cycle.Proof.S3GapStoreArgs
public import IsaWitness.Std.Cycle.Proof.S3StraddleBlocked
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Cycle.Proof.S3GapStoreArgs
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
import all IsaWitness.Std.Cycle.Proof.S3StoreCall
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
import IsaWitness.Std.Arch.Memory.Internal.StoreOrd
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

namespace Stlur
private theorem writeQ_scope {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor} (hQ : WriteQV2 n acc)
    (va : BitVec 64) : ∃ c : Translate.Cfg, Translate.InScope u va acc c := by
  obtain ⟨_, hEl, hSs, hTy, hTx, hNf, hFf, hLs, hTa, hA32, -⟩ := hQ
  exact inScope_of_execInvW hB hI va acc hEl hSs hTy ⟨hTx, hNf, hFf, hLs, hTa, hA32⟩

private theorem writeQ_scopes {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u) {n : Nat} {acc : AccessDescriptor} (hQ : WriteQV2 n acc)
    {va : BitVec 64} {c : Translate.Cfg} (hcfgs : ∀ j < n, Translate.cfgAt u (va + BitVec.ofNat 64 j) = some c) :
    ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c := by
  intro i hi
  obtain ⟨c', hSc'⟩ := writeQ_scope hB hI hQ (va + BitVec.ofNat 64 i)
  have := Option.some.inj (hSc'.cfg.symm.trans (hcfgs i hi))
  subst this
  exact hSc'


/-- Off the SIMD halves branch, the ordered and first-fault disjuncts
already cover SIMD release. -/
public theorem releaseNoHalves {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (v : BitVec (n * 8)) (hQ : WriteQV2 n acc)
    (hEx : acc.exclusive = false) (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    MemWritePremise u va n acc v := by
  obtain ⟨c, hSc⟩ := writeQ_scope hB hI hQ va

  by_cases hNS : NoVaRangeStraddle va n
  case neg =>
    obtain ⟨hn1, hn16⟩ := width_bounds hQ.1
    have hCr : ¬ inQuantity16 va n := fun hIn => hNS (noStraddle_of_inQuantity hIn hn1 hn16)
    have hF := faults_of hI hSc hn16 hNS
    unfold MemWritePremise
    obtain ⟨hWd, -, -, hTy, -, -, -, -, -, -, hWr, hRd, hAt, hRcw, -⟩ := hQ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hSc, hF, hTy, hNoHalves, hEx, hAt, hRcw, hWr, hRd,
      memPremises_of_execInvW hB hI hM, hWd, bigEndian_false_of_execInvW hB hI _ (wNotNV2 hTy), hCr⟩))))
  obtain ⟨hcfgsU, hcfgsX⟩ := straddle_cfgs hI hSc.cfg hNS
  have hScs := writeQ_scopes hB hI hQ hcfgsU
  obtain ⟨hWd, -, -, hTy, -, -, -, -, -, -, hWr, -, hAt, hRcw, -⟩ := hQ
  unfold MemWritePremise
  refine Or.inr (Or.inl ⟨c, hSc, hTy, hNoHalves, hEx, hAt, hRcw, hWr, memPremises_of_execInvW hB hI hM, hWd, hOrd,
    bigEndian_false_of_execInvW hB hI _ (wNotNV2 hTy), fun _ => hScs, fun hIn alt halt pa a g p hok => ?_,
    fun _ => storeCrossBacking hB hI hTy hWr hcfgsX hcfgsU⟩)
  obtain ⟨h1, h2, -⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (wAccessOf_fetch _ hTy) hWd hIn alt halt
    pa a g p hok
  exact ⟨h1, h2⟩

/-- In a straddle the first translation only faults. Otherwise recover scope
and backing afresh in the state after the low half, including its walk updates. -/
public theorem releaseHalvesArgs {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {acc : AccessDescriptor} (hQ : WriteQV2 16 acc)
    (hAs : acc.acctype = .AccessType_ASIMD) (hAl8 : IsAligned__1 va 8 = true) :
    ∃ c : Translate.Cfg,
      Translate.InScope u va acc c ∧ Mem.Store.MemPremises u ∧
      va.toNat % 8 = 0 ∧ acc.acctype = .AccessType_ASIMD ∧
      Translate.runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va 16)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) ∧
      (∀ low t, Mem.Store.PairPost u (Translate.translate c (Translate.memOf u)
          (Translate.accessOf acc (IsAligned__1 va 16)) va) c.ee 8 low t →
        Translate.InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc (IsAligned__1 va 16))
            (BitVec.addInt va 8)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) := by
  obtain ⟨c, hSc⟩ := writeQ_scope hB hI hQ va
  obtain ⟨-, hEl, hSs, hTy, hTx, hNf, hFf, hLs, hTa, hA32, hWr, -⟩ := hQ
  have h8 : va.toNat % 8 = 0 := by
    have h := (readAlignment_eq va (n := 8) (by simp)).symm.trans hAl8
    unfold isAligned at h
    simpa using h
  refine ⟨c, hSc, memPremises_of_execInvW hB hI hM, h8, hAs,
    bigEndian_false_of_execInvW hB hI _ (wNotNV2 hTy), ?_, ?_⟩
  · intro alt halt pa a g p hok
    obtain ⟨hmm, hlt, -⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (wAccessOf_fetch _ hTy)
      (n := 8) (by simp) (half_inQuantity h8) alt halt pa a g p hok
    exact ⟨hmm, hlt⟩
  · intro low t hpost
    by_cases hNS : NoVaRangeStraddle va 16
    case neg => exact (pairPost_false (faults_of hI hSc (by decide) hNS) hpost).elim
    have hcfg8 : Translate.cfgAt u (BitVec.addInt va 8) = some c := by
      rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from addInt_natCast va 8]
      exact (straddle_cfgs hI hSc.cfg hNS).1 8 (by omega)
    have htags : t.tags = u.tags := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ht⟩ := hpost; exact ht
    have hregs : t.regs = u.regs := by obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := hpost; exact hr
    have hIt := execInvW_pairPost hB hI hSc.cfg (wAccessOf_fetch _ hTy) hWr
      (storePage_of_quantity (n := 8) (by simp) (half_inQuantity h8)) hpost htags
    have hcfgT : Translate.cfgAt t (BitVec.addInt va 8) = some c :=
      Translate.Proof.cfgAt_some_of_regs hcfg8 hregs
    obtain ⟨c', hSc'⟩ := inScope_of_execInvW hB hIt (BitVec.addInt va 8) acc hEl hSs hTy
      ⟨hTx, hNf, hFf, hLs, hTa, hA32⟩
    have := Option.some.inj (hSc'.cfg.symm.trans hcfgT)
    subst this
    refine ⟨hSc', fun alt halt pa a g p hok => ?_⟩
    have h8' : (BitVec.addInt va 8).toNat % 8 = 0 := by
      rw [show BitVec.addInt va 8 = va + BitVec.ofNat 64 8 from addInt_natCast va 8, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨hmm, hlt, -⟩ := quantityBacked_of_execInvW hB hIt hcfgT (wAccessOf_fetch _ hTy)
      (n := 8) (by simp) (half_inQuantity h8') alt halt pa a g p hok
    exact ⟨hmm, hlt⟩

end Stlur
end IsaWitness.Std.Cycle.Proof
