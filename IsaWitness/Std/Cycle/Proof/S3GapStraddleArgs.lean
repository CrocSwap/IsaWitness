module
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

/-! # Gaps 4 and 5 without `NoVaRangeStraddle` (plan item 3.6)

The memory premises (`MemReadPremise`, `MemReadPPremise`, `MemWritePremise`, `MemWritePPremise`) at every call the
`.read` / `.readP` / `.write` / `.writeP` clauses admit, with no per-access straddle hypothesis. A non-straddling
access goes through the existing producers (`S3GapReadArgs`, `S3GapStoreArgs`). A straddling access crosses a
16-byte quantity and its first byte's walk only faults under the kernel's `E0PD1` (`straddle_faults`): byte-crossing
and ordered crossing accesses take the straddle disjunct; the two-halves accesses (AdvSIMD halves, ordered AdvSIMD at
8 mod 16, pair aligned-half crossing) take their usual disjunct, whose second half is assumed only after the first
half completes, which a straddle never does. -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- An access inside one 16-byte quantity does not straddle VA bit 55. -/
private theorem noStraddle_of_inQuantity {va : BitVec 64} {n : Nat} (h : inQuantity16 va n) (hn : 1 ≤ n)
    (hn16 : n ≤ 16) : NoVaRangeStraddle va n := by
  have hq := inQuantity16_toNat h hn hn16
  intro i hi
  have hv := va.isLt
  have key : (va.toNat + i % 2 ^ 64) % 2 ^ 64 / 2 ^ 55 = va.toNat / 2 ^ 55 := by
    simp only [Nat.reducePow] at *
    omega
  simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq, key]

private theorem width_bounds {n : Nat} (hW : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) : 1 ≤ n ∧ n ≤ 16 := by
  rcases hW with rfl | rfl | rfl | rfl | rfl <;> omega

/-- A straddling access at a call state: its first byte's walk only faults (`straddle_faults`, `E0PD1` from the
invariant). -/
private theorem faults_of {W : Footprint} {sX u : IsaWitness.Std.State} (hI : ExecInvW W sX u) {va : BitVec 64}
    {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg} (hSc : Translate.InScope u va acc c) (hn : n ≤ 16)
    (hS : ¬ NoVaRangeStraddle va n) :
    ∀ (m : Translate.PhysMem) aligned, ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level :=
  fun m _ => S3StraddleBlocked.straddle_faults hSc.cfg hn hS hI.1.1.2.2.1.e0pd1 m _

private theorem readPost_false {c : Translate.Cfg} {va : BitVec 64} {acc : AccessDescriptor}
    (hF : ∀ (m : Translate.PhysMem) aligned, ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    {m : Translate.PhysMem} {aligned : Bool} {s : IsaWitness.Std.State} {ee : Bool} {n : Nat} {v : BitVec (n * 8)}
    {t : IsaWitness.Std.State}
    (h : ReadPost s (Translate.translate c m (Translate.accessOf acc aligned) va) ee n v t) : False := by
  obtain ⟨alt, member, pa, a, g, p, ok, -⟩ := h
  obtain ⟨kind, level, fault⟩ := hF m aligned alt member
  rw [fault] at ok
  cases ok

private theorem storePost_false {c : Translate.Cfg} {va : BitVec 64} {acc : AccessDescriptor}
    (hF : ∀ (m : Translate.PhysMem) aligned, ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    {m : Translate.PhysMem} {aligned : Bool} {s : IsaWitness.Std.State} {ee : Bool} {n : Nat} {v : BitVec (8 * n)}
    {t : IsaWitness.Std.State}
    (h : StorePost s (Translate.translate c m (Translate.accessOf acc aligned) va) ee n v t) : False := by
  obtain ⟨alt, member, pa, a, g, p, ok, -⟩ := h
  obtain ⟨kind, level, fault⟩ := hF m aligned alt member
  rw [fault] at ok
  cases ok

private theorem pairPost_false {c : Translate.Cfg} {va : BitVec 64} {acc : AccessDescriptor}
    (hF : ∀ (m : Translate.PhysMem) aligned, ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    {m : Translate.PhysMem} {aligned : Bool} {s : IsaWitness.Std.State} {ee : Bool} {n : Nat} {v : BitVec (8 * n)}
    {t : IsaWitness.Std.State}
    (h : PairPost s (Translate.translate c m (Translate.accessOf acc aligned) va) ee n v t) : False := by
  obtain ⟨alt, member, pa, a, g, p, ok, -⟩ := h
  obtain ⟨kind, level, fault⟩ := hF m aligned alt member
  rw [fault] at ok
  cases ok

/-- The AdvSIMD two-halves arguments of a straddling access: the second half is never reached. -/
private theorem simdReadArgs_straddle {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {acc : AccessDescriptor} {pair : Bool} {c : Translate.Cfg} (hSc : Translate.InScope u va acc c)
    (hF : ∀ (m : Translate.PhysMem) aligned, ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (hD : Mem.Store.DataLoadAcc acc) (hAs : acc.acctype = .AccessType_ASIMD) (hAl8 : IsAligned__1 va 8 = true)
    (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va (if pair then 8 else 16) = true) :
    SimdReadArgs u va acc c pair := by
  have hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD := Or.inr hAs
  have h8 : va.toNat % 8 = 0 := by
    have h := (readAlignment_eq va (n := 8) (by simp)).symm.trans hAl8
    unfold isAligned at h
    simpa using h
  refine ⟨hSc, hD, hAs, memPremises_of_execInvW hB hI hM, h8, bigEndian_false_of_execInvW hB hI _ (notNV2 hTy),
    hOrd, ?_, fun low t hpost => (readPost_false hF hpost).elim⟩
  intro alt halt pa a g p hok
  obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (accessOf_fetch _ hTy)
    (n := 8) (by simp) (half_inQuantity h8) alt halt pa a g p hok
  exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

/-- The ordered AdvSIMD read at 8 mod 16 of a straddling access. -/
private theorem simdMidReadArgs_straddle {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg} (hSc : Translate.InScope u va acc c)
    (hF : ∀ (m : Translate.PhysMem) aligned, ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (hD : Mem.Store.DataLoadAcc acc) (hAs : acc.acctype = .AccessType_ASIMD) (hAl8 : IsAligned__1 va 8 = true)
    (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = true) (h16 : IsAligned__1 va 16 = false) :
    SimdMidReadArgs u va acc c := by
  have hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD := Or.inr hAs
  have h8 : va.toNat % 8 = 0 := by
    have h := (readAlignment_eq va (n := 8) (by simp)).symm.trans hAl8
    unfold isAligned at h
    simpa using h
  have hmid : va.toNat % 16 = 8 := by
    have h := (readAlignment_eq va (n := 16) (by simp)).symm.trans h16
    unfold isAligned at h
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    omega
  refine ⟨hmid, hOrd, hSc, hD, hAs, memPremises_of_execInvW hB hI hM,
    bigEndian_false_of_execInvW hB hI _ (notNV2 hTy), ?_, fun low t hpost => (readPost_false hF hpost).elim⟩
  intro alt halt pa a g p hok
  obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (accessOf_fetch _ hTy)
    (n := 8) (by simp) (half_inQuantity h8) alt halt pa a g p hok
  exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

/-- The pair aligned-half crossing arguments of a straddling access. -/
private theorem pairCrossReadArgs_straddle {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg} (hSc : Translate.InScope u va acc c)
    (hF : ∀ (m : Translate.PhysMem) aligned, ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (hD : Mem.Store.DataLoadAcc acc) (hW : n = 8 ∨ n = 16) (hAl : isAligned va (n / 2) = true)
    (hCross : ¬ inQuantity16 va n)
    (hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    PairCrossReadArgs u va n acc c := by
  have hTy := hD.data
  have hh := readHalf_of hW
  have hHW : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨ readHalf n = 16 := by
    rw [hh]; omega
  have hHal : isAligned va (readHalf n) = true := by rw [hh]; exact hAl
  have hq1 := inQuantity16_of_aligned hHW hHal
  unfold PairCrossReadArgs
  refine ⟨hSc, hD, memPremises_of_execInvW hB hI hM, hW, hAl, hCross, hNoHalves,
    bigEndian_false_of_execInvW hB hI _ (notNV2 hTy), ?_, fun low t hpost => (readPost_false hF hpost).elim⟩
  intro alt halt pa a g p hok
  obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (accessOf_fetch _ hTy)
    hHW hq1 alt halt pa a g p hok
  exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩

public section

/-- **Gap 4 (`memReadArgs`), any VA range**: `MemReadPremise` at every read the read clause admits. -/
theorem memReadPremise_of_readQ_any {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (hQ : ReadQ u n acc) :
    MemReadPremise u va n acc := by
  by_cases hNS : NoVaRangeStraddle va n
  · exact memReadPremise_of_readQ hB hM hI hQ hNS
  obtain ⟨c, hSc⟩ := readQ_scope hB hI hQ va
  obtain ⟨hn1, hn16⟩ := width_bounds hQ.1
  have hCr : ¬ inQuantity16 va n := fun hIn => hNS (noStraddle_of_inQuantity hIn hn1 hn16)
  have hF := faults_of hI hSc hn16 hNS
  cases hEx : acc.exclusive
  · obtain ⟨hW, hTy, hWr, hRd, hAt, hRcw, -⟩ := hQ
    have hD : Mem.Store.DataLoadAcc acc := ⟨hTy, hWr, hRd, hEx, hAt, hRcw⟩
    cases hH : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8)
    · unfold MemReadPremise
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hSc, hF, hH, hD, memPremises_of_execInvW hB hI hM,
        hW, hCr⟩)))))
    · simp only [Bool.and_eq_true, beq_iff_eq] at hH
      obtain ⟨⟨hAsB, rfl⟩, hAl8⟩ := hH
      have hAs : acc.acctype = .AccessType_ASIMD := by
        revert hAsB; cases acc.acctype <;> intro h <;> first | rfl | exact absurd h (by decide)
      unfold MemReadPremise
      cases hOrd : (acc.acqsc || acc.acqpc || acc.relsc)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c,
          simdReadArgs_straddle hB hM hI hSc hF hD hAs hAl8 (fun h => by rw [hOrd] at h; cases h)⟩))))
      · cases h16 : IsAligned__1 va 16
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c,
            simdMidReadArgs_straddle hB hM hI hSc hF hD hAs hAl8 hOrd h16⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c,
            simdReadArgs_straddle hB hM hI hSc hF hD hAs hAl8 (fun _ => h16)⟩))))
  · exact memReadPremise_exclusive hB hM hI hQ hEx

/-- **`MemReadPPremise` for every `.readP` call** (plan items 3.6 / 3.7, decisions 210 / 224): a single read takes the
single-read premise (disjunct 6); an ordered pair read outside the AdvSIMD halves takes the ordered pair disjuncts (7,
8, or the half-aligned crossing disjunct 4); every other access is `memReadPPremise_of_readPQ`, or the straddle
disjuncts. -/
theorem memReadPPremise_of_readPQ_any {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool} (hQ : ReadPQ u n acc pair) :
    MemReadPPremise u va n acc pair := by
  by_cases hOff : OrderedOffHalvesP va n acc pair
  · have hQ' := hQ
    obtain ⟨hW, hPW, hD, -⟩ := hQ'
    have hTy := hD.data
    unfold MemReadPPremise
    cases pair
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hW,
        memReadPremise_of_readQ_any hB hM hI (readQ_of_readPQ hQ hD.plain.1)⟩)))))
    obtain ⟨hOrd, hNot⟩ := hOff
    have hH : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      cases h : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hAsB, hn⟩, h8⟩ := h
        have hAs : acc.acctype = .AccessType_ASIMD := by
          revert hAsB; cases acc.acctype <;> intro h <;> first | rfl | exact absurd h (by decide)
        exact absurd ⟨hAs, hn, h8, by simpa only [ite_true] using h8⟩ hNot
    obtain ⟨c, hSc⟩ := readPQ_scope hB hI hQ va
    have hMem := memPremises_of_execInvW hB hI hM
    have hLit := bigEndian_false_of_execInvW hB hI _ (notNV2 hTy)
    have hMisOf : isAligned va (n / 2) = false →
        IsAligned__1 va (if true then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false := by
      intro hAl
      simp only [ite_true]
      rcases hPW rfl with rfl | rfl
      · exact (readAlignment_eq va (n := 4) (by simp)).trans hAl
      · exact (readAlignment_eq va (n := 8) (by simp)).trans hAl
    by_cases hNS : NoVaRangeStraddle va n
    · by_cases hIn : inQuantity16 va n
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c, hSc, hH, hD, hOrd, hW, hMem, hLit,
          fun h => absurd hIn h, fun _ alt halt pa a g p hok => ?_, fun h => absurd hIn h,
          fun h => absurd hIn h⟩))))))
        obtain ⟨hmm, hlt, hsome⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (accessOf_fetch _ hTy) hW hIn
          alt halt pa a g p hok
        exact ⟨hmm, hlt, fun i hi => Option.isSome_iff_exists.mp (hsome i hi)⟩
      · cases hAl : isAligned va (n / 2)
        · obtain ⟨hcfgsU, hcfgsX⟩ := straddle_cfgs hI hSc.cfg hNS
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c, hSc, hH, hD, hOrd, hW, hMem, hLit,
            fun _ => hMisOf hAl, fun h => absurd h hIn,
            fun _ => readQ_scopes hB hI (readQ_of_readPQ hQ hD.plain.1) hcfgsU,
            fun _ => crossBacking hB hI hTy hcfgsX hcfgsU⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c, pairCrossReadArgs_of hB hM hI hSc hD (hPW rfl) hAl hIn hH hNS⟩)))
    · obtain ⟨hn1, hn16⟩ := width_bounds hW
      have hIn : ¬ inQuantity16 va n := fun h => hNS (noStraddle_of_inQuantity h hn1 hn16)
      have hF := faults_of hI hSc hn16 hNS
      cases hAl : isAligned va (n / 2)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, c, hSc, hF, hH, hD, hMem, hOrd, hW,
          hMisOf hAl, hIn⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c,
          pairCrossReadArgs_straddle hB hM hI hSc hF hD (hPW rfl) hAl hIn hH⟩)))
  · by_cases hNS : NoVaRangeStraddle va n
    · exact memReadPPremise_of_readPQ hB hM hI hQ hNS hOff
    obtain ⟨c, hSc⟩ := readPQ_scope hB hI hQ va
    obtain ⟨hW, hPW, hD, -⟩ := hQ
    obtain ⟨hn1, hn16⟩ := width_bounds hW
    have hIn : ¬ inQuantity16 va n := fun h => hNS (noStraddle_of_inQuantity h hn1 hn16)
    have hF := faults_of hI hSc hn16 hNS
    unfold MemReadPPremise
    by_cases hH : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
    · by_cases hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = false
      · by_cases hPA : pair = true ∧ isAligned va (n / 2) = true
        · obtain ⟨rfl, hAl⟩ := hPA
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c,
            pairCrossReadArgs_straddle hB hM hI hSc hF hD (hPW rfl) hAl hIn hH⟩)))
        · have hMis : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false := by
            cases pair
            · simpa only [Bool.false_eq_true, ite_false] using misaligned_of_cross hW hIn
            · simp only [ite_true]
              have hAl : isAligned va (n / 2) = false := by
                cases h : isAligned va (n / 2)
                · rfl
                · exact absurd ⟨rfl, h⟩ hPA
              rcases hPW rfl with rfl | rfl
              · exact (readAlignment_eq va (n := 4) (by simp)).trans hAl
              · exact (readAlignment_eq va (n := 8) (by simp)).trans hAl
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hSc, hF, hH, hD, memPremises_of_execInvW hB hI hM, hOrd,
            width_of_cross hW hIn, hMis, hIn⟩))))
      · rw [Bool.not_eq_false] at hOrd
        exact absurd ⟨hOrd, fun ⟨hAs, hn, h8, _⟩ => by
          rw [hAs, hn, h8] at hH; exact absurd hH (by decide)⟩ hOff
    · simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hH
      obtain ⟨⟨hAsB, rfl⟩, hAl8⟩ := hH
      have hAs : acc.acctype = .AccessType_ASIMD := by
        revert hAsB; cases acc.acctype <;> intro h <;> first | rfl | exact absurd h (by decide)
      refine Or.inr (Or.inr (Or.inl ⟨rfl, c, simdReadArgs_straddle hB hM hI hSc hF hD hAs hAl8 (fun hOrd => ?_)⟩))
      cases hA : IsAligned__1 va (if pair then 8 else 16)
      · exact absurd ⟨hOrd, fun ⟨_, _, _, h⟩ => by rw [hA] at h; exact absurd h (by decide)⟩ hOff
      · rfl

end

/-- The plain 16-byte AdvSIMD halves store of a straddling access (`MemWritePremise` disjunct 5's body). -/
private theorem writeHalves_straddle {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg} (hSc : Translate.InScope u va acc c)
    (hF : ∀ (m : Translate.PhysMem) aligned, ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (hQ : WriteQ 16 acc)
    (hEx : acc.exclusive = false) (hOrd : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (hAs : acc.acctype = .AccessType_ASIMD) (hAl8 : IsAligned__1 va 8 = true) :
    Translate.InScope u va acc c ∧ Mem.Store.StoreAcc acc ∧ Mem.Store.MemPremises u ∧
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
  obtain ⟨-, -, -, hTy, -, -, -, -, -, -, hWr, hRd, hAt, hRcw, -⟩ := hQ
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hOrd
  obtain ⟨⟨hAq, hAp⟩, hRl⟩ := hOrd
  have h8 : va.toNat % 8 = 0 := by
    have h := (readAlignment_eq va (n := 8) (by simp)).symm.trans hAl8
    unfold isAligned at h
    simpa using h
  refine ⟨hSc, ⟨hTy, hWr, hRd, ⟨hEx, hAt, hAq, hAp, hRl, hRcw⟩⟩, memPremises_of_execInvW hB hI hM, h8, hAs,
    bigEndian_false_of_execInvW hB hI _ (wNotNV2 hTy), ?_, fun low t hpost => (pairPost_false hF hpost).elim⟩
  intro alt halt pa a g p hok
  obtain ⟨hmm, hlt, -⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (wAccessOf_fetch _ hTy)
    (n := 8) (by simp) (half_inQuantity h8) alt halt pa a g p hok
  exact ⟨hmm, hlt⟩

/-- The GPR pair store aligned to its half and crossing a 16-byte quantity, straddling. -/
private theorem writePairCross_straddle {W : Footprint} {sX u : IsaWitness.Std.State}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg} (hSc : Translate.InScope u va acc c)
    (hF : ∀ (m : Translate.PhysMem) aligned, ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (hQ : WritePQ n acc true)
    (hAl : Mem.Store.isAligned va (n / 2) = true) (hCross : ¬ Mem.Store.inQuantity16 va n) :
    ∃ c : Translate.Cfg,
      Translate.InScope u va acc c ∧ Mem.Store.StoreAcc acc ∧ acc.acctype = .AccessType_GPR ∧
      Mem.Store.MemPremises u ∧ (n = 8 ∨ n = 16) ∧ Mem.Store.isAligned va (n / 2) = true ∧
      ¬ Mem.Store.inQuantity16 va n ∧ Translate.runVal (BigEndian acc.acctype) u = some false ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < Mem.Store.readHalf n, Translate.isMMIO (pa + i) = false) ∧ pa + Mem.Store.readHalf n ≤ 2 ^ 56) ∧
      (∀ low t,
        Mem.Store.StorePost u (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true) va) c.ee
          (Mem.Store.readHalf n) low t →
        Translate.InScope t (BitVec.addInt va (Mem.Store.readHalf n)) acc c ∧
          ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc true)
            (BitVec.addInt va (Mem.Store.readHalf n))).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
              (∀ i < Mem.Store.readHalf n, Translate.isMMIO (pa + i) = false) ∧
                pa + Mem.Store.readHalf n ≤ 2 ^ 56) := by
  obtain ⟨hG, hSt, hW⟩ := writePQ_pair hQ
  have hh := readHalf_of hW
  have hHW : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨ readHalf n = 16 := by
    rw [hh]; omega
  have hHal : isAligned va (readHalf n) = true := by rw [hh]; exact hAl
  have hq1 := inQuantity16_of_aligned hHW hHal
  refine ⟨c, hSc, hSt, hG, memPremises_of_execInvW hB hI hM, hW, hAl, hCross,
    bigEndian_false_of_execInvW hB hI _ (wNotNV2 (Or.inl hG)), ?_,
    fun low t hpost => (storePost_false hF hpost).elim⟩
  intro alt halt pa a g p hok
  obtain ⟨hmm, hlt, -⟩ := quantityBacked_of_execInvW hB hI hSc.cfg (wAccessOf_fetch _ (Or.inl hG))
    hHW hq1 alt halt pa a g p hok
  exact ⟨hmm, hlt⟩

public section

/-- **Gap 5 (`.write`), any VA range**: `MemWritePremise` at every store the `.write` clause admits. -/
theorem memWritePremise_of_writeQ_any {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} (v : BitVec (n * 8)) (hQ : WriteQ n acc) :
    MemWritePremise u va n acc v := by
  by_cases hNS : NoVaRangeStraddle va n
  · exact memWritePremise_of_writeQ hW ha64 hB hM hI v hQ hNS
  have hOrdG : (acc.acqsc || acc.acqpc || acc.relsc) = true → acc.acctype = .AccessType_GPR := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hQ; exact h
  obtain ⟨c, hSc⟩ := writeQ_scope hB hI hQ va
  obtain ⟨hn1, hn16⟩ := width_bounds hQ.1
  have hCr : ¬ inQuantity16 va n := fun hIn => hNS (noStraddle_of_inQuantity hIn hn1 hn16)
  have hF := faults_of hI hSc hn16 hNS
  cases hEx : acc.exclusive
  · cases hH : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8)
    · unfold MemWritePremise
      obtain ⟨hWd, -, -, hTy, -, -, -, -, -, -, hWr, hRd, hAt, hRcw, -⟩ := hQ
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hSc, hF, hTy, hH, hEx, hAt, hRcw, hWr, hRd,
        memPremises_of_execInvW hB hI hM, hWd, bigEndian_false_of_execInvW hB hI _ (wNotNV2 hTy), hCr⟩))))
    · simp only [Bool.and_eq_true, beq_iff_eq] at hH
      obtain ⟨⟨hAsB, rfl⟩, hAl8⟩ := hH
      have hAs : acc.acctype = .AccessType_ASIMD := by
        revert hAsB; cases acc.acctype <;> intro h <;> first | rfl | exact absurd h (by decide)
      unfold MemWritePremise
      cases hOrd : (acc.acqsc || acc.acqpc || acc.relsc)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c,
          writeHalves_straddle hB hM hI hSc hF hQ hEx hOrd hAs hAl8⟩))))
      · exact absurd ((hOrdG hOrd).symm.trans hAs) (fun h => by cases h)
  · exact memWritePremise_exclusive hB hM hI v hQ hEx

/-- **Gap 5 (`.writeP`), any VA range**: `MemWritePPremise` at every store the `.writeP` clause admits. -/
theorem memWritePPremise_of_writePQ_any {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool} (v : BitVec (n * 8))
    (hQ : WritePQ n acc pair) :
    MemWritePPremise u va n acc pair v := by
  by_cases hNS : NoVaRangeStraddle va n
  · exact memWritePPremise_of_writePQ hW ha64 hB hM hI v hQ hNS
  have hp : pair = true := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hQ; exact h
  subst hp
  obtain ⟨c, hSc⟩ := writePQ_scope hB hI hQ va
  obtain ⟨hG, hSt, hW8⟩ := writePQ_pair hQ
  have hn16 : n ≤ 16 := by rcases hW8 with rfl | rfl <;> omega
  have hn1 : 1 ≤ n := by rcases hW8 with rfl | rfl <;> omega
  have hIn : ¬ inQuantity16 va n := fun h => hNS (noStraddle_of_inQuantity h hn1 hn16)
  have hF := faults_of hI hSc hn16 hNS
  cases hAl : Mem.Store.isAligned va (n / 2)
  · unfold MemWritePPremise
    have hNoHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [hG]; rfl
    have hMis : IsAligned__1 va (if true then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false := by
      rcases hW8 with rfl | rfl
      · exact isAligned1_false va 4 (by decide) hAl
      · exact isAligned1_false va 8 (by decide) hAl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, c, hSc, hF, hSt, memPremises_of_execInvW hB hI hM, hNoHalves,
      by omega, hMis, hIn, bigEndian_false_of_execInvW hB hI _ (wNotNV2 (Or.inl hG))⟩))))
  · unfold MemWritePPremise
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, writePairCross_straddle hB hM hI hSc hF hQ hAl hIn⟩)))

end

end IsaWitness.Std.Cycle.Proof
