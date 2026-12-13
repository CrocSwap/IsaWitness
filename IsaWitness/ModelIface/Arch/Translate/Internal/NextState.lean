module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Arith
public import IsaWitness.ModelIface.Arch.Translate.Internal.Decode

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

theorem pas_beq {p q : PASpace} (h : (p == q) = true) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

/-- Table step of the walk state (64-bit descriptors, no DS): next level, the spec's next-table
address, nG and
memory attributes kept, and the table permissions applied unless HPD (or PIE) is set. Other fields
come from oracle
draws and are not stated. -/
theorem nextWalkStateTable_runs (c : Cfg) (cur : TTWState) (mro : Bool) (regime : Regime) (wp :
    S1TTWParams)
    (d : BitVec 64) (s0 s : State) (hs : s.regs = s0.regs) (hd128 : wp.d128 = 0#1) (hds : wp.ds =
        0#1)
    (htg : wp.tgx = c.tgx) (v56 : Bool) (h56 : RegsVal (Have56BitPAExt ()) s0 v56)
    (h52 : RegsVal (Have52BitPAExt ()) s0 c.lpa) (Qp : Permissions → Prop)
    (hap : RegsRuns (AArch64_S1ApplyTablePerms cur.permissions d regime wp) s0 Qp)
    {P : TTWState → State → Prop}
    (hP : ∀ ns t, Frame s t → ns.level = cur.level + 1 → ns.baseaddress.address.toNat = c.nextTable
        d.toNat →
      ns.nG = cur.nG → ns.memattrs = cur.memattrs →
      (if (wp.hpd == 0#1 && wp.pie == 0#1) = true then Qp ns.permissions else
          ns.permissions = cur.permissions) →
      (cur.baseaddress.paspace ≠ PASpace.PAS_Secure → ns.baseaddress.paspace =
          cur.baseaddress.paspace) →
      ns.disch = 0#1 → P ns t) :
    Runs (AArch64_S1NextWalkStateTable cur mro regime wp d) s P := by
  have e01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
  unfold AArch64_S1NextWalkStateTable
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t1 h1 =>
      Runs.quiet (by quiet_tac) fun _ => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t2 h2 =>
      Runs.quiet (by quiet_tac) fun ns0 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t3 h3 =>
      Runs.quiet (by quiet_tac) fun tb0 => ?_))
  have hs3 : t3.regs = s0.regs := by rw [h3.1, h2.1, h1.1, hs]
  rw [hd128, hds, htg]
  refine Runs.bind (nextTableBase_runs c d s0 t3 hs3 v56 h56 h52 fun nb hnb => ?_)
  simp only [e01, Bool.false_eq_true, ite_false]
  refine Runs.bind (Runs.ite (fun _ =>
      Runs.bind (Runs.bind (Runs.assert rfl (Runs.pure (Runs.pure ?_)))))
    (fun _ => Runs.pure ?_))
  all_goals refine Runs.bind (Runs.pure ?_)
  all_goals refine Runs.bind (Runs.ite (fun _ => Runs.bind (Runs.regsRuns hap (by rw [hs3])
    fun ap ta ga hq => Runs.pure ?_)) (fun _ => Runs.pure ?_))
  all_goals refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t4 h4 =>
              Runs.quiet (by quiet_tac) fun _ => ?_))
  all_goals first
    | refine Runs.bind (Runs.ite (fun _ => Runs.bind (Runs.assert rfl (Runs.pure ?_))) (fun _ =>
        Runs.pure ?_))
    | refine Runs.bind (Runs.pure ?_)
  all_goals refine Runs.bind (Runs.pure ?_)
  all_goals refine Runs.pure (hP _ _ (by first | exact h1.trans (h2.trans (h3.trans h4)) |
    exact h1.trans (h2.trans (h3.trans (ga.trans h4)))) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals (split <;> first | rfl | assumption | (split <;> assumption) | (split <;> rfl)
                             | (intro hne; exfalso; exact hne (pas_beq ‹_›)) | simp_all)

/-- `AttrIndx` with a zero top bit selects one of the eight `MAIR` bytes. -/
theorem attrIdx_lt8 (x : BitVec 3) : (BitVec.append (0#1 : BitVec 1) x).toNat < 8 := by
    revert x; decide

/-- Leaf step of the walk state (64-bit descriptors, no DS / AIE / PnCH, non-secure walk,
EL0-capable regime): level
kept, output base from `LeafBase`, attributes from the MAIR entry the descriptor selects, output
permissions,
contiguous bit, nG = bit 11, guarded page = bit 50. -/
theorem nextWalkStateLeaf_runs (cur : TTWState) (mro : Bool) (regime : Regime) (ss : SecurityState)
    (wp : S1TTWParams) (d : BitVec 64) (s0 s : State) (hs : s.regs = s0.regs) (hd128 : wp.d128 =
        0#1)
    (hds : wp.ds = 0#1) (haie : wp.aie = 0#1) (hpnch : wp.pnch = 0#1) (hdisch : cur.disch = 0#1)
    (hpas : cur.baseaddress.paspace = PASpace.PAS_NonSecure) (hunp : HasUnprivileged regime = true)
    (hss : ss = SecurityState.SS_NonSecure)
    (lb : BitVec 56) (hlb : RegsVal (AArch64_LeafBase d 0#1 0#1 wp.tgx cur.level) s0 lb)
    (mairF : Int → BitVec 8) (hmair : ∀ i, 0 ≤ i → i < 8 → RegsVal (AArch64_MAIRAttr i wp.mair2
        wp.mair) s0 (mairF i))
    (MA : BitVec 8 → BitVec 2 → MemoryAttributes → Prop)
    (hdec : ∀ i : Int, 0 ≤ i → i < 8 → ∀ sh, RegsRuns (S1DecodeMemAttrs (mairF i) sh true wp) s0 (MA
        (mairF i) sh))
    (Qo : Permissions → Prop) (hop : RegsRuns (AArch64_S1ApplyOutputPerms cur.permissions d regime
        wp) s0 Qo)
    (cb : BitVec 1) (hcb : RegsVal (AArch64_ContiguousBit wp.tgx 0#1 cur.level d) s0 cb)
    {P : TTWState → State → Prop}
    (hP : ∀ ns t, Frame s t → ns.level = cur.level → ns.baseaddress.address = lb →
      ns.baseaddress.paspace = PASpace.PAS_NonSecure →
      MA (mairF ((BitVec.append (0#1 : BitVec 1) (Sail.BitVec.extractLsb d 4 2)).toNat : Int))
        (Sail.BitVec.extractLsb d 9 8) ns.memattrs →
      Qo ns.permissions → ns.contiguous = cb → ns.nG = BitVec.ofBool (d.getLsbD 11) →
      ns.guardedpage = BitVec.ofBool (d.getLsbD 50) → P ns t) :
    Runs (AArch64_S1NextWalkStateLeaf cur mro regime ss wp d) s P := by
  have e01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
  unfold AArch64_S1NextWalkStateLeaf
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t1 h1 =>
      Runs.quiet (by quiet_tac) fun ns0 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t2 h2 =>
      Runs.quiet (by quiet_tac) fun ba0 => ?_))
  have hs2 : t2.regs = s0.regs := by rw [h2.1, h1.1, hs]
  rw [hd128, hds] at *
  refine Runs.bind (Runs.regsVal hlb hs2 ?_)
  simp only [e01, hpas, hds, haie, hpnch, hdisch, hunp, hss, Bool.false_eq_true, ite_false,
    show (PASpace.PAS_NonSecure == PASpace.PAS_Secure) = false from rfl,
    show (PASpace.PAS_NonSecure == PASpace.PAS_Root) = false from rfl,
    show (PASpace.PAS_NonSecure == PASpace.PAS_Realm) = false from rfl, Bool.false_and,
        Bool.false_or,
    Bool.or_false, Bool.not_true, show (SecurityState.SS_NonSecure == SecurityState.SS_Secure) =
        false from rfl]
  refine Runs.bind (Runs.pure ?_)
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t3 h3 =>
      Runs.quiet (by quiet_tac) fun _ => ?_))
  refine Runs.bind (Runs.bind (Runs.assert rfl (Runs.pure ?_)))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t4 h4 =>
      Runs.quiet (by quiet_tac) fun _ => ?_))
  refine Runs.bind (Runs.bind (Runs.assert rfl (Runs.pure ?_)))
  have hs4 : t4.regs = s0.regs := by rw [h4.1, h3.1, hs2]
  refine Runs.bind (Runs.regsVal (hmair _ (by omega) (by
    have := attrIdx_lt8 (Sail.BitVec.extractLsb d 4 2); exact_mod_cast this)) hs4 ?_)
  refine Runs.bind (Runs.regsRuns (hdec _ (by omega) (by
    have := attrIdx_lt8 (Sail.BitVec.extractLsb d 4 2); exact_mod_cast this) _) hs4 fun ma ta ga
        hma => ?_)
  have hsa : ta.regs = s0.regs := by rw [ga.1, hs4]
  refine Runs.bind (Runs.regsRuns hop hsa fun op tb gb hqo => ?_)
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t5 h5 =>
      Runs.quiet (by quiet_tac) fun _ => ?_))
  have hs5 : t5.regs = s0.regs := by rw [h5.1, gb.1, hsa]
  refine Runs.bind (Runs.pure ?_)
  refine Runs.bind (Runs.bind (Runs.assert rfl (Runs.bind (Runs.regsVal hcb hs5 (Runs.pure ?_)))))
  refine Runs.bind (Runs.bind (Runs.assert rfl (Runs.pure ?_)))
  refine Runs.bind (Runs.assert rfl (Runs.pure (hP _ _ (h1.trans (h2.trans (h3.trans (h4.trans
      (ga.trans (gb.trans
    h5)))))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)))
  all_goals (try split) <;> (try simp only [bit_access d 11 (by omega), bit_access d 50 (by omega)])
  all_goals first | rfl | assumption
end IsaWitness.Std.Translate.Proof
