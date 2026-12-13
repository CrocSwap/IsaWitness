module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.TabPerms
public import IsaWitness.ModelIface.Arch.Translate.Defs.TabPerms
public import IsaWitness.ModelIface.Arch.Translate.Internal.Frames

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

set_option maxRecDepth 100000

theorem tp_ok {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams} (H : L4Hyp s s0 va c
    wp0 w)
    (p : Permissions) (d : BitVec 64) :
    RegsRuns (AArch64_S1ApplyTablePerms p d c.regime w) s0 (tpRel p d) := by
  intro t ht
  have hd := H.d128
  have hv1 := H.facts.v1
  obtain ⟨e2, he2, hne⟩ := H.facts.el2
  have hEL2 := EvalTo.ofDetH (el2Enabled_det s0) he2 H.regs
  revert hv1 hne
  generalize c.regime = r
  intro hv1 hne
  unfold AArch64_S1ApplyTablePerms
  refine Runs.bind (Runs.frameOk (by frame2_tac) fun _ t1 g1 => ?_)
  refine Runs.bind (Runs.frameOk (by frame2_tac) fun _ t2 g2 => ?_)
  refine Runs.bind (Runs.frameOk (by frame2_tac) fun _ t3 g3 => ?_)
  refine Runs.bind (Runs.frameOk (by frame2_tac) fun _ t4 g4 => ?_)
  have G : Frame t t4 := g1.trans (g2.trans (g3.trans g4))
  have h4 : t4.regs = s0.regs := by rw [G.1, ht]
  cases r <;> simp only [isV1Regime, Bool.false_eq_true] at hv1
  · -- EL20
    simp only [show (Regime.Regime_EL20 == Regime.Regime_EL10) = false from rfl, Bool.false_eq_true,
        ite_false,
      pure_bind, Bool.false_and, HasUnprivileged, show (Regime.Regime_EL20 == Regime.Regime_EL20) =
          true from rfl,
      Bool.true_or, ite_true, hd, show ((0#1 : BitVec 1) == 1#1) = false from rfl]
    exact ⟨_, _, rfl, G, rfl, rfl, rfl⟩
  · -- EL10: EL2 is disabled
    simp only [isEL10, Bool.true_and, Bool.not_eq_true'] at hne
    subst hne
    simp only [show (Regime.Regime_EL10 == Regime.Regime_EL10) = true from rfl, ite_true]
    obtain ⟨u, hx, gu⟩ := hEL2 t4 h4
    refine Runs.bind (Runs.bind ⟨false, u, hx, ?_⟩)
    simp only [pure_bind, Bool.false_and, Bool.false_eq_true, ite_false, HasUnprivileged,
      show (Regime.Regime_EL10 == Regime.Regime_EL20) = false from rfl,
      show (Regime.Regime_EL10 == Regime.Regime_EL30) = false from rfl,
      show (Regime.Regime_EL10 == Regime.Regime_EL10) = true from rfl, Bool.or_true, Bool.false_or,
          ite_true, hd,
      show ((0#1 : BitVec 1) == 1#1) = false from rfl]
    exact ⟨_, _, rfl, _, _, rfl, G.trans gu, rfl, rfl, rfl⟩

theorem access_eq (d : BitVec 64) (i : Nat) : BitVec.access d i = BitVec.ofBool (d.getLsbD i) := by
  unfold BitVec.access; congr 1
  by_cases h : i < 64
  · first | grind | simp [getElem!_pos, h, BitVec.getLsbD_eq_getElem]
  · simp only [getElem!_neg, h, not_false_eq_true]
    exact (BitVec.getLsbD_of_ge d i (by omega)).symm

theorem or_bit_beq (u : BitVec 1) (b : Bool) :
    ((u ||| BitVec.setWidth 1 (BitVec.join1 [BitVec.ofBool b])) == 1#1) = ((u == 1#1) || b) := by
  revert u; cases b <;> decide

theorem extract6261 (d : BitVec 64) : (Sail.BitVec.extractLsb d 62 61).toNat = field d.toNat 62 61
    := by
  simp [Sail.BitVec.extractLsb, field, BitVec.extractLsb, BitVec.extractLsb',
      Nat.shiftRight_eq_div_pow]

theorem permRel_step (p p' : Permissions) (t : TablePerms) (d : BitVec 64) (h : permRel p t) (hp :
    tpRel p d p') :
    permRel p' (t.add d.toNat) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨e1, e2, e3⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, BitVec.toNat_or, extract6261, h1]; rfl
  · rw [e2, access_eq, or_bit_beq, h2]; simp [TablePerms.add, BitVec.testBit_toNat]
  · rw [e3, access_eq, or_bit_beq, h3]; simp [TablePerms.add, BitVec.testBit_toNat]

theorem permRel_init (p : Permissions) (h1 : p.ap_table = 0#2) (h2 : p.uxn_table = 0#1) (h3 :
    p.pxn_table = 0#1) :
    permRel p {} := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [h1, h2, h3] <;> rfl

end IsaWitness.Std.Translate.Proof
