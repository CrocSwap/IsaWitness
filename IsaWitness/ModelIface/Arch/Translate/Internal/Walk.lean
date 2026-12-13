module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.Walk
import IsaWitness.ModelIface.Arch.Translate.Defs.Walk
public import IsaWitness.ModelIface.Arch.Translate.Internal.Loop1
public import IsaWitness.ModelIface.Arch.Translate.Internal.Pre

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Loop.WalkLoopBodies

theorem loop1_cond (x : L1) {s : State} {P : Bool → State → Prop} {Pth : _ → State → Prop}
    (h : P (x.2.2.2.1 == .DescriptorType_Leaf) s) : RunsE (s1_loop1_condition 64 x) s P Pth := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := x
  exact RunsE.pure h

theorem loop1_step (c : Cfg) (wp : S1TTWParams) (regime : Regime) (accdesc : AccessDescriptor) (va :
    BitVec 64)
    (ws0 : TTWState) (s0 : State) (env : WalkEnv c wp regime s0) (hss : accdesc.ss =
        SecurityState.SS_NonSecure)
    (PR : Permissions → TablePerms → Prop) (hPR : ∀ p t (d : BitVec 64) p', PR p t → env.TP p d p' →
        PR p' (t.add d.toNat))
    (Pok : L1 → State → Prop) (Pth : FaultRecord × AddressDescriptor × TTWState × BitVec 64 → State
        → Prop)
    (k : Nat) (ih : ∀ j, k = j + 1 → Loop1Spec c wp regime accdesc va ws0 s0 env PR Pok Pth j) :
    Loop1Spec c wp regime accdesc va ws0 s0 env PR Pok Pth k := by
  intro N hkN L base t s al fa d0 dt f0 b mro skl ad ws hs hL3 hkL hSt hL hbase hpas hdisch hfa hoor
      hf0 hPRw hmem
    hErr hOk
  have ha0 : c.oaOutOfRange (c.descAddr L base va) = false := hfa ▸ hoor
  have hw : ∀ (P : List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms) → Prop),
      P (walkPre c (memOf s) va (k + 1) L base t) ↔ P (c.descAddr L base va ::
        (if !(readDesc (memOf s) c.ee (c.descAddr L base va)).toNat.testBit 0 then
          (([] : List Nat), (Except.error (FaultKind.translation, L) : Except (FaultKind × Nat) _))
        else if (readDesc (memOf s) c.ee (c.descAddr L base va)).toNat.testBit 1 && L != 3 then
          walkPre c (memOf s) va k (L + 1) (c.nextTable (readDesc (memOf s) c.ee (c.descAddr L base
              va)).toNat)
            (if c.hpd then t else t.add (readDesc (memOf s) c.ee (c.descAddr L base va)).toNat)
        else if (readDesc (memOf s) c.ee (c.descAddr L base va)).toNat.testBit 1 || c.blockOK L then
          ([], .ok (L, c.descAddr L base va, readDesc (memOf s) c.ee (c.descAddr L base va), t))
        else ([], .error (.translation, L))).1,
        (if !(readDesc (memOf s) c.ee (c.descAddr L base va)).toNat.testBit 0 then
          (([] : List Nat), (Except.error (FaultKind.translation, L) : Except (FaultKind × Nat) _))
        else if (readDesc (memOf s) c.ee (c.descAddr L base va)).toNat.testBit 1 && L != 3 then
          walkPre c (memOf s) va k (L + 1) (c.nextTable (readDesc (memOf s) c.ee (c.descAddr L base
              va)).toNat)
            (if c.hpd then t else t.add (readDesc (memOf s) c.ee (c.descAddr L base va)).toNat)
        else if (readDesc (memOf s) c.ee (c.descAddr L base va)).toNat.testBit 1 || c.blockOK L then
          ([], .ok (L, c.descAddr L base va, readDesc (memOf s) c.ee (c.descAddr L base va), t))
        else ([], .error (.translation, L))).2) := by
    intro P; simp only [walkPre, ha0, Bool.false_eq_true, ite_false]
  have hm0 : DescPresent s fa.address.toNat :=
    hmem _ ((hw (fun r => fa.address.toNat ∈ r.1)).2 (by rw [hfa]; exact List.mem_cons_self))
  have hfl : ws.level = (L : Int) := hL
  refine RunsE.untilStep N (loop1_body_runs c wp regime accdesc va ws0 s0 s env hs al fa d0 dt f0 b
      mro skl ad ws L
    hL hL3 hpas hdisch hss hf0 hm0 (fun t1 ev hev F1 => ?_))
  simp only [hfa]
  rw [hfa] at hev
  generalize hD : readDesc (memOf s) c.ee (c.descAddr L base va) = D at hw ⊢
  have hR1 : ReadsLog [c.descAddr L base va] [ev] := ⟨hev, trivial⟩
  refine ⟨?_, ?_, ?_⟩
  · -- invalid descriptor
    intro hc e t' ht he
    have hs' : (walkPre c (memOf s) va (k + 1) L base t) = ([c.descAddr L base va], .error
        (.translation, L)) := by
      rw [hw (fun r => r = _)]
      rcases hc with h0 | ⟨h1, hb⟩
      · simp only [BitVec.testBit_toNat, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ite_true, ite_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false,
          Bool.true_or, bne_self_eq_false, h0]
      · simp only [BitVec.testBit_toNat, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ite_true, ite_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false,
          Bool.true_or, bne_self_eq_false, h1, hb]
        cases h0' : D.getLsbD 0 <;> simp only [BitVec.testBit_toNat, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ite_true, ite_false, Bool.false_and, Bool.true_and, Bool.false_or,
            Bool.or_false, Bool.true_or, bne_self_eq_false]
    refine hErr .translation L (by rw [hs']) e t' [ev] (by
        have h := F1.trans ht.ev; rwa [List.append_nil] at h)
      (by rw [hs']; exact hR1) ?_
    rw [he, ← hfl]; rfl
  · -- table descriptor
    intro h0 h1 h3 ns a t2 ht hlev hba hng hma hpe hpa hdi haddr
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have hne : (L + 1 == c.startLevel) = false := by simp only [beq_eq_false_iff_ne]; omega
    have hb3 : (L != 3) = true := by simp only [bne_iff_ne]; exact h3
    let t' := if c.hpd then t else t.add D.toNat
    have hs' : walkPre c (memOf s) va (j + 1 + 1) L base t = (c.descAddr L base va ::
        (walkPre c (memOf s) va (j + 1) (L + 1) (c.nextTable D.toNat) t').1,
        (walkPre c (memOf s) va (j + 1) (L + 1) (c.nextTable D.toNat) t').2) := by
      rw [hw (fun r => r = _)]
      simp only [BitVec.testBit_toNat, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
          ite_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false, Bool.true_or,
          bne_self_eq_false, h0, h1, hb3]
      rfl
    have hA : c.descAddr (L + 1) (c.nextTable D.toNat) va = a.address.toNat := by
      rw [haddr, hba]; simp only [Cfg.descAddr, hne, Bool.false_eq_true, ite_false]
    have F2 : FrameEv s t2 [ev] := by have h := F1.trans ht.ev; rwa [List.append_nil] at h
    have hm2 : memOf t2 = memOf s := by unfold memOf; rw [F2.2.1]
    refine ⟨fun hoor2 e t'' ht2 he => ?_, fun hoor2 => ?_⟩
    · have hsub : walkPre c (memOf s) va (j + 1) (L + 1) (c.nextTable D.toNat) t' =
          ([], .error (.addressSize, L)) := by
        simp only [walkPre, hA, hoor2, ite_true, hne, Bool.false_eq_true, ite_false,
            Nat.add_sub_cancel]
      refine hErr .addressSize L (by rw [hs', hsub]) e t'' [ev] (by
          have h := F2.trans ht2.ev; rwa [List.append_nil] at h)
        (by rw [hs', hsub]; exact hR1) ?_
      rw [he, ← hfl]; rfl
    · refine loop1_cond _ ?_
      simp only [show (DescriptorType.DescriptorType_Table == DescriptorType.DescriptorType_Leaf) =
          false from rfl,
        Bool.false_eq_true, ite_false]
      have hPR' : PR ns.permissions t' := by
        show PR _ (if c.hpd = true then t else t.add D.toNat)
        revert hpe; cases c.hpd <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> intro
            hpe
        · exact hPR _ _ _ _ hPRw hpe
        · rw [hpe]; exact hPRw
      refine ih j rfl N' (by omega) (L + 1) (c.nextTable D.toNat) t' t2 al a D .DescriptorType_Table
          _ b mro 0#2 _ ns
        (by rw [F2.1, hs]) (by omega) (by omega) (by omega) hlev hba hpa hdi hA.symm hoor2 hf0 hPR'
            ?_ ?_ ?_
      · intro x hx
        have hx' : x ∈ (walkPre c (memOf s) va (j + 1 + 1) L base t).1 := by
          rw [hs']; exact List.mem_cons_of_mem _ (hm2 ▸ hx)
        have := hmem x hx'
        unfold DescPresent at this ⊢; rw [F2.2.1]; exact this
      · intro kd l hr e t'' evs ht2 hrl he
        rw [hm2] at hr hrl
        refine hErr kd l (by rw [hs']; exact hr) e t'' (ev :: evs) (F2.trans ht2) (by
            rw [hs']; exact ⟨hev, hrl⟩) ?_
        rw [he]
      · intro lvl a' d tp hr t'' evs ht2 hrl al' fa' b' mro' skl' wa ns' hfa' hwa hls hp
        rw [hm2] at hr hrl
        exact hOk lvl a' d tp (by rw [hs']; exact hr) t'' (ev :: evs) (F2.trans ht2) (by
            rw [hs']; exact ⟨hev, hrl⟩)
          al' fa' b' mro' skl' wa ns' hfa' hwa hls hp
  · -- leaf (page or block)
    intro h0 hc ns t' ht hlev hba hpa hma hpe hco hng hgp
    have hs' : (walkPre c (memOf s) va (k + 1) L base t) = ([c.descAddr L base va], .ok (L,
        c.descAddr L base va, D, t)) := by
      rw [hw (fun r => r = _)]
      rcases hc with ⟨h1, h3⟩ | ⟨h1, hb⟩
      · subst h3; simp only [BitVec.testBit_toNat, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ite_true, ite_false, Bool.false_and, Bool.true_and, Bool.false_or,
          Bool.or_false, Bool.true_or, bne_self_eq_false, h0, h1]
      · simp only [BitVec.testBit_toNat, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ite_true, ite_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false,
          Bool.true_or, bne_self_eq_false, h0, h1, hb]
    refine loop1_cond _ ?_
    simp only [show (DescriptorType.DescriptorType_Leaf == DescriptorType.DescriptorType_Leaf) =
        true from rfl, ite_true]
    have H := hOk L _ D t (by rw [hs']) t' [ev] (by
        have h := F1.trans ht.ev; rwa [List.append_nil] at h)
      (by rw [hs']; exact hR1) al fa b mro skl { ad with paddress := fa } ns hfa rfl
      ⟨hlev, hba, hpa, hma, hco, hng, hgp, hc.elim (fun h => .inl h.2) (fun h => .inr h.2)⟩
          ⟨ws.permissions, hPRw, hpe⟩
    rw [← hfl] at H
    exact H

theorem loop1_runs (c : Cfg) (wp : S1TTWParams) (regime : Regime) (accdesc : AccessDescriptor) (va :
    BitVec 64)
    (ws0 : TTWState) (s0 : State) (env : WalkEnv c wp regime s0) (hss : accdesc.ss =
        SecurityState.SS_NonSecure)
    (PR : Permissions → TablePerms → Prop) (hPR : ∀ p t (d : BitVec 64) p', PR p t → env.TP p d p' →
        PR p' (t.add d.toNat))
    (Pok : L1 → State → Prop) (Pth : FaultRecord × AddressDescriptor × TTWState × BitVec 64 → State
        → Prop)
    (k : Nat) : Loop1Spec c wp regime accdesc va ws0 s0 env PR Pok Pth k := by
  induction k with
  | zero => exact loop1_step c wp regime accdesc va ws0 s0 env hss PR hPR Pok Pth 0 fun j h =>
              absurd h (by omega)
  | succ j ih => exact loop1_step c wp regime accdesc va ws0 s0 env hss PR hPR Pok Pth (j + 1) fun
                   j' h => by cases h; exact ih
end IsaWitness.Std.Translate.Proof
