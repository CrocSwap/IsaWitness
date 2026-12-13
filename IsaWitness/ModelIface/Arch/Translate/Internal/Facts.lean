module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.Facts
import IsaWitness.ModelIface.Arch.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Translate.Internal.WpProj

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

theorem cfgAt_facts {s : State} {va : BitVec 64} {c : Cfg} (h : cfgAt s va = some c) :
    ∃ wp, CfgFacts s va c wp := by
  unfold cfgAt at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, need, Option.pure_def] at h
  simp only [Option.ite_none_right_eq_some, exists_and_left, and_true, true_and] at h
  split at h <;> rename_i hb55 <;>
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, exists_and_left, and_true,
        true_and,
      Option.some.injEq] at h <;>
    obtain ⟨r, hr, hv1, _, s1, hs1, rfl, _, e2, he2, hel2, htlb, _, _, rme, hrme, hnrme, _, wp, hwp,
        hz, _, tg, htg,
      b, hb, rfl, _, p0, hp0, p1, hp1, hpoe, _, mn, hmn, mx, hmx, htx, hmair, _, _, ep, hep, tt,
          htt, lp, hlp, pm, hpm,
      oa, hoa, dc, hdc, ic, hic, cf, hcf, nt, hnt, rfl⟩ := h <;>
    obtain ⟨h0, h1⟩ : p0 = false ∧ p1 = false := (by simpa using hpoe)
  all_goals
    subst h0 h1
    have hrme' : rme = false := by simpa using hnrme
    subst hrme'
    exact ⟨wp, hr, hv1, hs1, ⟨e2, he2, hel2⟩, by simpa using htlb, hrme, hwp, hz,
      ⟨tg, by unfold tgDecode; simp only [hb55, ite_true, ite_false, Bool.false_eq_true]; exact htg,
          hb⟩,
      ⟨hp0, hp1⟩, ⟨mn, mx, hmn, hmx, (of_decide_eq_true htx).1, (of_decide_eq_true htx).2⟩, hmair,
      ⟨ep, hep, rfl⟩, ⟨tt, htt, rfl⟩, hlp, ⟨pm, hpm, rfl⟩, ⟨oa, hoa, rfl⟩, hdc, hic, hcf, hnt,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end IsaWitness.Std.Translate.Proof
