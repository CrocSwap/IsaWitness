/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSystemAccess
public import IsaWitness.Forms.Export.TwoRun
import IsaWitness.ModelIface.Core.Export.TwoRunFacts
import IsaWitness.ModelIface.Core.Export.RealCarrier

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (State UserReady Loc Agree featureAt btiFault skipState)
open IsaWitness.ModelIface IsaWitness.Forms.System.Missing11 IsaWitness.Forms.TwoRun
open IsaWitness.Release.Export.TwoRunSystemAccess
open LdstKit Forms.AddSubShift
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
namespace IsaWitness.Release.Export.TwoRunSystemRead

private theorem same_result (t : BitVec 5) (v : BitVec 64) (r r' : Regs) :
    Agree (xFp t) (writeX64 t v r) (writeX64 t v r') := by
  intro l hl
  unfold xFp at hl
  split at hl
  · rename_i ht
    obtain rfl := List.mem_singleton.mp hl
    have hne : t.toNat ≠ 31 := by omega
    simp only [Loc.copy, writeX64, hne, ↓reduceIte]
    congr 1
    ext i hi
    by_cases h : t.toNat = i
    · subst i; simp
    · simp [Vector.getElem_set_ne, h]
  · cases hl

/-- Equal DIT bits permit a public destination. Otherwise each retained public location
must already be public and disjoint from the destination. XZR has no write footprint. -/
theorem mrs_dit_decode_pair {real : Type} [SailReal real] (er : Event → Event)
    (S T : SLab) (t : BitVec 5) (pc : Int) (s s' : State)
    (hu : UserReady Mrs.form s) (hu' : UserReady Mrs.form s')
    (hb : btiFault s = false) (hb' : btiFault s' = false)
    (hi : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false)
    (hi' : featureAt s'.regs .FEAT_TME = false ∨ (s'.regs.TSTATE.depth >b 0) = false)
    (hlow : SLow S s s')
    (hp : ∀ l ∈ T.lab.pub, (l ∈ xFp t ∧ s.regs.PSTATE.DIT = s'.regs.PSTATE.DIT) ∨
      (l ∈ S.lab.pub ∧ ∀ w ∈ xFp t, w.overlaps l = false))
    (hm : ∀ a, T.lab.pubMem a → S.lab.pubMem a)
    (hr : ∀ r, S.lab.inv r → T.lab.inv
      (writeX64 t (0#39 +++ r.PSTATE.DIT +++ 0#24) (Register.SEE.set Mrs.form.seeIndex r)))
    (hs : ∀ v : State, S.sinv v → T.sinv
      { v with regs := (writeX64 t (0#39 +++ v.regs.PSTATE.DIT +++ 0#24)
        (Register.SEE.set Mrs.form.seeIndex v.regs)) })
    (ho : SInvOccIndep T.sinv) :
    SPairAt er S T (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Mrs.encode ⟨1, 3, 4, 2, 5, t⟩) : SailM Unit)
      (__DecodeA64 (real := real) pc (Mrs.encode ⟨1, 3, 4, 2, 5, t⟩)) s s' := by
  unfold SPairAt
  rw [mrs_dit_step t pc s hu hb hi, mrs_dit_step t pc s' hu' hb' hi']
  let g := fun r : Regs => writeX64 t (0#39 +++ r.PSTATE.DIT +++ 0#24)
    (Register.SEE.set Mrs.form.seeIndex r)
  have ha : Agree T.lab.pub (g s.regs) (g s'.regs) := by
    intro l hl
    rcases hp l hl with ⟨hw, he⟩ | ⟨hpub, hmiss⟩
    · unfold g
      rw [he]
      exact same_result _ _ _ _ l hw
    · have see : Agree [l] (Register.SEE.set Mrs.form.seeIndex s.regs)
          (Register.SEE.set Mrs.form.seeIndex s'.regs) := by
        rcases see_or_misses l with hw | hx
        · exact agree_one (BtiStep.see_agree _ _ _) hw
        · exact agree_frames_pair (BtiStep.see_frames _) (BtiStep.see_frames _) hx
            (agree_one hlow.1.regs hpub)
      exact agree_frames_pair (x_frames _ _) (x_frames _ _) hmiss see l (List.mem_singleton_self _)
  have low : SLow T { s with regs := g s.regs } { s' with regs := g s'.regs } :=
    ⟨⟨ha, hlow.1.choice, hlow.1.occ, fun a h => hlow.1.mem a (hm a h),
      hr _ hlow.1.inv, hr _ hlow.1.inv'⟩, hs _ hlow.2.1, hs _ hlow.2.2⟩
  refine ⟨trivial, SameObs.nil rfl rfl, ?_⟩
  exact SLow.withOcc ho low (fun o => (o.insert 2895 (o.getD 2895 0 + 1)).insert 2896
    ((o.insert 2895 (o.getD 2895 0 + 1)).getD 2896 0 + 1))

/-- Synthetic pair with different cycle counts, a public result and public memory. -/
theorem pair_example : ∃ real : Type, Exists fun [SailReal real] =>
    ∃ (_ : Event → Event) (S T : SLab) (t : BitVec 5) (_ : Int) (s s' : State),
    (UserReady Mrs.form s) ∧ (UserReady Mrs.form s') ∧
    (btiFault s = false) ∧ (btiFault s' = false) ∧
    (featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) ∧
    (featureAt s'.regs .FEAT_TME = false ∨ (s'.regs.TSTATE.depth >b 0) = false) ∧
    (SLow S s s') ∧
    (∀ l ∈ T.lab.pub, (l ∈ xFp t ∧ s.regs.PSTATE.DIT = s'.regs.PSTATE.DIT) ∨
      (l ∈ S.lab.pub ∧ ∀ w ∈ xFp t, w.overlaps l = false)) ∧
    (∀ a, T.lab.pubMem a → S.lab.pubMem a) ∧
    (∀ r, S.lab.inv r → T.lab.inv
      (writeX64 t (0#39 +++ r.PSTATE.DIT +++ 0#24) (Register.SEE.set Mrs.form.seeIndex r))) ∧
    (∀ v : State, S.sinv v → T.sinv
      { v with regs := (writeX64 t (0#39 +++ v.regs.PSTATE.DIT +++ 0#24)
        (Register.SEE.set Mrs.form.seeIndex v.regs)) }) ∧
    (SInvOccIndep T.sinv) := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨s, hu, _, _, hb, hd⟩ := mrs_dit_witness 1 true
  let s' := { s with cycleCount := s.cycleCount + 1 }
  let S := SLab.ofLab ⟨[], fun _ => True, fun _ => True⟩
  let T := SLab.ofLab ⟨xFp 7, fun _ => True, fun _ => True⟩
  have hu' : UserReady Mrs.form s' :=
    ⟨hu.el0, hu.aarch64, hu.aa64el0, hu.seeLt, hu.seeGe, hu.noAArch32Above,
      hu.implementationParameters, hu.securityEncoding, hu.census⟩
  have hs : SLow S s s' :=
    ⟨⟨fun _ h => False.elim (List.not_mem_nil h), rfl, rfl, fun _ _ => rfl, trivial, trivial⟩,
      trivial, trivial⟩
  exact ⟨R, inst, id, S, T, 7, 0, s, s', hu, hu', hb, hb, .inr hd, .inr hd, hs,
    fun _ h => .inl ⟨h, rfl⟩, fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ h => h⟩

end IsaWitness.Release.Export.TwoRunSystemRead
