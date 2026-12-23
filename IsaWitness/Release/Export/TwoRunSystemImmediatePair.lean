/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSystemImmediate
public import IsaWitness.Release.Export.TwoRunSystemDit
public import IsaWitness.Forms.Export.TwoRun
import IsaWitness.ModelIface.Core.Export.TwoRunFacts
import IsaWitness.ModelIface.Core.Export.RealCarrier
import IsaWitness.Base.Tools.HostRegime

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (State UserReady Loc Agree featureAt btiFault skipState)
open IsaWitness.ModelIface IsaWitness.Forms.System.Missing11 IsaWitness.Forms.TwoRun
open IsaWitness.Release.Export.TwoRunSystemImmediate
open IsaWitness.Release.Export.TwoRunSystemDit (dit_frame dit_agree)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
namespace IsaWitness.Release.Export.TwoRunSystemImmediatePair

/-- The immediate determines DIT, independently of its old value on either side. -/
theorem msr_imm_dit_decode_pair {real : Type} [SailReal real] (er : Event → Event)
    (S T : SLab) (x : BitVec 4) (pc : Int) (s s' : State)
    (hu : UserReady MsrImmediate.form s) (hu' : UserReady MsrImmediate.form s')
    (hb : btiFault s = false) (hb' : btiFault s' = false)
    (hi : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false)
    (hi' : featureAt s'.regs .FEAT_TME = false ∨ (s'.regs.TSTATE.depth >b 0) = false)
    (hd : featureAt s.regs .FEAT_DIT = true) (hd' : featureAt s'.regs .FEAT_DIT = true)
    (hlow : SLow S s s')
    (hp : ∀ l ∈ T.lab.pub, l ∈ [Loc.pstate .DIT] ∨
      (l ∈ S.lab.pub ∧ ∀ w ∈ [Loc.pstate .DIT], w.overlaps l = false))
    (hm : ∀ a, T.lab.pubMem a → S.lab.pubMem a)
    (hr : ∀ r, S.lab.inv r → T.lab.inv
      { Register.SEE.set MsrImmediate.form.seeIndex r with PSTATE :=
        { r.PSTATE with DIT := BitVec.access x 0 } })
    (hs : ∀ v : State, S.sinv v → T.sinv
      { v with regs := { Register.SEE.set MsrImmediate.form.seeIndex v.regs with PSTATE :=
        { v.regs.PSTATE with DIT := BitVec.access x 0 } } })
    (ho : SInvOccIndep T.sinv) :
    SPairAt er S T (fun _ _ => True)
      (__DecodeA64 (real := real) pc (MsrImmediate.rawEncode ⟨3, x, 2⟩) : SailM Unit)
      (__DecodeA64 (real := real) pc (MsrImmediate.rawEncode ⟨3, x, 2⟩)) s s' := by
  unfold SPairAt
  rw [msr_imm_dit_step x pc s hu hb hi, msr_imm_dit_step x pc s' hu' hb' hi']
  simp only [hd, hd', ↓reduceIte]
  let g := fun r : Regs => { Register.SEE.set MsrImmediate.form.seeIndex r with PSTATE :=
    { r.PSTATE with DIT := BitVec.access x 0 } }
  have ha : Agree T.lab.pub (g s.regs) (g s'.regs) := by
    intro l hl
    rcases hp l hl with hw | ⟨hpub, hmiss⟩
    · exact dit_agree (BitVec.access x 0) (Register.SEE.set MsrImmediate.form.seeIndex s.regs)
        (Register.SEE.set MsrImmediate.form.seeIndex s'.regs) l hw
    · have see : Agree [l] (Register.SEE.set MsrImmediate.form.seeIndex s.regs)
          (Register.SEE.set MsrImmediate.form.seeIndex s'.regs) := by
        rcases see_or_misses l with hw | hx
        · exact agree_one (BtiStep.see_agree _ _ _) hw
        · exact agree_frames_pair (BtiStep.see_frames _) (BtiStep.see_frames _) hx
            (agree_one hlow.1.regs hpub)
      exact agree_frames_pair (dit_frame (BitVec.access x 0))
        (dit_frame (BitVec.access x 0)) hmiss see l (List.mem_singleton_self _)
  have low : SLow T { s with regs := g s.regs } { s' with regs := g s'.regs } :=
    ⟨⟨ha, hlow.1.choice, hlow.1.occ, fun a h => hlow.1.mem a (hm a h),
      hr _ hlow.1.inv, hr _ hlow.1.inv'⟩, hs _ hlow.2.1, hs _ hlow.2.2⟩
  exact ⟨trivial, SameObs.nil rfl rfl, SLow.withOcc ho low
    (fun o => (o.insert 4662 (o.getD 4662 0 + 1)).insert 4663
      ((o.insert 4662 (o.getD 4662 0 + 1)).getD 4663 0 + 1))⟩

theorem pair_example : ∃ real : Type, Exists fun [SailReal real] =>
    ∃ (_ : Event → Event) (S T : SLab) (x : BitVec 4) (_ : Int) (s s' : State),
    (UserReady MsrImmediate.form s) ∧ (UserReady MsrImmediate.form s') ∧
    (btiFault s = false) ∧ (btiFault s' = false) ∧
    (featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) ∧
    (featureAt s'.regs .FEAT_TME = false ∨ (s'.regs.TSTATE.depth >b 0) = false) ∧
    (featureAt s.regs .FEAT_DIT = true) ∧ (featureAt s'.regs .FEAT_DIT = true) ∧
    (SLow S s s') ∧
    (∀ l ∈ T.lab.pub, l ∈ [Loc.pstate .DIT] ∨
      (l ∈ S.lab.pub ∧ ∀ w ∈ [Loc.pstate .DIT], w.overlaps l = false)) ∧
    (∀ a, T.lab.pubMem a → S.lab.pubMem a) ∧
    (∀ r, S.lab.inv r → T.lab.inv
      { Register.SEE.set MsrImmediate.form.seeIndex r with PSTATE :=
        { r.PSTATE with DIT := BitVec.access x 0 } }) ∧
    (∀ v : State, S.sinv v → T.sinv
      { v with regs := { Register.SEE.set MsrImmediate.form.seeIndex v.regs with PSTATE :=
        { v.regs.PSTATE with DIT := BitVec.access x 0 } } }) ∧
    (SInvOccIndep T.sinv) := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨u, hu, hf, _, hb, hd⟩ := imm_ready true
  let mk := fun d : BitVec 1 =>
    { u with regs := { u.regs with PSTATE := { u.regs.PSTATE with DIT := d } } }
  let S := SLab.ofLab ⟨[], fun _ => True, fun _ => True⟩
  let T := SLab.ofLab ⟨[.pstate .DIT], fun _ => True, fun _ => True⟩
  have ready (d : BitVec 1) : UserReady MsrImmediate.form (mk d) :=
    ⟨hu.el0, hu.aarch64, hu.aa64el0, hu.seeLt, hu.seeGe, hu.noAArch32Above,
      hu.implementationParameters, hu.securityEncoding,
      ⟨hu.census.debugResources, hu.census.pmuCounters, hu.census.paMax, hu.census.zeroBlock,
       hu.census.brbeRecords, hu.census.rmeDependencies, ⟨hu.census.encoding.res0Walk,
       (hu.census.encoding.mairEncodings.congr rfl rfl rfl rfl rfl rfl), hu.census.encoding.gptConfig,
           hu.census.encoding.realmEL2⟩⟩⟩
  have hs : SLow S (mk 0) (mk 1) :=
    ⟨⟨fun _ h => False.elim (List.not_mem_nil h), rfl, rfl, fun _ _ => rfl, trivial, trivial⟩,
      trivial, trivial⟩
  exact ⟨R, inst, id, S, T, 1, 0, mk 0, mk 1, ready 0, ready 1, hb, hb, .inr hd, .inr hd, hf, hf,
    hs, fun _ h => .inl h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ h => h⟩

end IsaWitness.Release.Export.TwoRunSystemImmediatePair
