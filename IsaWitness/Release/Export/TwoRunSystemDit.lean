/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSystemWrite
public import IsaWitness.Forms.Export.TwoRun
import IsaWitness.ModelIface.Core.Export.TwoRunFacts
import IsaWitness.ModelIface.Core.Export.RealCarrier
import IsaWitness.Base.Tools.HostRegime

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (State UserReady Loc Agree featureAt btiFault skipState Footprint bumpState)
open IsaWitness.ModelIface IsaWitness.Forms.System.Missing11 IsaWitness.Forms.TwoRun
open IsaWitness.Release.Export.TwoRunSystemWrite
open IsaWitness.Std.SysTable
open LdstKit Forms.AddSubShift
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
namespace IsaWitness.Release.Export.TwoRunSystemDit

/-- A common ordered list of draw sites gives the same counter update function. -/
theorem sites_update (ks : List Nat) :
    ∃ f : Std.ExtHashMap Nat Nat → Std.ExtHashMap Nat Nat,
      ∀ s : State, skipState ks s = { s with choiceOcc := f s.choiceOcc } := by
  induction ks with
  | nil => exact ⟨id, fun _ => rfl⟩
  | cons k ks ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨fun o => f (o.insert k (o.getD k 0 + 1)), fun s => hf (bumpState k s)⟩

theorem dit_frame (d : BitVec 1) :
    Footprint.Frames [.pstate .DIT] (fun r =>
      { r with PSTATE := { r.PSTATE with DIT := d } }) := fun _ => rfl

theorem dit_agree (d : BitVec 1) (r r' : Regs) :
    Agree [.pstate .DIT] { r with PSTATE := { r.PSTATE with DIT := d } }
      { r' with PSTATE := { r'.PSTATE with DIT := d } } := by
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  rfl

theorem dit_bit (x : BitVec 64) :
    BitVec.setWidth 1 (BitVec.join1 [BitVec.access x 24]) = BitVec.access x 24 := by
  exact (show ∀ d : BitVec 1, BitVec.setWidth 1 (BitVec.join1 [d]) = d by decide) _

/-- MSR DIT may publish the bit when just bit 24 agrees. The remaining bits are unrestricted.
The PMU access path must advance the same choice sites on both sides. -/
theorem msr_dit_decode_pair {real : Type} [SailReal real] (er : Event → Event)
    (S T : SLab) (t : BitVec 5) (pc : Int) (s s' : State)
    (hu : UserReady Msr.form s) (hu' : UserReady Msr.form s')
    (hb : btiFault s = false) (hb' : btiFault s' = false)
    (hi : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false)
    (hi' : featureAt s'.regs .FEAT_TME = false ∨ (s'.regs.TSTATE.depth >b 0) = false)
    (hlow : SLow S s s')
    (hk : pmuMaskSites s.regs = pmuMaskSites s'.regs)
    (hp : ∀ l ∈ T.lab.pub, (l ∈ [Loc.pstate .DIT] ∧
      BitVec.access (rd64 t s.regs) 24 = BitVec.access (rd64 t s'.regs) 24) ∨
      (l ∈ S.lab.pub ∧ ∀ w ∈ [Loc.pstate .DIT], w.overlaps l = false))
    (hm : ∀ a, T.lab.pubMem a → S.lab.pubMem a)
    (hr : ∀ r, S.lab.inv r → T.lab.inv
      { Register.SEE.set Msr.form.seeIndex r with PSTATE :=
        { r.PSTATE with DIT := BitVec.access (rd64 t r) 24 } })
    (hs : ∀ v : State, S.sinv v → T.sinv
      { v with regs := { Register.SEE.set Msr.form.seeIndex v.regs with PSTATE :=
        { v.regs.PSTATE with DIT := BitVec.access (rd64 t v.regs) 24 } } })
    (ho : SInvOccIndep T.sinv) :
    SPairAt er S T (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Msr.encode ⟨1, 3, 4, 2, 5, t⟩) : SailM Unit)
      (__DecodeA64 (real := real) pc (Msr.encode ⟨1, 3, 4, 2, 5, t⟩)) s s' := by
  unfold SPairAt
  rw [msr_dit_step t pc s hu hb hi, msr_dit_step t pc s' hu' hb' hi']
  let g := fun r : Regs => { Register.SEE.set Msr.form.seeIndex r with PSTATE :=
    { r.PSTATE with DIT := BitVec.access (rd64 t r) 24 } }
  have ha : Agree T.lab.pub (g s.regs) (g s'.regs) := by
    intro l hl
    rcases hp l hl with ⟨hw, he⟩ | ⟨hpub, hmiss⟩
    · unfold g
      rw [he]
      exact dit_agree _ (Register.SEE.set Msr.form.seeIndex s.regs)
        (Register.SEE.set Msr.form.seeIndex s'.regs) l hw
    · have see : Agree [l] (Register.SEE.set Msr.form.seeIndex s.regs)
          (Register.SEE.set Msr.form.seeIndex s'.regs) := by
        rcases see_or_misses l with hw | hx
        · exact agree_one (BtiStep.see_agree _ _ _) hw
        · exact agree_frames_pair (BtiStep.see_frames _) (BtiStep.see_frames _) hx
            (agree_one hlow.1.regs hpub)
      exact agree_frames_pair (dit_frame (BitVec.access (rd64 t s.regs) 24))
        (dit_frame (BitVec.access (rd64 t s'.regs) 24)) hmiss see l (List.mem_singleton_self _)
  have low : SLow T { s with regs := g s.regs } { s' with regs := g s'.regs } :=
    ⟨⟨ha, hlow.1.choice, hlow.1.occ, fun a h => hlow.1.mem a (hm a h),
      hr _ hlow.1.inv, hr _ hlow.1.inv'⟩, hs _ hlow.2.1, hs _ hlow.2.2⟩
  obtain ⟨f, hf⟩ := sites_update ([2897] ++ pmuMaskSites s'.regs ++ [2898, 2899])
  dsimp only
  rw [hk, hf, hf, dit_bit, dit_bit]
  exact ⟨trivial, SameObs.nil rfl rfl, SLow.withOcc ho low f⟩

theorem pair_example : ∃ real : Type, Exists fun [SailReal real] =>
    ∃ (_ : Event → Event) (S T : SLab) (t : BitVec 5) (_ : Int) (s s' : State),
    (UserReady Msr.form s) ∧ (UserReady Msr.form s') ∧
    (btiFault s = false) ∧ (btiFault s' = false) ∧
    (featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) ∧
    (featureAt s'.regs .FEAT_TME = false ∨ (s'.regs.TSTATE.depth >b 0) = false) ∧
    (SLow S s s') ∧
    (pmuMaskSites s.regs = pmuMaskSites s'.regs) ∧
    (∀ l ∈ T.lab.pub, (l ∈ [Loc.pstate .DIT] ∧
      BitVec.access (rd64 t s.regs) 24 = BitVec.access (rd64 t s'.regs) 24) ∨
      (l ∈ S.lab.pub ∧ ∀ w ∈ [Loc.pstate .DIT], w.overlaps l = false)) ∧
    (∀ a, T.lab.pubMem a → S.lab.pubMem a) ∧
    (∀ r, S.lab.inv r → T.lab.inv
      { Register.SEE.set Msr.form.seeIndex r with PSTATE :=
        { r.PSTATE with DIT := BitVec.access (rd64 t r) 24 } }) ∧
    (∀ v : State, S.sinv v → T.sinv
      { v with regs := { Register.SEE.set Msr.form.seeIndex v.regs with PSTATE :=
        { v.regs.PSTATE with DIT := BitVec.access (rd64 t v.regs) 24 } } }) ∧
    (SInvOccIndep T.sinv) := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨u, hu, _, hb, hd⟩ := msr_witness true
  -- Every bit except bit 24 differs in X7.
  let s := { u with regs := { u.regs with gpr := Vector.replicate 31 0x01000000 } }
  let s' := { u with regs := { u.regs with gpr := Vector.replicate 31 0xffffffffffffffff } }
  let S := SLab.ofLab ⟨[], fun _ => True, fun _ => True⟩
  let T := SLab.ofLab ⟨[.pstate .DIT], fun _ => True, fun _ => True⟩
  have ready (x : BitVec 64) : UserReady Msr.form
      { u with regs := { u.regs with gpr := Vector.replicate 31 x } } :=
    ⟨hu.el0, hu.aarch64, hu.aa64el0, hu.seeLt, hu.seeGe, hu.noAArch32Above,
      hu.implementationParameters, hu.securityEncoding,
      ⟨hu.census.debugResources, hu.census.pmuCounters, hu.census.paMax, hu.census.zeroBlock,
       hu.census.brbeRecords, hu.census.rmeDependencies, ⟨hu.census.encoding.res0Walk,
       (hu.census.encoding.mairEncodings.congr rfl rfl rfl rfl rfl rfl), hu.census.encoding.gptConfig,
           hu.census.encoding.realmEL2⟩⟩⟩
  have read (x : BitVec 64) : rd64 7 { u.regs with gpr := Vector.replicate 31 x } = x := by
    simp [rd64]
  have same : BitVec.access (rd64 7 s.regs) 24 = BitVec.access (rd64 7 s'.regs) 24 := by
    dsimp only [s, s']
    rw [read, read]
    decide
  have hs : SLow S s s' :=
    ⟨⟨fun _ h => False.elim (List.not_mem_nil h), rfl, rfl, fun _ _ => rfl, trivial, trivial⟩,
      trivial, trivial⟩
  exact ⟨R, inst, id, S, T, 7, 0, s, s', ready _, ready _, hb, hb, .inr hd, .inr hd, hs, rfl,
    fun _ h => .inl ⟨h, same⟩, fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ h => h⟩

end IsaWitness.Release.Export.TwoRunSystemDit
