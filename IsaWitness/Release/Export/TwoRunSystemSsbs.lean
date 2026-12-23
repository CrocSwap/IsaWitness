/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Ssbs.Run
public import IsaWitness.Release.Export.TwoRunSystemAccess
public import IsaWitness.Release.Export.TwoRunSystemDit
public import IsaWitness.ModelIface.Step.Export.Ssbs
public import IsaWitness.Forms.Export.TwoRun
import IsaWitness.ModelIface.Core.Export.TwoRunFacts
import IsaWitness.ModelIface.Core.Export.RealCarrier
import IsaWitness.Base.Tools.HostRegime

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (State UserReady Loc Agree featureAt btiFault skipState Footprint bumpState
  Prog Call)
open IsaWitness.ModelIface IsaWitness.Forms.System.Missing11 IsaWitness.Forms.TwoRun
open IsaWitness.Release.Export.TwoRunSystemAccess
open IsaWitness.Release.Export.TwoRunSystemWrite
open IsaWitness.Release.Export.TwoRunSystemDit (sites_update)
open IsaWitness.Std.SysTable
open LdstKit Forms.AddSubShift
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
namespace IsaWitness.Release.Export.TwoRunSystemSsbs

/-- Writing only `PSTATE.SSBS` frames every other register location. -/
theorem ssbs_frame (d : BitVec 1) :
    Footprint.Frames [.pstate .SSBS] (fun r =>
      { r with PSTATE := { r.PSTATE with SSBS := d } }) := fun _ => rfl

/-- Writing the same bit to `PSTATE.SSBS` agrees on `[.pstate .SSBS]`. -/
theorem ssbs_agree (d : BitVec 1) (r r' : Regs) :
    Agree [.pstate .SSBS] { r with PSTATE := { r.PSTATE with SSBS := d } }
      { r' with PSTATE := { r'.PSTATE with SSBS := d } } := by
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  rfl

theorem ssbs_bit (x : BitVec 64) :
    BitVec.setWidth 1 (BitVec.join1 [BitVec.access x 12]) = BitVec.access x 12 := by
  exact (show ∀ d : BitVec 1, BitVec.setWidth 1 (BitVec.join1 [d]) = d by decide) _

private theorem resume (c : Call Unit) (k : Unit → Prog) (v : State)
    (hc : c.run v = .ok () v) :
    (Prog.call (fun _ => c) k).run v = (k ()).run v := by
  rw [_root_.IsaWitness.Std.Prog.run_call, hc]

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

/-- Both BTI settings have a ready synthetic state implementing `FEAT_SSBS`. -/
theorem imm_ssbs_ready (bt : Bool) : ∃ s : State, UserReady MsrImmediate.form s ∧
    featureAt s.regs .FEAT_SSBS = true ∧ featureAt s.regs .FEAT_BTI = bt ∧
    btiFault s = false ∧ (s.regs.TSTATE.depth >b 0) = false := by
  refine ⟨BtiStep.readyState bt, Forms.TwoRun.ReadyState.readyState_ready MsrImmediate.form
    (by decide) rfl bt, ?_, Forms.TwoRun.ReadyState.readyState_bti bt, rfl, rfl⟩
  apply Forms.TwoRun.ReadyState.readyState_on <;> decide

/-- `MSR SSBS, #imm` (`op1 = 3, op2 = 1`): all CRm values use bit 0.
Without `FEAT_SSBS`, the feature gate raises `Error_Undefined` after the two selection sites.
Under `UserReady`, `btiFault = false`, and no active TME transaction, no other trap occurs. -/
theorem msr_imm_ssbs_step {real : Type} [SailReal real] (x : BitVec 4) (pc : Int) (s : State)
    (hu : UserReady MsrImmediate.form s)
    (hb : btiFault s = false)
    (hi : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) :
    let v := { s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs }
    let w := skipState [4662, 4663] v
    (__DecodeA64 (real := real) pc (MsrImmediate.rawEncode ⟨3, x, 1⟩) : SailM Unit) s =
      if featureAt s.regs .FEAT_SSBS then
        .ok () { w with regs := { v.regs with PSTATE :=
          { v.regs.PSTATE with SSBS := BitVec.access x 0 } } }
      else .error (.User (.Error_Undefined ())) w := by
  let v := { s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs }
  let w := skipState [4662, 4663] v
  letI : Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have ok : ∀ a : BitVec 4, MsrImmediate.rawEncode ⟨3, a, 1⟩ ≠ 0xD500405F#32 ∧
      MsrImmediate.rawEncode ⟨3, a, 1⟩ ≠ 0xD500401F#32 := by decide
  let y : MsrImmediate.Fields := ⟨⟨3, x, 1⟩, ok x⟩
  refine Eq.trans (IsaWitness.Export.MissingSys.step_msr_imm (real := real)
    3 x 1 pc s _ hu rfl (MsrImmediate.extra_ok.encode_mask y) y.property.1 y.property.2) ?_
  have hv : btiFault v = false := hb
  have he (b : Bool) (p : Prog) : (EodCases.eodW b p).run v = p.run v := by
    cases b
    · rfl
    · simp only [EodCases.eodW, ↓reduceIte, _root_.IsaWitness.Std.Prog.run_test, hv,
        Bool.false_eq_true]
  change (EodCases.eodW _ (MsrImmediate.complete y)).run v = _
  rw [he, MsrImmediate.complete]
  have hc : (Call.sys (.accessCheck 0#2 3 4#4 x 1 31#5 0#1)).run v = .ok () v :=
    sysAccess_idle v hi 0 3 4 x 1 31 0
  refine Eq.trans (resume _ _ _ hc) ?_
  change (MsrImmediate.featureGate .FEAT_SSBS .PSTATEField_SSBS x).run w = _
  change (Prog.test (fun u => featureAt u.regs .FEAT_SSBS)
    (MsrImmediate.writePState .PSTATEField_SSBS x) undefinedExit).run w = _
  rw [_root_.IsaWitness.Std.Prog.run_test]
  have hf : featureAt w.regs .FEAT_SSBS = featureAt s.regs .FEAT_SSBS := rfl
  rw [hf]
  split
  · rw [MsrImmediate.writePState, _root_.IsaWitness.Std.Prog.run_call]
    have hw : (Call.sys (.writePState .PSTATEField_SSBS x)).run w = .ok ()
        { w with regs := { v.regs with PSTATE :=
            { v.regs.PSTATE with SSBS := BitVec.access x 0 } } } := by
      have h := IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Ssbs.Run.imm x w
      have bit : ∀ d : BitVec 1, BitVec.setWidth 1 (BitVec.join1 [d]) = d := by decide
      rw [bit] at h
      exact h
    rw [hw]
    exact _root_.IsaWitness.Std.Prog.run_done _
  · exact _root_.IsaWitness.Std.Prog.run_raise _ _

/-- `MSR SSBS, #imm` when `FEAT_SSBS` is implemented: sets `PSTATE.SSBS := BitVec.access x 0`
and keeps every other architectural register, memory byte, tag, and event unchanged. -/
theorem msr_imm_ssbs_step_ok {real : Type} [SailReal real] (x : BitVec 4) (pc : Int) (s : State)
    (hu : UserReady MsrImmediate.form s)
    (hb : btiFault s = false)
    (hi : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false)
    (hsb : featureAt s.regs .FEAT_SSBS = true) :
    let v := { s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs }
    let w := skipState [4662, 4663] v
    (__DecodeA64 (real := real) pc (MsrImmediate.rawEncode ⟨3, x, 1⟩) : SailM Unit) s =
      .ok () { w with regs := { v.regs with PSTATE :=
        { v.regs.PSTATE with SSBS := BitVec.access x 0 } } } := by
  rw [msr_imm_ssbs_step x pc s hu hb hi, hsb]
  rfl

/-- `MSR SSBS, #imm` when `FEAT_SSBS` is absent: traps with `Error_Undefined`. -/
theorem msr_imm_ssbs_step_undef {real : Type} [SailReal real] (x : BitVec 4) (pc : Int) (s : State)
    (hu : UserReady MsrImmediate.form s)
    (hb : btiFault s = false)
    (hi : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false)
    (hsb : featureAt s.regs .FEAT_SSBS = false) :
    let v := { s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs }
    let w := skipState [4662, 4663] v
    (__DecodeA64 (real := real) pc (MsrImmediate.rawEncode ⟨3, x, 1⟩) : SailM Unit) s =
      .error (.User (.Error_Undefined ())) w := by
  rw [msr_imm_ssbs_step x pc s hu hb hi, hsb]
  rfl

/-- Two-run pairing for `MSR SSBS, #imm`: the immediate determines `PSTATE.SSBS` independently
of its previous value on either side, and every non-overlapping public location is preserved. -/
theorem msr_imm_ssbs_decode_pair {real : Type} [SailReal real] (er : Event → Event)
    (S T : SLab) (x : BitVec 4) (pc : Int) (s s' : State)
    (hu : UserReady MsrImmediate.form s) (hu' : UserReady MsrImmediate.form s')
    (hb : btiFault s = false) (hb' : btiFault s' = false)
    (hi : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false)
    (hi' : featureAt s'.regs .FEAT_TME = false ∨ (s'.regs.TSTATE.depth >b 0) = false)
    (hsb : featureAt s.regs .FEAT_SSBS = true) (hsb' : featureAt s'.regs .FEAT_SSBS = true)
    (hlow : SLow S s s')
    (hp : ∀ l ∈ T.lab.pub, l ∈ [Loc.pstate .SSBS] ∨
      (l ∈ S.lab.pub ∧ ∀ w ∈ [Loc.pstate .SSBS], w.overlaps l = false))
    (hm : ∀ a, T.lab.pubMem a → S.lab.pubMem a)
    (hr : ∀ r, S.lab.inv r → T.lab.inv
      { Register.SEE.set MsrImmediate.form.seeIndex r with PSTATE :=
        { r.PSTATE with SSBS := BitVec.access x 0 } })
    (hs : ∀ v : State, S.sinv v → T.sinv
      { v with regs := { Register.SEE.set MsrImmediate.form.seeIndex v.regs with PSTATE :=
        { v.regs.PSTATE with SSBS := BitVec.access x 0 } } })
    (ho : SInvOccIndep T.sinv) :
    SPairAt er S T (fun _ _ => True)
      (__DecodeA64 (real := real) pc (MsrImmediate.rawEncode ⟨3, x, 1⟩) : SailM Unit)
      (__DecodeA64 (real := real) pc (MsrImmediate.rawEncode ⟨3, x, 1⟩)) s s' := by
  unfold SPairAt
  rw [msr_imm_ssbs_step x pc s hu hb hi, msr_imm_ssbs_step x pc s' hu' hb' hi']
  simp only [hsb, hsb', ↓reduceIte]
  let g := fun r : Regs => { Register.SEE.set MsrImmediate.form.seeIndex r with PSTATE :=
    { r.PSTATE with SSBS := BitVec.access x 0 } }
  have ha : Agree T.lab.pub (g s.regs) (g s'.regs) := by
    intro l hl
    rcases hp l hl with hw | ⟨hpub, hmiss⟩
    · exact ssbs_agree (BitVec.access x 0) (Register.SEE.set MsrImmediate.form.seeIndex s.regs)
        (Register.SEE.set MsrImmediate.form.seeIndex s'.regs) l hw
    · have see : Agree [l] (Register.SEE.set MsrImmediate.form.seeIndex s.regs)
          (Register.SEE.set MsrImmediate.form.seeIndex s'.regs) := by
        rcases see_or_misses l with hw | hx
        · exact agree_one (BtiStep.see_agree _ _ _) hw
        · exact agree_frames_pair (BtiStep.see_frames _) (BtiStep.see_frames _) hx
            (agree_one hlow.1.regs hpub)
      exact agree_frames_pair (ssbs_frame (BitVec.access x 0))
        (ssbs_frame (BitVec.access x 0)) hmiss see l (List.mem_singleton_self _)
  have low : SLow T { s with regs := g s.regs } { s' with regs := g s'.regs } :=
    ⟨⟨ha, hlow.1.choice, hlow.1.occ, fun a h => hlow.1.mem a (hm a h),
      hr _ hlow.1.inv, hr _ hlow.1.inv'⟩, hs _ hlow.2.1, hs _ hlow.2.2⟩
  exact ⟨trivial, SameObs.nil rfl rfl, SLow.withOcc ho low
    (fun o => (o.insert 4662 (o.getD 4662 0 + 1)).insert 4663
      ((o.insert 4662 (o.getD 4662 0 + 1)).getD 4663 0 + 1))⟩

/-- `MSR SSBS, Xt` (`op0 = 3, op1 = 3, CRn = 4, CRm = 2, op2 = 6`) from any X register or XZR,
including all PMU choice sites. Writes bit 12 of `Xt` to `PSTATE.SSBS`. -/
theorem msr_ssbs_step {real : Type} [SailReal real] (t : BitVec 5) (pc : Int) (s : State)
    (hu : UserReady Msr.form s)
    (hb : btiFault s = false)
    (hi : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) :
    let v := { s with regs := Register.SEE.set Msr.form.seeIndex s.regs }
    let x := rd64 t s.regs
    (__DecodeA64 (real := real) pc (Msr.encode ⟨1, 3, 4, 2, 6, t⟩) : SailM Unit) s =
      .ok () { skipState ([2897] ++ pmuMaskSites s.regs ++ [2898, 2899]) v with
        regs := { v.regs with PSTATE := { v.regs.PSTATE with
          SSBS := BitVec.setWidth 1 (BitVec.join1 [BitVec.access x 12]) } } } := by
  let v := { s with regs := Register.SEE.set Msr.form.seeIndex s.regs }
  letI : Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  refine Eq.trans (IsaWitness.Export.MissingSys.step_msr (real := real) 1 3 4 2 6 t pc s _
    hu rfl (Msr.extra_ok.encode_mask ⟨1, 3, 4, 2, 6, t⟩)) ?_
  have hc := sysAccess_idle v hi 3 3 4 2 6 t 0
  have hr := IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Ssbs.Run.write t v
    ⟨hu.el0, hu.aarch64, hu.noAArch32Above, hu.securityEncoding, hu.aa64el0, hu.census.pmuCounters⟩
  change (let w := skipState ([2897] ++ pmuMaskSites v.regs ++ [2898, 2899]) v
          let x := rd64 t w.regs
          AArch64_SysRegWrite 3 3 4 2 6 t.toNat v =
            .ok () { w with regs := { w.regs with PSTATE := { w.regs.PSTATE with
              SSBS := BitVec.setWidth 1 (BitVec.join1 [BitVec.access x 12]) } } }) at hr
  dsimp only at hr
  rw [Dit.skip_regs] at hr
  have hv : btiFault v = false := hb
  change (EodCases.eodW _ _).run v = _
  exact sysSeq_success v _ _ _ _ hv hc hr

/-- Two-run pairing for `MSR SSBS, Xt`: publishes `PSTATE.SSBS` when bit 12 agrees; other bits
of `Xt` are unrestricted. PMU choice sites must match on both sides. -/
theorem msr_ssbs_decode_pair {real : Type} [SailReal real] (er : Event → Event)
    (S T : SLab) (t : BitVec 5) (pc : Int) (s s' : State)
    (hu : UserReady Msr.form s) (hu' : UserReady Msr.form s')
    (hb : btiFault s = false) (hb' : btiFault s' = false)
    (hi : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false)
    (hi' : featureAt s'.regs .FEAT_TME = false ∨ (s'.regs.TSTATE.depth >b 0) = false)
    (hlow : SLow S s s')
    (hk : pmuMaskSites s.regs = pmuMaskSites s'.regs)
    (hp : ∀ l ∈ T.lab.pub, (l ∈ [Loc.pstate .SSBS] ∧
      BitVec.access (rd64 t s.regs) 12 = BitVec.access (rd64 t s'.regs) 12) ∨
      (l ∈ S.lab.pub ∧ ∀ w ∈ [Loc.pstate .SSBS], w.overlaps l = false))
    (hm : ∀ a, T.lab.pubMem a → S.lab.pubMem a)
    (hr : ∀ r, S.lab.inv r → T.lab.inv
      { Register.SEE.set Msr.form.seeIndex r with PSTATE :=
        { r.PSTATE with SSBS := BitVec.access (rd64 t r) 12 } })
    (hs : ∀ v : State, S.sinv v → T.sinv
      { v with regs := { Register.SEE.set Msr.form.seeIndex v.regs with PSTATE :=
        { v.regs.PSTATE with SSBS := BitVec.access (rd64 t v.regs) 12 } } })
    (ho : SInvOccIndep T.sinv) :
    SPairAt er S T (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Msr.encode ⟨1, 3, 4, 2, 6, t⟩) : SailM Unit)
      (__DecodeA64 (real := real) pc (Msr.encode ⟨1, 3, 4, 2, 6, t⟩)) s s' := by
  unfold SPairAt
  rw [msr_ssbs_step t pc s hu hb hi, msr_ssbs_step t pc s' hu' hb' hi']
  let g := fun r : Regs => { Register.SEE.set Msr.form.seeIndex r with PSTATE :=
    { r.PSTATE with SSBS := BitVec.access (rd64 t r) 12 } }
  have ha : Agree T.lab.pub (g s.regs) (g s'.regs) := by
    intro l hl
    rcases hp l hl with ⟨hw, he⟩ | ⟨hpub, hmiss⟩
    · unfold g
      rw [he]
      exact ssbs_agree _ (Register.SEE.set Msr.form.seeIndex s.regs)
        (Register.SEE.set Msr.form.seeIndex s'.regs) l hw
    · have see : Agree [l] (Register.SEE.set Msr.form.seeIndex s.regs)
          (Register.SEE.set Msr.form.seeIndex s'.regs) := by
        rcases see_or_misses l with hw | hx
        · exact agree_one (BtiStep.see_agree _ _ _) hw
        · exact agree_frames_pair (BtiStep.see_frames _) (BtiStep.see_frames _) hx
            (agree_one hlow.1.regs hpub)
      exact agree_frames_pair (ssbs_frame (BitVec.access (rd64 t s.regs) 12))
        (ssbs_frame (BitVec.access (rd64 t s'.regs) 12)) hmiss see l (List.mem_singleton_self _)
  have low : SLow T { s with regs := g s.regs } { s' with regs := g s'.regs } :=
    ⟨⟨ha, hlow.1.choice, hlow.1.occ, fun a h => hlow.1.mem a (hm a h),
      hr _ hlow.1.inv, hr _ hlow.1.inv'⟩, hs _ hlow.2.1, hs _ hlow.2.2⟩
  obtain ⟨f, hf⟩ := sites_update ([2897] ++ pmuMaskSites s'.regs ++ [2898, 2899])
  dsimp only
  rw [hk, hf, hf, ssbs_bit, ssbs_bit]
  exact ⟨trivial, SameObs.nil rfl rfl, SLow.withOcc ho low f⟩

/-- `MRS Xt, SSBS` (`op0 = 3, op1 = 3, CRn = 4, CRm = 2, op2 = 6`), including XZR,
the decoder latch, and both choice sites. Places `PSTATE.SSBS` at bit 12. -/
theorem mrs_ssbs_step {real : Type} [SailReal real] (t : BitVec 5) (pc : Int) (s : State)
    (hu : UserReady Mrs.form s)
    (hb : btiFault s = false)
    (hi : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) :
    let v := { s with regs := Register.SEE.set Mrs.form.seeIndex s.regs }
    (__DecodeA64 (real := real) pc (Mrs.encode ⟨1, 3, 4, 2, 6, t⟩) : SailM Unit) s =
      .ok () { skipState [2895, 2896] v with
        regs := writeX64 t (0#51 +++ s.regs.PSTATE.SSBS +++ 0#12) v.regs } := by
  let v := { s with regs := Register.SEE.set Mrs.form.seeIndex s.regs }
  letI : Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  refine Eq.trans (IsaWitness.Export.MissingSys.step_mrs (real := real) 1 3 4 2 6 t pc s _
    hu rfl (Mrs.extra_ok.encode_mask ⟨1, 3, 4, 2, 6, t⟩)) ?_
  have hc := sysAccess_idle v hi 3 3 4 2 6 t 1
  have hr := IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Ssbs.Run.read t v hu.el0
  have hv : btiFault v = false := hb
  change (EodCases.eodW _ _).run v = _
  exact sysSeq_success v _ _ _ _ hv hc hr

/-- Two-run pairing for `MRS Xt, SSBS`: equal `SSBS` bits permit a public destination;
otherwise each retained public location must be public and disjoint from `Xt`. -/
theorem mrs_ssbs_decode_pair {real : Type} [SailReal real] (er : Event → Event)
    (S T : SLab) (t : BitVec 5) (pc : Int) (s s' : State)
    (hu : UserReady Mrs.form s) (hu' : UserReady Mrs.form s')
    (hb : btiFault s = false) (hb' : btiFault s' = false)
    (hi : featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false)
    (hi' : featureAt s'.regs .FEAT_TME = false ∨ (s'.regs.TSTATE.depth >b 0) = false)
    (hlow : SLow S s s')
    (hp : ∀ l ∈ T.lab.pub, (l ∈ xFp t ∧ s.regs.PSTATE.SSBS = s'.regs.PSTATE.SSBS) ∨
      (l ∈ S.lab.pub ∧ ∀ w ∈ xFp t, w.overlaps l = false))
    (hm : ∀ a, T.lab.pubMem a → S.lab.pubMem a)
    (hr : ∀ r, S.lab.inv r → T.lab.inv
      (writeX64 t (0#51 +++ r.PSTATE.SSBS +++ 0#12) (Register.SEE.set Mrs.form.seeIndex r)))
    (hs : ∀ v : State, S.sinv v → T.sinv
      { v with regs := (writeX64 t (0#51 +++ v.regs.PSTATE.SSBS +++ 0#12)
        (Register.SEE.set Mrs.form.seeIndex v.regs)) })
    (ho : SInvOccIndep T.sinv) :
    SPairAt er S T (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Mrs.encode ⟨1, 3, 4, 2, 6, t⟩) : SailM Unit)
      (__DecodeA64 (real := real) pc (Mrs.encode ⟨1, 3, 4, 2, 6, t⟩)) s s' := by
  unfold SPairAt
  rw [mrs_ssbs_step t pc s hu hb hi, mrs_ssbs_step t pc s' hu' hb' hi']
  let g := fun r : Regs => writeX64 t (0#51 +++ r.PSTATE.SSBS +++ 0#12)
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

/-- Non-vacuity witness for `msr_imm_ssbs_step`. -/
theorem imm_ssbs_step_example : ∃ real : Type, Exists fun [SailReal real] =>
    ∃ (_ : BitVec 4) (_ : Int) (s : State), UserReady MsrImmediate.form s ∧
      featureAt s.regs .FEAT_SSBS = true ∧ btiFault s = false ∧
      (featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨s, hu, hf, _, hb, hd⟩ := imm_ssbs_ready true
  exact ⟨R, inst, 0, 0, s, hu, hf, hb, .inr hd⟩

/-- Non-vacuity witness for `msr_imm_ssbs_decode_pair`. -/
theorem imm_ssbs_pair_example : ∃ real : Type, Exists fun [SailReal real] =>
    ∃ (_ : Event → Event) (S T : SLab) (x : BitVec 4) (_ : Int) (s s' : State),
    (UserReady MsrImmediate.form s) ∧ (UserReady MsrImmediate.form s') ∧
    (btiFault s = false) ∧ (btiFault s' = false) ∧
    (featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) ∧
    (featureAt s'.regs .FEAT_TME = false ∨ (s'.regs.TSTATE.depth >b 0) = false) ∧
    (featureAt s.regs .FEAT_SSBS = true) ∧ (featureAt s'.regs .FEAT_SSBS = true) ∧
    (SLow S s s') ∧
    (∀ l ∈ T.lab.pub, l ∈ [Loc.pstate .SSBS] ∨
      (l ∈ S.lab.pub ∧ ∀ w ∈ [Loc.pstate .SSBS], w.overlaps l = false)) ∧
    (∀ a, T.lab.pubMem a → S.lab.pubMem a) ∧
    (∀ r, S.lab.inv r → T.lab.inv
      { Register.SEE.set MsrImmediate.form.seeIndex r with PSTATE :=
        { r.PSTATE with SSBS := BitVec.access x 0 } }) ∧
    (∀ v : State, S.sinv v → T.sinv
      { v with regs := { Register.SEE.set MsrImmediate.form.seeIndex v.regs with PSTATE :=
        { v.regs.PSTATE with SSBS := BitVec.access x 0 } } }) ∧
    (SInvOccIndep T.sinv) := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨u, hu, hf, _, hb, hd⟩ := imm_ssbs_ready true
  let mk := fun d : BitVec 1 =>
    { u with regs := { u.regs with PSTATE := { u.regs.PSTATE with SSBS := d } } }
  let S := SLab.ofLab ⟨[], fun _ => True, fun _ => True⟩
  let T := SLab.ofLab ⟨[.pstate .SSBS], fun _ => True, fun _ => True⟩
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
  exact ⟨R, inst, id, S, T, 0, 0, mk 0, mk 1, ready 0, ready 1, hb, hb, .inr hd, .inr hd, hf, hf,
    hs, fun _ h => .inl h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ h => h⟩

/-- Non-vacuity witness for `msr_ssbs_decode_pair`. -/
theorem msr_ssbs_pair_example : ∃ real : Type, Exists fun [SailReal real] =>
    ∃ (_ : Event → Event) (S T : SLab) (t : BitVec 5) (_ : Int) (s s' : State),
    (UserReady Msr.form s) ∧ (UserReady Msr.form s') ∧
    (btiFault s = false) ∧ (btiFault s' = false) ∧
    (featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) ∧
    (featureAt s'.regs .FEAT_TME = false ∨ (s'.regs.TSTATE.depth >b 0) = false) ∧
    (SLow S s s') ∧
    (pmuMaskSites s.regs = pmuMaskSites s'.regs) ∧
    (∀ l ∈ T.lab.pub, (l ∈ [Loc.pstate .SSBS] ∧
      BitVec.access (rd64 t s.regs) 12 = BitVec.access (rd64 t s'.regs) 12) ∨
      (l ∈ S.lab.pub ∧ ∀ w ∈ [Loc.pstate .SSBS], w.overlaps l = false)) ∧
    (∀ a, T.lab.pubMem a → S.lab.pubMem a) ∧
    (∀ r, S.lab.inv r → T.lab.inv
      { Register.SEE.set Msr.form.seeIndex r with PSTATE :=
        { r.PSTATE with SSBS := BitVec.access (rd64 t r) 12 } }) ∧
    (∀ v : State, S.sinv v → T.sinv
      { v with regs := { Register.SEE.set Msr.form.seeIndex v.regs with PSTATE :=
        { v.regs.PSTATE with SSBS := BitVec.access (rd64 t v.regs) 12 } } }) ∧
    (SInvOccIndep T.sinv) := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨u, hu, _, hb, hd⟩ := msr_witness true
  let s := { u with regs := { u.regs with gpr := Vector.replicate 31 0x00001000 } }
  let s' := { u with regs := { u.regs with gpr := Vector.replicate 31 0xffffffffffffffff } }
  let S := SLab.ofLab ⟨[], fun _ => True, fun _ => True⟩
  let T := SLab.ofLab ⟨[.pstate .SSBS], fun _ => True, fun _ => True⟩
  have ready (x : BitVec 64) : UserReady Msr.form
      { u with regs := { u.regs with gpr := Vector.replicate 31 x } } :=
    ⟨hu.el0, hu.aarch64, hu.aa64el0, hu.seeLt, hu.seeGe, hu.noAArch32Above,
      hu.implementationParameters, hu.securityEncoding,
      ⟨hu.census.debugResources, hu.census.pmuCounters, hu.census.paMax, hu.census.zeroBlock,
       hu.census.brbeRecords, hu.census.rmeDependencies, ⟨hu.census.encoding.res0Walk,
       (hu.census.encoding.mairEncodings.congr rfl rfl rfl rfl rfl rfl), hu.census.encoding.gptConfig,
       hu.census.encoding.realmEL2⟩⟩⟩
  have read (x : BitVec 64) : rd64 7 { u.regs with gpr := Vector.replicate 31 x }
      = x := by
    simp [rd64]
  have same : BitVec.access (rd64 7 s.regs) 12 = BitVec.access (rd64 7 s'.regs) 12 := by
    dsimp only [s, s']
    rw [read, read]
    decide
  have hs : SLow S s s' :=
    ⟨⟨fun _ h => False.elim (List.not_mem_nil h), rfl, rfl, fun _ _ => rfl, trivial, trivial⟩,
      trivial, trivial⟩
  exact ⟨R, inst, id, S, T, 7, 0, s, s', ready _, ready _, hb, hb, .inr hd, .inr hd, hs, rfl,
    fun _ h => .inl ⟨h, same⟩, fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ h => h⟩

/-- Non-vacuity witness for `mrs_ssbs_decode_pair`. -/
theorem mrs_ssbs_pair_example : ∃ real : Type, Exists fun [SailReal real] =>
    ∃ (_ : Event → Event) (S T : SLab) (t : BitVec 5) (_ : Int) (s s' : State),
    (UserReady Mrs.form s) ∧ (UserReady Mrs.form s') ∧
    (btiFault s = false) ∧ (btiFault s' = false) ∧
    (featureAt s.regs .FEAT_TME = false ∨ (s.regs.TSTATE.depth >b 0) = false) ∧
    (featureAt s'.regs .FEAT_TME = false ∨ (s'.regs.TSTATE.depth >b 0) = false) ∧
    (SLow S s s') ∧
    (∀ l ∈ T.lab.pub, (l ∈ xFp t ∧ s.regs.PSTATE.SSBS = s'.regs.PSTATE.SSBS) ∨
      (l ∈ S.lab.pub ∧ ∀ w ∈ xFp t, w.overlaps l = false)) ∧
    (∀ a, T.lab.pubMem a → S.lab.pubMem a) ∧
    (∀ r, S.lab.inv r → T.lab.inv
      (writeX64 t (0#51 +++ r.PSTATE.SSBS +++ 0#12) (Register.SEE.set Mrs.form.seeIndex r))) ∧
    (∀ v : State, S.sinv v → T.sinv
      { v with regs := (writeX64 t (0#51 +++ v.regs.PSTATE.SSBS +++ 0#12)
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

end IsaWitness.Release.Export.TwoRunSystemSsbs
