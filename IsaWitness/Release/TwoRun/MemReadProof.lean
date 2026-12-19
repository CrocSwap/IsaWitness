/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.LoadTableDefs
public import IsaWitness.Base.Tools.STwoRun
public import IsaWitness.Release.TwoRun.TablesPres
public import IsaWitness.ModelIface.Step.Export.TwoRunMemRead
public import IsaWitness.Forms.Interface.STwoRunE
import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.SveV1.Step

/-! Public translation state and its preservation under register and memory updates. -/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

theorem faultPostRel_of_slow {pub : List Loc} {pubMem : Nat → Prop} {inv : Regs → Prop}
    {sinv : State → Prop} {t₁ t₂ : State}
    (h : SLow ⟨{ pub := pub, pubMem := pubMem, inv := inv }, sinv⟩ t₁ t₂) :
    FaultPostRel pubMem t₁ t₂ :=
  fun _ hp => memOf_low h.1 hp

/-! ## `SysBaseline` & `LoadTableInv` preservation lemmas -/

theorem userContentRegsEq_of_sysBaseline {r₀ r₁ r₂ : Regs}
    (h₁ : SysBaseline r₀ r₁) (h₂ : SysBaseline r₀ r₂)
    (hsee : Register.SEE.get r₁ = Register.SEE.get r₂) :
    UserContentRegsEq r₁ r₂ := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact userContentRegsEq_of_sysBaseline_pair h₁ h₂ hsee

theorem sysBaseline_see (r₀ r : Regs) (see : Int) (h : SysBaseline r₀ r) :
    SysBaseline r₀ (Register.SEE.set see r) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  unfold SysBaseline UserContentRegsEq at h ⊢
  have hget : Register.SEE.get (Register.SEE.set see r) = see := by
    simp [Register.SEE]
  rw [hget]
  have hset : Register.SEE.set see (Register.SEE.set (Register.SEE.get r) r₀) =
      Register.SEE.set see r₀ := by
    simp [Register.SEE]
  calc Register.SEE.set see r
      = Register.SEE.set see (userContentOf (Register.SEE.set (Register.SEE.get r) r₀) r) :=
          congrArg (Register.SEE.set see) h
    _ = userContentOf (Register.SEE.set see (Register.SEE.set (Register.SEE.get r) r₀))
          (Register.SEE.set see r) := (userContentOf_set_see _ _ _).symm
    _ = userContentOf (Register.SEE.set see r₀) (Register.SEE.set see r) := by rw [hset]

theorem sysBaseline_writeX64 (r₀ r : Regs) (Rt : BitVec 5) (v : BitVec 64)
    (h : SysBaseline r₀ r) :
    SysBaseline r₀ (Forms.AddSubShift.writeX64 Rt v r) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  unfold SysBaseline at h ⊢
  unfold Forms.AddSubShift.writeX64
  split
  · exact h
  · exact userContentRegsEq_set_gpr h Rt.toNat v

theorem cfgAt_eq_of_regs_eq {s t : State} (h : t.regs = s.regs) (va : BitVec 64) :
    cfgAt t va = cfgAt s va := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  exact IsaWitness.Export.C2.cfgAtControlLocal s t va
    (fun l _ => by
      rw [h]
      exact hA.agree_of_frames (fp := []) (g := id) (fun _ => rfl) (fun _ hm => nomatch hm)
        s.regs l (List.mem_singleton_self l))

private theorem see_not_in_ctl : Loc.bInt .SEE ∉ ArchFacts.translationControlLocs := by
  decide

private theorem gpr_not_in_ctl (i : Fin 31) : Loc.gpr i ∉ ArchFacts.translationControlLocs := by
  revert i; decide

theorem cfgAt_set_see (s : State) (see : Int) (va : BitVec 64) :
    cfgAt { s with regs := Register.SEE.set see s.regs } va = cfgAt s va := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  have hdisj : ∀ l ∈ ArchFacts.translationControlLocs,
      ∀ w ∈ Forms.Impl.BtiStep.seeFootprint, w.overlaps l = false := by
    intro l hl w hw
    simp only [Forms.Impl.BtiStep.seeFootprint, List.mem_singleton] at hw
    subst hw
    cases h : (Loc.bInt .SEE).overlaps l
    · rfl
    · exfalso
      rcases Forms.TwoRun.overlaps_eq h with he | ⟨_, he, _⟩ | ⟨_, he, _⟩
      · exact see_not_in_ctl (he ▸ hl)
      · cases he
      · cases he
  exact IsaWitness.Export.C2.cfgAtControlLocal s { s with regs := Register.SEE.set see s.regs } va
    (fun l hl => hA.agree_of_frames (Forms.Impl.BtiStep.see_frames see)
      (fun w hw => hdisj l hl w hw) s.regs l (List.mem_singleton_self l))

theorem cfgAt_writeX64 (s : State) (Rt : BitVec 5) (v : BitVec 64) (va : BitVec 64) :
    cfgAt { s with regs := Forms.AddSubShift.writeX64 Rt v s.regs } va = cfgAt s va := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  have hdisj : ∀ l ∈ ArchFacts.translationControlLocs,
      ∀ w ∈ Forms.Impl.LdstKit.xFp Rt, w.overlaps l = false := fun l hl w hw =>
    Forms.TwoRun.xFp_misses (fun i e => gpr_not_in_ctl i (e ▸ hl)) w hw
  exact IsaWitness.Export.C2.cfgAtControlLocal s
    { s with regs := Forms.AddSubShift.writeX64 Rt v s.regs } va
    (fun l hl => hA.agree_of_frames (Forms.Impl.LdstKit.x_frames Rt v)
      (fun w hw => hdisj l hl w hw) s.regs l (List.mem_singleton_self l))

theorem loadTableInv_occIndep (r₀ : Regs) (pubMem : Nat → Prop) :
    SInvOccIndep (LoadTableInv r₀ pubMem) := by
  intro s f h
  refine ⟨?_, h.baseline, h.el20, h.mde, h.hde, h.tlbOff, h.rmeOff, h.memPrem, h.abortReady,
    h.noSPE, ?_⟩
  · intro va c acc hc a ha i hi
    exact h.tables va c acc
      ((cfgAt_eq_of_regs_eq (s := s) (t := { s with choiceOcc := f s.choiceOcc }) rfl va).symm.trans
        hc)
      a ha i hi
  · intro va₁ va₂ c₁ c₂ h₁ h₂
    exact h.eeUniform va₁ va₂ c₁ c₂
      ((cfgAt_eq_of_regs_eq (s := s) (t := { s with choiceOcc := f s.choiceOcc }) rfl
        va₁).symm.trans h₁)
      ((cfgAt_eq_of_regs_eq (s := s) (t := { s with choiceOcc := f s.choiceOcc }) rfl
        va₂).symm.trans h₂)

theorem loadTableInv_see (r₀ : Regs) (pubMem : Nat → Prop) (see : Int) (s : State)
    (h : LoadTableInv r₀ pubMem s) :
    LoadTableInv r₀ pubMem { s with regs := Register.SEE.set see s.regs } where
  tables := fun va c acc hc a ha i hi =>
    h.tables va c acc ((cfgAt_set_see s see va).symm.trans hc) a ha i hi
  baseline := sysBaseline_see r₀ s.regs see h.baseline
  el20 := h.el20
  mde := h.mde
  hde := h.hde
  tlbOff := h.tlbOff
  rmeOff := h.rmeOff
  memPrem := h.memPrem
  abortReady := h.abortReady
  noSPE := h.noSPE
  eeUniform := fun va₁ va₂ c₁ c₂ h₁ h₂ =>
    h.eeUniform va₁ va₂ c₁ c₂
      ((cfgAt_set_see s see va₁).symm.trans h₁)
      ((cfgAt_set_see s see va₂).symm.trans h₂)

private theorem sp_not_in_ctl : Loc.field .SP_EL0 ∉ ArchFacts.translationControlLocs := by
  decide

theorem sysBaseline_setSP (r₀ r : Regs) (v : BitVec 64) (h : SysBaseline r₀ r) :
    SysBaseline r₀ { r with SP_EL0 := v } := by
  unfold SysBaseline UserContentRegsEq at h ⊢
  have h1 := congrArg (fun q : Regs => { q with SP_EL0 := v }) h
  simpa [userContentOf, Register.SEE, Register.TPIDR_EL0, Register.TPIDR2_EL0,
    Register.SPSR_EL1, Register.SPSR_EL2] using h1

theorem cfgAt_setSP (s : State) (v : BitVec 64) (va : BitVec 64) :
    cfgAt { s with regs := { s.regs with SP_EL0 := v } } va = cfgAt s va := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  have hfr : Footprint.Frames ([Loc.field .SP_EL0] : Footprint)
      (fun r : Regs => { r with SP_EL0 := v }) := Forms.Impl.LdstKit.sp_frames v
  have hdisj : ∀ l ∈ ArchFacts.translationControlLocs,
      ∀ w ∈ ([Loc.field .SP_EL0] : Footprint), w.overlaps l = false := by
    intro l hl w hw
    simp only [List.mem_singleton] at hw; subst hw
    cases h : (Loc.field .SP_EL0).overlaps l
    · rfl
    · exfalso
      rcases Forms.TwoRun.overlaps_eq h with he | ⟨_, he, _⟩ | ⟨_, he, _⟩
      · exact sp_not_in_ctl (he ▸ hl)
      · cases he
      · cases he
  exact IsaWitness.Export.C2.cfgAtControlLocal s { s with regs := { s.regs with SP_EL0 := v } } va
    (fun l hl => hA.agree_of_frames hfr (fun w hw => hdisj l hl w hw)
      s.regs l (List.mem_singleton_self l))

theorem loadTableInv_setSP (r₀ : Regs) (pubMem : Nat → Prop) (v : BitVec 64) (s : State)
    (h : LoadTableInv r₀ pubMem s) :
    LoadTableInv r₀ pubMem { s with regs := { s.regs with SP_EL0 := v } } where
  tables := fun va c acc hc a ha i hi =>
    h.tables va c acc ((cfgAt_setSP s v va).symm.trans hc) a ha i hi
  baseline := sysBaseline_setSP r₀ s.regs v h.baseline
  el20 := h.el20
  mde := h.mde
  hde := h.hde
  tlbOff := h.tlbOff
  rmeOff := h.rmeOff
  memPrem := h.memPrem
  abortReady := h.abortReady
  noSPE := h.noSPE
  eeUniform := fun va₁ va₂ c₁ c₂ h₁ h₂ =>
    h.eeUniform va₁ va₂ c₁ c₂
      ((cfgAt_setSP s v va₁).symm.trans h₁)
      ((cfgAt_setSP s v va₂).symm.trans h₂)

theorem loadTableInv_writeX64 (r₀ : Regs) (pubMem : Nat → Prop) (Rt : BitVec 5) (v : BitVec 64)
    (s : State) (h : LoadTableInv r₀ pubMem s) :
    LoadTableInv r₀ pubMem { s with regs := Forms.AddSubShift.writeX64 Rt v s.regs } where
  tables := fun va c acc hc a ha i hi =>
    h.tables va c acc ((cfgAt_writeX64 s Rt v va).symm.trans hc) a ha i hi
  baseline := sysBaseline_writeX64 r₀ s.regs Rt v h.baseline
  el20 := h.el20
  mde := by unfold Forms.AddSubShift.writeX64; split <;> exact h.mde
  hde := by unfold Forms.AddSubShift.writeX64; split <;> exact h.hde
  tlbOff := by unfold Forms.AddSubShift.writeX64; split <;> exact h.tlbOff
  rmeOff := by unfold Forms.AddSubShift.writeX64; split <;> exact h.rmeOff
  memPrem := h.memPrem
  abortReady := h.abortReady
  noSPE := by unfold Forms.AddSubShift.writeX64; split <;> exact h.noSPE
  eeUniform := fun va₁ va₂ c₁ c₂ h₁ h₂ =>
    h.eeUniform va₁ va₂ c₁ c₂
      ((cfgAt_writeX64 s Rt v va₁).symm.trans h₁)
      ((cfgAt_writeX64 s Rt v va₂).symm.trans h₂)

theorem loadTableInv_of_regs_mem_eq {r₀ : Regs} {pubMem : Nat → Prop} {s t : State}
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) (h : LoadTableInv r₀ pubMem s) :
    LoadTableInv r₀ pubMem t where
  tables := fun va c acc hc a ha i hi =>
    h.tables va c acc ((cfgAt_eq_of_regs_eq hr va).symm.trans hc) a
      (by unfold memOf at ha ⊢; rw [← hm]; exact ha) i hi
  baseline := hr ▸ h.baseline
  el20 := h.el20
  mde := hr ▸ h.mde
  hde := hr ▸ h.hde
  tlbOff := hr ▸ h.tlbOff
  rmeOff := hr ▸ h.rmeOff
  memPrem := h.memPrem
  abortReady := h.abortReady
  noSPE := hr ▸ h.noSPE
  eeUniform := fun va₁ va₂ c₁ c₂ h₁ h₂ =>
    h.eeUniform va₁ va₂ c₁ c₂
      ((cfgAt_eq_of_regs_eq hr va₁).symm.trans h₁)
      ((cfgAt_eq_of_regs_eq hr va₂).symm.trans h₂)

theorem loadTableInv_applyUpdate {r₀ : Regs} {pubMem : Nat → Prop} {s : State}
    {va₀ : BitVec 64} {c₀ : Cfg} {acc₀ : Access} {alt : Alt}
    (hcfg : cfgAt s va₀ = some c₀)
    (halt : alt ∈ (translate c₀ (memOf s) acc₀ va₀).alts)
    (h : LoadTableInv r₀ pubMem s) :
    LoadTableInv r₀ pubMem { s with mem := applyUpdate c₀.ee s.mem alt.update } where
  tables := tablesPublic_applyUpdate halt (fun va c hc => h.eeUniform va va₀ c c₀ hc hcfg) h.tables
  baseline := h.baseline
  el20 := h.el20
  mde := h.mde
  hde := h.hde
  tlbOff := h.tlbOff
  rmeOff := h.rmeOff
  memPrem := h.memPrem
  abortReady := h.abortReady
  noSPE := h.noSPE
  eeUniform := fun va₁ va₂ c₁ c₂ h₁ h₂ =>
    h.eeUniform va₁ va₂ c₁ c₂
      ((cfgAt_with_mem s _ va₁).symm.trans h₁)
      ((cfgAt_with_mem s _ va₂).symm.trans h₂)

/-! ## `accGPR0` satisfies `DataLoadAcc` and `.AccessType_GPR` -/

theorem accGPR0_load_dataLoadAcc (tag : Bool) (D : AccessDescriptor) (r : Regs) :
    DataLoadAcc (Mem.accGPR0 .MemOp_LOAD false false tag D r) ∧
    (Mem.accGPR0 .MemOp_LOAD false false tag D r).acctype = .AccessType_GPR := by
  refine ⟨?_, rfl⟩
  exact ⟨Or.inl rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

/-! ## Discharged `SPairAtE` for aligned EL0 GPR `Mem_read` (both normal and fault branches) -/

/-! ## Non-vacuity witness: distinct secret in `X0` -/

/-- Concrete non-vacuity witness: for any state `s` satisfying `NoBti s.regs ∧ LoadTableInv s.regs
pubMem s`, changing secret register `X0` (not in `pub`) produces a distinct state `s'` (`s'.regs ≠
s.regs`) with `SLow ⟨aluLab pub pubMem, LoadTableInv s.regs pubMem⟩ s s'`. -/
theorem loadTableInv_distinct_secret_witness {pub : List Loc} {pubMem : Nat → Prop}
    (hx0 : Loc.gpr ⟨0, by omega⟩ ∉ pub)
    (s : State) (hbti : NoBti s.regs) (hlt : LoadTableInv s.regs pubMem s) :
    ∃ s' : State, s'.regs ≠ s.regs ∧
      SLow ⟨aluLab pub pubMem, LoadTableInv s.regs pubMem⟩ s s' := by
  let v' : BitVec 64 := s.regs.gpr[0] ^^^ 1#64
  let r' : Regs := Forms.AddSubShift.writeX64 0#5 v' s.regs
  let s' : State := { s with regs := r' }
  have hvne : v' ≠ s.regs.gpr[0] := by
    intro h
    have h0 := congrArg (fun b : BitVec 64 => b.getLsbD 0) h
    simp only [v', BitVec.getLsbD_xor] at h0
    cases s.regs.gpr[0].getLsbD 0 <;> simp at h0
  have hne : s'.regs ≠ s.regs := by
    intro h
    have h0 := congrArg (fun q : Regs => q.gpr[0]) h
    simp only [s', r', Forms.AddSubShift.writeX64] at h0
    exact hvne (by simpa using h0)
  have hfr : (Forms.Impl.LdstKit.xFp 0#5).Frames (Forms.AddSubShift.writeX64 0#5 v') :=
    Forms.Impl.LdstKit.x_frames 0#5 v'
  have hdisj : ∀ l ∈ pub, ∀ w ∈ Forms.Impl.LdstKit.xFp 0#5, w.overlaps l = false := by
    intro l hl w hw
    have hweq : w = Loc.gpr ⟨0, by omega⟩ := by
      have : Forms.Impl.LdstKit.xFp 0#5 = [Loc.gpr ⟨0, by omega⟩] := by decide
      rw [this, List.mem_singleton] at hw
      exact hw
    subst hweq
    cases h : (Loc.gpr ⟨0, by omega⟩).overlaps l
    · rfl
    · exfalso
      rcases Forms.TwoRun.overlaps_eq h with he | ⟨_, he, _⟩ | ⟨_, he, _⟩
      · exact hx0 (he ▸ hl)
      · cases he
      · cases he
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  have hregs : Agree pub s.regs s'.regs := fun l hl =>
    hA.agree_of_frames hfr (fun w hw => hdisj l hl w hw) s.regs l (List.mem_singleton_self l)
  have hbti' : NoBti s'.regs := by
    have hxb : ∀ w ∈ Forms.Impl.LdstKit.xFp 0#5, ∀ l ∈ Forms.Impl.BtiStep.btiReads,
        w.overlaps l = false := by decide
    exact Forms.TwoRun.noBti_frames hfr hxb hbti
  have hlt' : LoadTableInv s.regs pubMem s' :=
    loadTableInv_writeX64 s.regs pubMem 0#5 v' s hlt
  exact ⟨s', hne, ⟨⟨hregs, rfl, rfl, fun _ _ => rfl, hbti, hbti'⟩, hlt, hlt'⟩⟩

end IsaWitness.Release.TwoRun
