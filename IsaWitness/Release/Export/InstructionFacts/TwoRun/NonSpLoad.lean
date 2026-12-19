/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecLdpXH
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedAlu
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.PipePair
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.TwoRunFacts
import IsaWitness.ModelIface.Core.Export.RealCarrier
public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.DecodePX
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface IsaWitness.ModelIface.Model IsaWitness.Release.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.Release.TwoRun.LdpScope IsaWitness.Release.Export.InstructionFacts.TwoRun
open IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
open IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset
open IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000
private def xx : Fields := ⟨1#1,0#7,3#5,1#5,2#5⟩
private def inputs : List Loc :=
  [.field .FeatureImpl, .field ._PC, .gpr ⟨1, by decide⟩, .bInt .SEE,
    .bInt .__supported_pa_size, .bInt .__block_bbm_implemented] ++
    Impl.LdstKit.sysReads ++ sysReadsNs ++ ArchFacts.translationControlLocs
private def stable (s : State) : Prop :=
  LdpScope (fun _ => True) 0#64 s ∧
  (∃ g b, s.regs = { piped.regs with gpr := g, bank_Int := b }) ∧
  Impl.Forms.AddSubShift.rd64 xx.Rn s.regs = 0#64
attribute [local instance] SveV1.stepSupplier
private theorem ur : UserReady form piped := by
  have u := mappedAlu.1.1
  refine ⟨u.el0, u.aarch64, u.aa64el0, by decide +kernel, (fun _ hk => nomatch hk),
    u.noAArch32Above, mappedAlu.1.2.2.2.1, u.securityEncoding, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
    all_goals simp only [DebugResourcesWellFormed, DebugCountOk, PmuCountersWellFormed,
      PAMaxWellFormed, ZeroBlockWellFormed, BrbeRecordsWellFormed, RmeDependencies,
      Res0WalkWellFormed, MairEncodingsWellFormed, MairByteOk,
      GptConfigWellFormed, RealmEL2] <;> decide +kernel
private theorem loaded : stable piped := ⟨scope, ⟨_, _, rfl⟩, by decide +kernel⟩
private theorem walk (s t : State) (h : SLow ⟨aluLab inputs (fun _ => True), stable⟩ s t) :
    WalkRegsEqHDE s.regs t.regs := by
  obtain ⟨g,b,hs⟩ := h.2.1.2.1
  obtain ⟨g',b',ht⟩ := h.2.2.2.1
  apply walkRegsEqHDE_of_walkRegsEq
  have hi (k : Bank_Int) (hk : inWalkBankInt k = true) : s.regs.bank_Int k = t.regs.bank_Int k := by
    have hm : Loc.bInt k ∈ inputs := by
      cases k <;> first | contradiction | decide
    have hp := congrArg (fun q : Regs => q.bank_Int k) (h.1.regs _ hm)
    simpa [Loc.copy] using hp
  rw [hs, ht] at hi ⊢
  exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, hi, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
private theorem write (d : BitVec 5) (hd : d.toNat ≠ 1) (v : BitVec 64) (s : State) (h : stable s) :
    stable { s with regs := Impl.Forms.AddSubShift.writeX64 d v s.regs } := by
  refine ⟨ldpScope_writeX64 _ _ h.1, ?_, ?_⟩
  · obtain ⟨g,b,hs⟩ := h.2.1
    dsimp only
    rw [hs]
    unfold Impl.Forms.AddSubShift.writeX64
    split <;> exact ⟨_, _, rfl⟩
  · have hx := h.2.2
    simp [Impl.Forms.AddSubShift.rd64, xx, Impl.Forms.AddSubShift.writeX64] at hx ⊢
    split <;> simp [hd, hx]

private theorem quiet (s : State) (h : stable s) :
    Register.SPESampleInFlight.get s.regs = false := by
  obtain ⟨g,b,hs⟩ := h.2.1
  rw [hs]
  exact (by decide +kernel : Register.SPESampleInFlight.get piped.regs = false)

export _root_.IsaWitness.Release.TwoRun.DecodePX (sldpOffset_decode_pair_at_ns_PX)

theorem nonSpInput : ModelFacts.Model.LocFrame.Alg.Facts ∧ ∃ er : Event → Event,
    data.Step ∧ ∃ (pub : List Loc) (pubMem : Nat → Prop) (sinv : State → Prop)
    (Err : State → State → Prop),
    (∀ t t', SLow ⟨aluLab pub pubMem, sinv⟩ t t' → Err t t') ∧
    Loc.field .FeatureImpl ∈ pub ∧ (∀ l ∈ sysReadsNs, l ∈ pub) ∧
    SpeIdle ⟨aluLab pub pubMem, sinv⟩ ∧
    (∀ s, sinv s → featureAt s.regs .FEAT_LSE2 = true) ∧
    ∃ P : Regs → Prop, (∀ s, sinv s → P s.regs) ∧ SInvOccIndep sinv ∧
    (∀ s, sinv s → sinv { s with regs := Register.SEE.set form.seeIndex s.regs }) ∧
    (∀ s, sinv s → Register.SPESampleInFlight.get s.regs = true →
      sinv { s with regs := Impl.LdstKit.speGPR s.regs }) ∧
    ∃ real : Type, Exists fun [SailReal real] => ∃ x : Fields,
    (∀ (va : BitVec 64) (acc : AccessDescriptor),
      (∃ D r, acc = Impl.Mem.accGPR0 .MemOp_LOAD false false (tc x) D r ∧ P r) →
      ∀ s s' : State, SLow ⟨aluLab pub pubMem, sinv⟩ s s' →
        va = (if x.Rn.toNat = 31 then s.regs.SP_EL0 else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) +
          offset x →
        SPairAtE er Err ⟨aluLab pub pubMem, sinv⟩ (fun _ _ => True)
          (Call.mem (Mem.Call.readP va (Impl.LdstKit.pbytes2 (dsz x)) acc true)).run
          (Call.mem (Mem.Call.readP va (Impl.LdstKit.pbytes2 (dsz x)) acc true)).run s s') ∧
    x.Rn.toNat ≠ 31 ∧ (∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) ∧
    (∀ v s, sinv s → sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt v s.regs }) ∧
    (∀ v s, sinv s → sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt2 v s.regs }) ∧
    ∃ (_pc : Int) (s s' : State), UserReady form s ∧ UserReady form s' ∧
      SLow ⟨aluLab pub pubMem, sinv⟩ s s' := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  have ha : ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  have same (s t : State) (hr : t.regs = s.regs) (hm : t.mem = s.mem) (h : stable s) :
      stable t := ⟨ldpScope_regs_mem hr hm h.1, by rw [hr]; exact h.2.1, hr.symm ▸ h.2.2⟩
  have hb : NoBti piped.regs := by
    intro s hs
    unfold btiFault
    rw [hs]
    decide +kernel
  refine ⟨ha, eraseValue, IsaWitness.Release.FormsStep.LoadStorePair.step_LdpOffset,
    inputs, fun _ => True, stable, FaultPostRel (fun _ => True),
    fun _ _ h => faultPostRel_of_slow h, by decide,
    fun _ h => List.mem_append_left _ (List.mem_append_right _ h),
    Or.inr quiet, fun _ h => h.1.1.memPrem.lse2, AccRegsOk, fun _ h => h.1.2.1,
    fun s _ h => same s _ rfl rfl h, ?_,
    fun s h hs => absurd hs (by rw [quiet s h]; decide), R, inst, xx, ?_, by decide,
    fun _ => (by decide : Loc.gpr ⟨1, by decide⟩ ∈ inputs),
    write _ (by decide), write _ (by decide),
    0, piped, piped, ur, ur, ⟨?_, rfl, rfl, fun _ _ => rfl, hb, hb⟩, loaded, loaded⟩
  · intro s h
    refine ⟨ldpScope_see _ h.1, ?_, h.2.2⟩
    obtain ⟨g,b,hs⟩ := h.2.1
    dsimp only
    rw [hs]
    exact ⟨_, _, rfl⟩
  · intro va acc hacc s t h hv
    have hv0 : va = 0#64 := by
      rw [hv, ite_eq_right (by decide : xx.Rn.toNat ≠ 31), h.2.1.2.2]
      decide
    rw [hv0]
    exact memReadP_spairAtE_dischargedWH (fun _ h => h.1.1) walk same
      (fun _ _ _ _ _ h hc hw hm => ⟨ldpScope_applyUpdate hc hw hm h.1, h.2⟩)
      (fun _ h => List.mem_append_right _ h) 0 16 true (Or.inr rfl) acc hacc h
      h.2.1.1.2.2 h.2.2.1.2.2
  · exact fun l _ => ha.agree_of_frames (fp := []) (g := id) (fun _ => rfl)
      (fun _ h => nomatch h) piped.regs l (List.mem_singleton_self l)

end IsaWitness.Release.Export.InstructionFacts.TwoRun.DecodePX
