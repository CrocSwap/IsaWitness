/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CT0RetCard
public import IsaWitness.Release.TwoRun.SBridge
public import IsaWitness.Release.Export.LtbCt0Witness

/-!
# `IsaWitness.Release.Export.CT0NsCard`: carrying `NonSecureCycle` through CT0 words (D2122 T6 (2c))

Card-vocabulary pieces for carrying the chip's `NonSecureCycle` (RME off, EL3 present,
`SCR_EL3.NS` set) through the CT0 word steps. It reads only `FeatureImpl` and `SCR_EL3`.
* `nonSecure_seeSet`, `nonSecure_writeX64`: the `SEE` write and an X-register write keep it.
* `nonSecure_retFrame`: a RET step's frame keeps it (`retFp` misses `SCR_EL3`).
* `aluStepInv_and`: `CT0AluCard.AluStepInv` is closed under conjunction with an invariant kept
  by the `SEE` write and the destination write (`Release.TwoRun.AluWord.AluStepInv.and`).
* `spairM_diag_ok`, `spairM_diag_err`: an `SPairM` read on the pair `(s, s)` (`slow_refl`): from
  a start state in the label, every ok result is in the success label and every error state in the
  error label. With a word card instantiated at `I ∧ NonSecureCycle`, these give the single-run
  keep of `NonSecureCycle` on ok and error runs.
Not a CT0 claim.
-/

@[expose] public section
namespace IsaWitness.Release.Export.CT0NsCard
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Forms IsaWitness.Forms.TwoRun
set_option autoImplicit false

theorem nonSecure_seeSet {r : Regs} (v : Int) (h : NonSecureCycle r) :
    NonSecureCycle (Register.SEE.set v r) := h

theorem nonSecure_writeX64 {r : Regs} (d : BitVec 5) (v : BitVec 64) (h : NonSecureCycle r) :
    NonSecureCycle (Impl.Forms.AddSubShift.writeX64 d v r) := by
  obtain ⟨g, hg⟩ := CT0AluCard.writeX64_eq d v r
  rw [hg]; exact h

theorem nonSecure_retFrame {s t : State} (hf : CT0RetCard.RetFrame s t)
    (h : NonSecureCycle s.regs) : NonSecureCycle t.regs := by
  have eF := CT0RetCard.retFrame_featureAt hf
  have eS := CT0RetCard.retFrame_bank64 hf .SCR_EL3 (by decide)
  obtain ⟨a, b, c⟩ := h
  refine ⟨(eF _).trans a, ?_, ?_⟩
  · simpa only [haveEL, eF] using b
  · simpa only [Register.SCR_EL3, Regs.ref_BitVec_64, eS] using c

theorem aluStepInv_and {I J : State → Prop} {d : BitVec 5} (hI : CT0AluCard.AluStepInv I d)
    (occ : SInvOccIndep J)
    (see : ∀ (v : Int) (s : State), J s → J { s with regs := Register.SEE.set v s.regs })
    (wx : ∀ (v : BitVec 64) (s : State), J s →
      J { s with regs := Impl.Forms.AddSubShift.writeX64 d v s.regs }) :
    CT0AluCard.AluStepInv (fun s => I s ∧ J s) d :=
  CT0AluCard.AluStepInv.ofInt (IsaWitness.Release.TwoRun.AluWord.AluStepInv.and hI.toInt occ see wx)

theorem spairM_diag_ok {ε α : Type} {er : Event → Event} {S Se S' : SLab}
    {V : α → α → Prop} {m : EStateM ε State α}
    {s t : State} {a : α}
    (h : SPairM er S Se S' V m m) (hi : S.lab.inv s.regs) (hs : S.sinv s)
    (hr : m s = .ok a t) : S'.sinv t := by
  have hp := h s s (IsaWitness.Release.TwoRun.slow_refl hi hs)
  unfold SPairAt at hp
  rw [hr] at hp
  exact hp.2.2.2.1

theorem spairM_diag_err {ε α : Type} {er : Event → Event} {S Se S' : SLab}
    {V : α → α → Prop} {m : EStateM ε State α}
    {s t : State} {e : ε}
    (h : SPairM er S Se S' V m m) (hi : S.lab.inv s.regs) (hs : S.sinv s)
    (hr : m s = .error e t) : Se.sinv t := by
  have hp := h s s (IsaWitness.Release.TwoRun.slow_refl hi hs)
  unfold SPairAt at hp
  rw [hr] at hp
  exact hp.2.2.2.1

/-! ### D2049 witnesses -/

open IsaWitness.Release.Export.LtbCt0Witness

theorem nonSecure_seeSet_witness : ∃ (r : Regs) (_v : Int), NonSecureCycle r :=
  ⟨_, 0, (chip true).nonSecure⟩

theorem nonSecure_writeX64_witness :
    ∃ (r : Regs) (_d : BitVec 5) (_v : BitVec 64), NonSecureCycle r :=
  ⟨_, 0, 0, (chip true).nonSecure⟩

open IsaWitness.Release.TwoRun.RetWordWitness in
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal in
/-- A real RET-step frame from `stK true` (the SEE reset to `st0 true`), with the chip's
`NonSecureCycle` there. -/
theorem nonSecure_retFrame_witness :
    ∃ s t, CT0RetCard.RetFrame s t ∧ NonSecureCycle s.regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
  refine ⟨stK true, st0 true, ⟨?_, ?_, ?_⟩, (chip true).nonSecure⟩
  · dsimp only [st0]
  · dsimp only [st0]
    exact IsaWitness.ModelIface.Step.Export.GprsScope.stepReady_See _ (-1) (retBase_stK true).1
  · dsimp only [st0]
    exact RestoreComposeMono.Facts.restore_frame_mono
      (A := [.bInt .SEE]) (by decide)
      (IsaWitness.Release.Export.CycleKeepsUser.seeSet_restore (-1) _)

/-- `AluBase` with `NonSecureCycle`: the internal ALU invariant record and its closure facts. -/
theorem aluStepInv_and_witness :
    ∃ (I J : State → Prop) (d : BitVec 5), CT0AluCard.AluStepInv I d ∧ SInvOccIndep J ∧
      (∀ (v : Int) (s : State), J s → J { s with regs := Register.SEE.set v s.regs }) ∧
      ∀ (v : BitVec 64) (s : State), J s →
        J { s with regs := Impl.Forms.AddSubShift.writeX64 d v s.regs } :=
  ⟨_, fun s => NonSecureCycle s.regs, 0,
    CT0AluCard.AluStepInv.ofInt (IsaWitness.Release.TwoRun.AluWord.aluBase_stepInv 0),
    fun _ _ h => h, fun v _ h => nonSecure_seeSet v h, fun v _ h => nonSecure_writeX64 _ v h⟩

/-- The trivial label (no public locations, every state). -/
def trivLab : SLab := ⟨⟨[], fun _ => True, fun _ => True⟩, fun _ => True⟩

theorem spairM_diag_ok_witness :
    ∃ (ε α : Type) (er : Event → Event) (S Se S' : SLab) (V : α → α → Prop)
      (m : EStateM ε State α) (s t : State) (a : α),
      SPairM er S Se S' V m m ∧ S.lab.inv s.regs ∧ S.sinv s ∧ m s = .ok a t :=
  ⟨Unit, Unit, id, trivLab, trivLab, trivLab, Eq, pure (), stK true, stK true, (),
    fun _ _ h => SPairAt.pure rfl h, trivial, trivial, rfl⟩

theorem spairM_diag_err_witness :
    ∃ (ε α : Type) (er : Event → Event) (S Se S' : SLab) (V : α → α → Prop)
      (m : EStateM ε State α) (s t : State) (e : ε),
      SPairM er S Se S' V m m ∧ S.lab.inv s.regs ∧ S.sinv s ∧ m s = .error e t :=
  ⟨Unit, Unit, id, trivLab, trivLab, trivLab, Eq, throw (), stK true, stK true, (),
    fun _ _ h => ⟨rfl, SameObs.nil rfl rfl, h⟩, trivial, trivial, rfl⟩

end IsaWitness.Release.Export.CT0NsCard
