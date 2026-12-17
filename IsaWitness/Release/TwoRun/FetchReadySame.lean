/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleFetchPair
public import IsaWitness.ModelIface.Arch.Export.L6Async
public import IsaWitness.Release.Export.WalkCongr

/-!
# `Release.TwoRun.FetchReadySame`: `FetchReady` depends on registers and memory only (D2122 T6)

`fetchReady_same_regs_mem`: `FetchReady pubMem` carries from `s` to any `t` with the same
registers and memory, whatever its choice state. `FetchReady` names the access descriptor
`ifetchAcc s`, which draws its unused fields from the oracle; the translation scope fixes the
fields the fetch uses (`fetchAcc_of_scope`), so a different draw gives the same scope. The
`TakePendingInterrupts` poll of a cycle changes only the choice occurrences, so a start label
carrying `FetchReady` meets `ct0V_chain_RE`'s `hsinvT`. This supersedes the remark in the CT0
card's `ltbS0` doc (`LessThanBit.CT0Card`) that `FetchReady` does not survive `choiceOcc`
changes; the card file stays unchanged until the next statement relock (reviewer-2 follow-up).
Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun.FetchReadySame
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs)
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]

private theorem walkRegsEq_fetchInstrRegs_none (r : Regs) :
    WalkRegsEq r (fetchInstrRegs r none) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  intro reg hreg
  have hne : reg ≠ .__InstructionStep := by
    intro h; subst h; exact absurd hreg (by decide)
  simp [fetchInstrRegs, Register.__InstructionStep, Register.BTypeCompatible, Regs.ref_Bool, hne]

/-- `ifetchAcc` does not see the fetch's register writes. -/
theorem ifetchAcc_fetchInstrRegs_none (t : State) :
    ifetchAcc { t with regs := fetchInstrRegs t.regs none } = ifetchAcc t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact (runVal_eq_of_walkCongr IsaWitness.Release.Export.WalkCongr.congrCreateAccDescIFetch_closed
    (samePub_of_sameNonReg (s1 := t) (s2 := { t with regs := fetchInstrRegs t.regs none })
      ⟨walkRegsEq_fetchInstrRegs_none t.regs, rfl⟩)).symm

/-- `FetchReady` carries to a state with the same registers and memory. -/
theorem fetchReady_same_regs_mem {pubMem : Nat → Prop} {s t : State}
    (hF : FetchReady pubMem s) (hr : t.regs = s.regs) (hm : t.mem = s.mem) :
    FetchReady pubMem t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hmo : memOf t = memOf s := by unfold memOf; rw [hm]
  have hcf : ∀ va, cfgAt { t with regs := fetchInstrRegs t.regs none } va =
      cfgAt { s with regs := fetchInstrRegs s.regs none } va := by
    intro va
    have hI := IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
        (hMF := inferInstance)
      { s with regs := fetchInstrRegs s.regs none } { t with regs := fetchInstrRegs t.regs none }
      va (by simp [hr])
    exact hI
  obtain ⟨acc, c, pa, upd, hacc, hty, hreg, hI, htr, hbytes⟩ := hF.inScope
  have hIt : InScope { t with regs := fetchInstrRegs t.regs none } t.regs._PC acc c := by
    have := IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem
      (hMF := inferInstance) hI
      (t := { t with regs := fetchInstrRegs t.regs none }) (by simp [hr]) (by simp [hm])
    rw [show t.regs._PC = s.regs._PC by rw [hr]]; exact this
  obtain ⟨a, ha, hacc', hIa⟩ := IsaWitness.ModelIface.Arch.L3A.fetchAcc_of_scope hacc hIt
  have hty' : a.acctype = .AccessType_IFETCH := by
    have h1 := congrArg Access.fetch hacc'
    have h2 : (accessOf acc true).fetch = true := by
      change (acc.acctype == .AccessType_IFETCH) = true; rw [hty]; rfl
    rw [h2] at h1
    change (a.acctype == .AccessType_IFETCH) = true at h1
    cases e : a.acctype <;> rw [e] at h1 <;> first | rfl | exact absurd h1 (by decide)
  refine {
    aligned := hr ▸ hF.aligned
    a64 := hr ▸ hF.a64
    legal := hr ▸ hF.legal
    el0 := hr ▸ hF.el0
    no32 := hr ▸ hF.no32
    secValid := hr ▸ hF.secValid
    nonSecure := hr ▸ hF.nonSecure
    ssOff := hr ▸ hF.ssOff
    mdeOff := hr ▸ hF.mdeOff
    hdeOff := hr ▸ hF.hdeOff
    tlbOff := hr ▸ hF.tlbOff
    rmeOff := hr ▸ hF.rmeOff
    lse2On := hr ▸ hF.lse2On
    tables := fun va c' acc' hc a' ha' i hi => by
      have hmo' : memOf { t with regs := fetchInstrRegs t.regs none } =
          memOf { s with regs := fetchInstrRegs s.regs none } := hmo
      rw [hcf] at hc
      rw [hmo'] at ha'
      exact hF.tables va c' acc' hc a' ha' i hi
    inScope := ⟨a, c, pa, upd, (ifetchAcc_fetchInstrRegs_none t).symm.trans ha, hty', hreg,
      hIa, by simpa [hmo, hr] using htr, by simpa [hm] using hbytes⟩ }

end IsaWitness.Release.TwoRun.FetchReadySame
