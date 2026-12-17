/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SecKeep
public import IsaWitness.Release.Export.CodeFetchView
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.Release.Export.LtbCt0Ready
public import IsaWitness.Release.Export.LtbCt0View

/-!
# `IsaWitness.Release.Export.CT0FetchWord`: the fetched word at a fetch-ready state (D2122 T6 (2b))

At a state with `TwoRun.FetchReady` (the two-run fetch premise of the CT0 card's pre-fetch label)
whose PC holds code bytes in the EL0 view (`CodeFetchView.CodeAtPC`), every successful
`__FetchInstr` at the PC returns the A64 word of those bytes (`fetch_eq_of_fetchReady`).

`FetchReady.inScope` gives the fetch's translation scope at the fetch-register update
`fetchInstrRegs s.regs none`. That update changes no walk-read register (`WalkRegsEq`), so the
scope holds at `s` itself (`inScope_of_fetchInstrRegs_none`). With the rest of `FetchReady` this is
`S3Fetch.FetchScopeF`, and `S3Fetch.Facts.s4_fetchInstr_mapped` gives the fetch result. The model
classes are the closed ones (`SveV1Closed`). Not a CT0 claim.
-/

@[expose] public section
namespace IsaWitness.Release.Export.CT0FetchWord
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView
open IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.Release.Export.CodeFetchView
set_option autoImplicit false

private theorem walkRegsEq_fetchInstrRegs_none (r : Regs) :
    WalkRegsEq r (IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs r none) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  intro reg hreg
  have hne : reg ≠ .__InstructionStep := by
    intro h; subst h; exact absurd hreg (by decide)
  simp [IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs, Register.__InstructionStep,
    Register.BTypeCompatible, Regs.ref_Bool, hne]

/-- The fetch scope at the fetch-register update holds at the state itself. -/
private theorem inScope_of_fetchInstrRegs_none [IsaWitness.ModelIface.Step.StepFacts]
    {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}
    (hI : Translate.InScope
      { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } va acc c) :
    Translate.InScope s va acc c := by
  have hw := walkRegsEq_symm (walkRegsEq_fetchInstrRegs_none s.regs)
  have hs : SamePub (fun _ => True)
      { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } s :=
    samePub_of_sameNonReg ⟨hw, rfl⟩
  have hcfg : Translate.cfgAt s va =
      Translate.cfgAt
        { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } va :=
    IsaWitness.Release.TwoRun.cfgAt_eq_of_walkRegsEqHDE_closed (walkRegsEqHDE_of_walkRegsEq
      (walkRegsEq_fetchInstrRegs_none s.regs)) va
  have hrv := fun {α : Type} {m : SailM α} (hm : WalkCongr m) => runVal_eq_of_walkCongr hm hs
  refine {
    cfg := hcfg.trans hI.cfg
    el0 := hI.el0
    nonsecure := hI.nonsecure
    kind := hI.kind
    plain := hI.plain
    s1on := (hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_S1Enabled c.regime
      acc.acctype)).symm.trans hI.s1on
    execEL0 := hI.execEL0
    aarch64 := hI.aarch64
    aa64el0 := hI.aa64el0
    noA32 := hI.noA32
    curSS := (hrv (WalkCongrLeaf.ArmFull.Functions.CurrentSecurityState ())).symm.trans hI.curSS
    noSPE := hI.noSPE
    debugQuiet := by
      have hg := hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_GenerateDebugExceptions ())
      have hh := hrv (WalkCongrLeaf.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ())
      rw [← hg, ← hh]; exact hI.debugQuiet
    descMem := hI.descMem
  }

/-- **T6 (2b).** At a fetch-ready state whose PC holds code bytes `b0 … b3` in the EL0 view, every
successful fetch at the PC returns the A64 word of those bytes. -/
theorem fetch_eq_of_fetchReady {pubMem : Nat → Prop} {u t : State}
    {b0 b1 b2 b3 : BitVec 8} {f : __InstrEnc × BitVec 32}
    (hr : IsaWitness.Release.TwoRun.FetchReady pubMem u)
    (hc : CodeAtPC u u.regs._PC b0 b1 b2 b3)
    (hf : (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t) :
    f = (.__A64, codeWord b0 b1 b2 b3) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨acc, c, -, -, hacc, -, -, hin, -⟩ := hr.inScope
  have hsc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF u :=
    ⟨hr.el0, hr.a64, hr.legal, hr.aligned, hr.ssOff, acc, c, hacc,
      inScope_of_fetchInstrRegs_none hin⟩
  obtain ⟨t', ht⟩ := IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped
    (self := IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch) u hsc _ (fetchWord_of_code hc)
  rw [ht] at hf
  cases hf
  rfl

/-! ### D2049 witness -/

open IsaWitness.Release.Export.LtbCt0Witness in
/-- The hypotheses of `fetch_eq_of_fetchReady` hold together at the CT0 witness state `stK true`
(PC `0x80`, the card's first code word). -/
theorem fetch_eq_of_fetchReady_witness :
    ∃ (pubMem : Nat → Prop) (u t : State) (b0 b1 b2 b3 : BitVec 8)
      (f : __InstrEnc × BitVec 32),
      IsaWitness.Release.TwoRun.FetchReady pubMem u ∧ CodeAtPC u u.regs._PC b0 b1 b2 b3 ∧
        (__FetchInstr u.regs._PC : SailM (__InstrEnc × BitVec 32)) u = .ok f t := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hr := fetchReady_stK true (fun _ => True) (fun _ _ => trivial)
  have h0 := codeByte_stK true 0x80 (by decide) (by decide)
  have h1 := codeByte_stK true 0x81 (by decide) (by decide)
  have h2 := codeByte_stK true 0x82 (by decide) (by decide)
  have h3 := codeByte_stK true 0x83 (by decide) (by decide)
  have hc : CodeAtPC (stK true) (stK true).regs._PC (LtbWitness.pageByte 0x80)
      (LtbWitness.pageByte 0x81) (LtbWitness.pageByte 0x82) (LtbWitness.pageByte 0x83) := by
    rw [regs_stK, pc]
    exact ⟨h0.1, h1.1, h2.1, h3.1, h0.2, h1.2, h2.2, h3.2⟩
  obtain ⟨acc, c, -, -, hacc, -, -, hin, -⟩ := hr.inScope
  have hsc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (stK true) :=
    ⟨hr.el0, hr.a64, hr.legal, hr.aligned, hr.ssOff, acc, c, hacc,
      inScope_of_fetchInstrRegs_none hin⟩
  obtain ⟨t', ht⟩ := IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped
    (self := IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch) (stK true) hsc _
    (fetchWord_of_code hc)
  exact ⟨_, _, _, _, _, _, _, _, hr, hc, ht⟩

end IsaWitness.Release.Export.CT0FetchWord
