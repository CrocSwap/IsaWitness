/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.T3NFrame
public import IsaWitness.Release.Export.T3NLaunchMem
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.T3NLaunch
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.L6Retry
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Std.Cycle.InstrFrame
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000

structure Page (s : State) : Prop where
  same : s.mem = launch.mem
  cfg : ∀ v, cfgAt s v = cfgAt launch v

theorem Page.reset {s : State} (p : Page s) : Page (seeReset s) :=
  ⟨p.same, fun v => (cfgAt_of_agree (a := s) (b := seeReset s)
    (agree_seeReset see_rebuildLocs s) v).trans (p.cfg v)⟩

theorem Page.after {s t : State} (p : Page s) (h : Carry s t) : Page t :=
  ⟨h.mem.trans p.same, fun v =>
    (cfgAt_of_agree (a := seeReset s) (b := t) h.ctrl v).trans (p.reset.cfg v)⟩

theorem Page.guard {s : State} (p : Page s) (v : BitVec 64) :
    el0ReadByte? s v = el0ReadByte? launch v := by
  unfold el0ReadByte? memOf
  rw [p.cfg,p.same]

theorem Page.fetch {s : State} (p : Page s) (v : BitVec 64) :
    fetchWord? s v = fetchWord? launch v := by
  have hm : memOf s = memOf launch := by unfold memOf; rw [p.same]
  simp only [fetchWord?, el0FetchByte?, p.cfg, hm, p.same]

def mapped (v : BitVec 64) (a : Nat) : Bool :=
  (cfgAt launch v).any fun c =>
    match okResult (translate c byte fetchAccess v) with
    | some (b,none) => b == a
    | _ => false

theorem checkEntry :
    mapped 0xffffe3b2e0c0#64 0x200c0 = true ∧
    mapped 0xffffe3b2e0c4#64 0x200c4 = true ∧
    mapped 0xffffe3b2e0c8#64 0x200c8 = true := by decide +kernel

theorem Page.noUpdate {s : State} (p : Page s)
    {real : Type} [SailReal real] {f : State} {c : Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} (B : Start real fullInventory s c acc w f)
    {a : Nat} (map : mapped s.regs._PC a = true) :
    NoUpdate (seeReset s) c acc := by
  haveI := IsaWitness.Export.S3Fetch.facts
  have h : InScope (seeReset s) (seeReset s).regs._PC acc c := by cases B.H.tr <;> assumption
  have cfg : cfgAt launch s.regs._PC = some c := (p.reset.cfg _).symm.trans h.cfg
  unfold mapped at map
  rw [cfg] at map
  simp only [Option.any_some] at map
  have ok : okResult (translate c byte fetchAccess s.regs._PC) = some (a,none) := by
    split at map
    · rename_i b hb
      rw [beq_iff_eq.mp map] at hb
      exact hb
    · contradiction
  have m : memOf (seeReset s) = byte := by rw [← mem]; unfold memOf; rw [p.reset.same]
  obtain ⟨_,_,_,alts⟩ := IsaWitness.Cycle.Proof.L6.L3A.okResult_some ok
  intro alt ha
  rw [IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access B.H.hacc, m] at ha
  change alt ∈ (translate c byte fetchAccess s.regs._PC).alts at ha
  rw [alts, List.mem_singleton] at ha
  subst alt
  rfl
end IsaWitness.Release.Export.T3NLaunch
