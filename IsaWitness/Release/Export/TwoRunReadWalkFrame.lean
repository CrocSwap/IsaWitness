/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.ReadWalks
public import IsaWitness.Cycle.Export.UserReadMap
import IsaWitness.Release.TwoRun.ReadWalkFrame
import IsaWitness.Release.TwoRun.CoreFrame
import IsaWitness.Release.Instruction.Atomic.Synthetic.Run
import IsaWitness.Release.Instruction.Atomic.ReadBytePA
import IsaWitness.Release.Export.UserWriteFaultExample
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Release.Instruction IsaWitness.Release.TwoRun
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
namespace IsaWitness.Release.Export.ReadWalkFrame
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

/-- A fetch or data-read sequence can update access flags even on fault. If the exit
keeps the translation controls and only these updates reach memory, every EL0 byte
view is unchanged, including an absent byte. -/
theorem el0ReadByte_eq {s t : State} (dis : ReadDescDisjoint s)
    (cfg : ∀ va, cfgAt t va = cfgAt s va) (walks : ReadWalks s t.mem) (x : BitVec 64) :
    el0ReadByte? t x = el0ReadByte? s x := by
  have h : ∀ va, cfgAt t va = cfgAt { s with mem := t.mem } va :=
    fun va => (cfg va).trans (cfgAt_eq_of_regs_eq (s := s) (t := { s with mem := t.mem })
      rfl va).symm
  exact (el0ReadByte?_congr h rfl x).trans ((TwoRun.ReadWalkFrame.chain dis walks).2 x)

open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config storeAcc)
open IsaWitness.Release.Export.UserFaultExamples (nextPage)

private def loadAcc : AccessDescriptor := { storeAcc with write := false, read := true }

private theorem loadScope : InScope st 4096#64 loadAcc config :=
  { nextPage with
    descMem := by
      intro a ha i hi
      have b := dataBacked.walkBacked 4096#64 config nextPage.cfg
        (accessOf loadAcc true) rfl a ha i hi
      simpa [Cycle.BackedRam, isMMIO, Bool.or_eq_true] using b }

private theorem mapped : ReadDescDisjoint st ∧ el0ReadByte? st 0#64 = some 0#8 := by
  obtain ⟨_, dis, _, _, addr, rfl⟩ := readablePage
  refine ⟨dis, ?_⟩
  rw [Atomic.el0ReadByte_of_pa dis addr (by decide +kernel), lookup,
    ite_eq_left ((in_ram 0x20000).mpr (by decide))]
  rfl

private theorem first {s : State} {va : BitVec 64} {c : Cfg} {a : Access} {alt : Alt}
    (cfg : cfgAt s va = some c) (read : a.write = false)
    (h : alt ∈ (translate c (memOf s) a va).alts) :
    ReadWalks s (applyUpdate c.ee s.mem alt.update) :=
  .step .start cfg read h

/-- An actual load walk faults on the next page while address zero remains mapped. -/
private theorem readFault :
    ∃ ad t, AArch64_TranslateAddress 4096#64 loadAcc true 1 st = .ok ad t ∧
      IsFault ad = true ∧ (∀ va, cfgAt t va = cfgAt st va) ∧ ReadWalks st t.mem := by
  obtain ⟨ad, t, run, alt, member, _, agree, frame, _⟩ :=
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts.translateAddress
      (hMF := inferInstance) loadScope (.inl rfl) true 1
  have noLeaf : (translate config (memOf st) (accessOf loadAcc true) 4096#64).leaf = none := by
    apply Option.isNone_iff_eq_none.mp
    rw [mem]
    decide +kernel
  unfold Translate.Proof.leafBase at frame
  rw [noLeaf] at frame
  refine ⟨ad, t, run, ?_, cfgAt_eq_of_regs_eq frame.1, ?_⟩
  · have faults :
        (translate config byte (accessOf loadAcc true) 4096#64).alts.all
          (fun a => match a.outcome with | .fault .. => true | _ => false) = true := by
      decide +kernel
    rw [mem] at member
    have bad := List.all_eq_true.mp faults alt member
    cases h : alt.outcome with
    | ok => rw [h] at bad; cases bad
    | fault k l =>
      rw [h] at agree
      unfold IsFault
      rw [show ad.fault.statuscode = k.code from agree.2.1]
      cases k <;> rfl
  · rw [frame.2.1]
    exact first loadScope.cfg (a := accessOf loadAcc true) rfl member

/-- One nonempty walk from the synthetic mapped state. This next-page fault
has no leaf. The general proof also covers alternatives with an AF update. -/
theorem inputs :
    ∃ s t : State, ReadDescDisjoint s ∧ (∀ va, cfgAt t va = cfgAt s va) ∧
      ReadWalks s t.mem := by
  obtain ⟨_, t, _, _, cfg, walks⟩ := readFault
  exact ⟨st, t, mapped.1, cfg, walks⟩

end IsaWitness.Release.Export.ReadWalkFrame
end
