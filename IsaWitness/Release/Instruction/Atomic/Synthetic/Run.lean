/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.AtomicCasAligned
public import IsaWitness.Release.Instruction.Atomic.Synthetic.ReadMap
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Entry
public import IsaWitness.Release.Instruction.Atomic.AtomicMappedRun
import IsaWitness.ModelIface.Arch.Export.ArchFacts

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store.Atomic
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config okAt)
namespace IsaWitness.Release.Instruction.Atomic.Synthetic
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000

theorem scope : InScope st 0#64 mappedCas config where
  cfg := by rfl
  el0 := mappedCasScope.el0
  nonsecure := mappedCasScope.nonsecure
  kind := .inl rfl
  plain := mappedCasScope.plain
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := user.aa64el0
  noA32 := user.noAArch32Above
  curSS := by rfl
  noSPE := rfl
  debugQuiet := by
    have h : runVal (AArch64_GenerateDebugExceptions ()) st = some true ∨
        runVal (AArch64_GenerateDebugExceptions ()) st = some false := by decide +kernel
    refine ⟨?_, by decide +kernel⟩
    rcases h with h | h
    · exact ⟨true, h, .inr (by decide +kernel)⟩
    · exact ⟨false, h, .inl rfl⟩
  descMem := by
    intro a ha i hi
    have b := dataBacked.walkBacked 0#64 config (by rfl) (accessOf mappedCas true) rfl a ha i hi
    simpa [BackedRam, isMMIO, Bool.or_eq_true] using b

theorem leaf {alt : Alt}
    (ha : alt ∈ (translate config (memOf st) (accessOf mappedCas true) 0#64).alts) :
    (∃ a g p, alt.outcome = .ok 0x20000 a g p) ∧ alt.update = none := by
  rw [mem] at ha
  have chk : (translate config byte (accessOf mappedCas true) 0#64).alts.all
      okAt = true := by decide +kernel
  have ok := List.all_eq_true.mp chk alt ha
  unfold okAt at ok
  split at ok
  · rename_i pa a g p e
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at ok
    exact ⟨⟨a, g, p, by rw [e, ok.1]⟩, ok.2⟩
  · cases ok

theorem chunks : ∀ alt ∈
    (translate config (memOf st) (accessOf mappedCas true) 0#64).alts,
    ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
      DataChunk (applyUpdate config.ee st.mem alt.update) pa 1 := by
  intro alt ha
  obtain ⟨⟨a,g,p,ok⟩, hu⟩ := leaf ha
  refine ⟨_, _, _, _, ok, by decide +kernel, ?_⟩
  intro i hi
  rw [hu, applyUpdate]
  exact ⟨byte (0x20000 + i), (lookup _).trans (ite_eq_left ((in_ram _).mpr (by omega)))⟩

theorem failedCompare :
    ∃ t, (Mem.Call.atomic 0#64 1#8 2#8 mappedCas).run st = .ok 0#8 t ∧
      AtomicPost (n := 1) config 0#64 mappedCas 1#8 2#8 st 0#8 t := by
  have atom : AtomicAcc mappedCas := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨v,t,hr,post⟩ :=
    IsaWitness.ModelIface.Arch.Export.UserAtomicPlan.atomic_effects (n := 1) 1#8 2#8
      scope atom (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (.inl rfl) (by decide +kernel) chunks
  have hv : v = 0#8 := by
    obtain ⟨alt,ha,pa,a,g,p,ok,vals,_⟩ := post
    obtain ⟨⟨_,_,_,ho⟩,hu⟩ := leaf ha
    rw [ho] at ok
    cases ok
    have h := vals 0 (by decide)
    rw [hu, applyUpdate, lookup, ite_eq_left ((in_ram _).mpr (by decide))] at h
    simpa [byte, word] using (Option.some.inj h).symm
  subst v
  exact ⟨t, hr, post⟩

end IsaWitness.Release.Instruction.Atomic.Synthetic
