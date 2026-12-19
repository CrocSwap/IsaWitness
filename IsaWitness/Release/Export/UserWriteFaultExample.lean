/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserFaultExamples
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.Export.UserFaultExamples
open ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.ModelIface
open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config storeAcc)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
attribute [local instance] SveV1.stepSupplier

theorem nextPage : InScope st 4096#64 storeAcc config where
  cfg := rfl
  el0 := scope.el0
  nonsecure := scope.nonsecure
  kind := .inl rfl
  plain := scope.plain
  s1on := scope.s1on
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := user.aa64el0
  noA32 := user.noAArch32Above
  curSS := scope.curSS
  noSPE := rfl
  debugQuiet := scope.debugQuiet
  descMem := by
    intro a ha i hi
    have b := dataBacked.walkBacked 4096#64 config rfl (accessOf storeAcc true) rfl a ha i hi
    simpa [BackedRam, isMMIO, Bool.or_eq_true] using b

private def isFault (alt : Alt) : Bool :=
  match alt.outcome with
  | .fault .. => true
  | _ => false

/-- The first byte of the next virtual page has a nonempty set of fault outcomes. -/
theorem nextFault :
    let alts := (translate config (memOf st) (accessOf storeAcc true) 4096#64).alts
    alts.isEmpty = false ∧ ∀ alt ∈ alts, ∃ kind level, alt.outcome = .fault kind level := by
  rw [mem]
  have chk :
      let alts := (translate config byte (accessOf storeAcc true) 4096#64).alts
      alts.isEmpty = false ∧ alts.all isFault = true := by decide +kernel
  refine ⟨chk.1, ?_⟩
  intro alt ha
  have ok := List.all_eq_true.mp chk.2 alt ha
  unfold isFault at ok
  split at ok
  · exact ⟨_, _, by assumption⟩
  · cases ok

theorem writePair :
    ModelFacts.ForArch ∧ Step.StepFacts ∧ Arch.UserEntryVlow.Facts ∧
      Arch.UserEntryFlags.Facts ∧ Step.S3DataAbort.Facts ∧
      ∃ x s, ExecW x s ∧ ∃ (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Translate.Cfg),
        InScope s va acc c ∧
        (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) ∧
        ∃ aligned : Bool,
          (∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
            ∃ kind level, alt.outcome = .fault kind level) ∧
          (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ inQuantity16 va n ∧
          featureAt s.regs .FEAT_LSE2 = true ∧ featureAt s.regs .FEAT_MTE2 = false := by
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, st, st, entry,
    4096#64, 16, storeAcc, config, nextPage, .inl rfl, true, nextFault.2,
    .inr (.inr (.inr (.inr rfl))), by unfold inQuantity16; decide +kernel,
    by decide +kernel, by decide +kernel⟩

end IsaWitness.Release.Export.UserFaultExamples
