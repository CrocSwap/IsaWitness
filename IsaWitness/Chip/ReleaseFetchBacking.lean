/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.ReleaseRamReadBacking
public import IsaWitness.Std.UserView.Fetch.Internal.Fetch
public import IsaWitness.Std.UserView.Fetch.Internal.FetchBacking
public import IsaWitness.Std.UserView.Cycle.Internal.CycleSErrorAbort

import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.UserView.Cycle.Internal.CycleSError

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.Chip
open IsaWitness.Std (State)
open IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure.UserOnly

set_option autoImplicit false

/-- The release backing premise on each successful ordinary instruction-fetch payload. -/
def ReleaseFetchBacking (chip : ChipProfile) (s : State) (c : Cfg) : Prop :=
  ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
    ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
      ReleaseRamReadBacking chip {s with mem := applyUpdate c.ee s.mem alt.update} 4 pa

theorem releaseFetchBacking_iff (chip : ChipProfile) (s : State) (c : Cfg) :
    ReleaseFetchBacking chip s c ↔
      ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
          ReleaseRamReadBacking chip {s with mem := applyUpdate c.ee s.mem alt.update} 4 pa := Iff.rfl

private theorem noModelWindow_isMMIO_false (pa : Nat) (noDevice : ¬ ModelDeviceWindow pa) :
    isMMIO pa = false := by
  have windows := (outsideModelWindows_iff pa).2 noDevice
  unfold OutsideModelWindows at windows
  have gic : (pa / 65536 == ArmFull.Functions.GIC_BASE.toNat) = false := beq_eq_false_iff_ne.mpr windows.1
  have uart : (pa / 65536 == ArmFull.Functions.UART_BASE.toNat) = false := beq_eq_false_iff_ne.mpr windows.2
  simp only [isMMIO, Nat.shiftRight_eq_div_pow, Nat.reducePow, gic, uart, Bool.false_or]


/-- Under the approved IFETCH backing and the existing Normal memory
agreement, the absence of a word implies an actual translation fault. -/
theorem fetchNone_fault_of_releaseBacking {chip : ChipProfile} {s : State} {c : Cfg}
    (profile : RamAvoidsModelWindows chip) (scope : FetchScope s)
    (config : cfgAt s s.regs._PC = some c)
    (normal : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false)
    (backed : ReleaseFetchBacking chip s c) (absent : fetchWord? s s.regs._PC = none) :
    ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level := by
  intro alt member
  cases result : alt.outcome with
  | fault kind level => exact ⟨kind, level, rfl⟩
  | ok pa attrs nG gp =>
    have selected := fetchOk_unique_of_normal c (memOf s) s.regs._PC member result
      (normal alt member pa attrs nG gp result)
    let before : State := {s with mem := applyUpdate c.ee s.mem alt.update}
    have physical := (releaseRamReadBacking_iff chip before 4 pa).1
      ((releaseFetchBacking_iff chip s c).1 backed alt member pa attrs nG gp result)
    obtain ⟨word, found⟩ := fetchWord_of_readBacked s s.regs._PC c pa alt.update
      config scope.ready.aligned selected
      (fun i valid => noModelWindow_isMMIO_false _ (profile _ (physical.1 i valid))) physical.2
    rw [absent] at found
    cases found

/-- With release-backed RAM, the missing-word branch takes the model's
translation fault handoff, retaining the exact exception-entry action. -/
theorem fetchAbortHandoff_of_releaseBacking {chip : ChipProfile} (s : State) (c : Cfg)
    (profile : RamAvoidsModelWindows chip) (scope : FetchScope s)
    (config : cfgAt s s.regs._PC = some c)
    (normal : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false)
    (backed : ReleaseFetchBacking chip s c) (absent : fetchWord? s s.regs._PC = none)
    (context : IsaWitness.Std.Debug.UserCtx s)
    (nv2Off : IsaWitness.Std.featureAt s.regs .FEAT_NV2 = false) :
    ∃ (ad : AddressDescriptor) (beforeAbort beforeEntry : State) (record : ExceptionRecord)
      (tail : Unit → SailM (__InstrEnc × BitVec 32)),
      IsaWitness.Std.Exception.TranslationFaultShape ad.fault ∧
      ad.fault.access.acctype = .AccessType_IFETCH ∧
      IsaWitness.Std.Exception.Drive.Same beforeAbort beforeEntry ∧ beforeAbort.regs._PC = s.regs._PC ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        ((take_exception (some ad.fault) >>= fun _ =>
          AArch64_TakeException (IsaWitness.Std.Exception.abortTarget
            (IsaWitness.Std.Regime.el2Enabled beforeAbort).1
            ((Register.HCR_EL2.get beforeAbort.regs).getLsbD 27) false) record s.regs._PC 0) >>= tail)
          beforeEntry :=
  fetch_abort_handoff s scope c config
    (fetchNone_fault_of_releaseBacking profile scope config normal backed absent) context nv2Off

/-- A released, backed instruction fetch cannot throw SError. A present
word returns normally. A missing word reaches the original exception entry,
with the pre-fetch branch type and AArch64 state carried to that entry. -/
theorem fetch_noSError_of_releaseBacking {chip : ChipProfile} (s : State) (c : Cfg)
    (profile : RamAvoidsModelWindows chip) (scope : FetchScope s)
    (config : cfgAt s s.regs._PC = some c)
    (normal : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false)
    (backed : ReleaseFetchBacking chip s c)
    (context : IsaWitness.Std.Debug.UserCtx s)
    (nv2Off : IsaWitness.Std.featureAt s.regs .FEAT_NV2 = false) (nonReset : BttNotReset s.regs) :
    AvoidsSErrorAt (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s := by
  cases fetched : fetchWord? s s.regs._PC with
  | some word =>
    obtain ⟨_, _, _, _, result, _, _, _, _⟩ := fetchProducer s scope word fetched
    exact avoidsSErrorOfOk result
  | none =>
    have fault := fetchNone_fault_of_releaseBacking profile scope config normal backed fetched
    obtain ⟨ad, beforeAbort, beforeEntry, record, tail, _, _, _, _, a64, branch, handoff⟩ :=
      fetch_abort_handoff_framed s scope c config fault context nv2Off
    have btt : BttNotReset beforeEntry.regs := by
      unfold BttNotReset at nonReset ⊢
      rw [branch]
      exact nonReset
    intro b t error
    rw [handoff] at error
    exact abortEntryTail_noSError _ _ record s.regs._PC 0 tail beforeEntry btt a64 b t error

end IsaWitness.Chip
end
