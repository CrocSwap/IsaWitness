/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveChangedAccess
public import IsaWitness.Chip.GB10.SveTraceFar
public import IsaWitness.Chip.GB10.SveTakenReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000
open IsaWitness.Std.Exception

/-- A memory-changing error identifies the SVE data access and its fault
address both at the decoder boundary and after the exception epilogue. -/
theorem gb10_sve_changed_far {real : Type} [SailReal real]
    {w : BitVec 32}
    {s sF sX z : State} {drawn : __InstrEnc × BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s sF sX drawn w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    {ex : exception}
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z)
    (changed : z.mem ≠ sX.mem) :
    ex = .Error_ExceptionTaken () ∧
    ∃ (va : BitVec 64) (a : AccessDescriptor), a.acctype = .AccessType_SVE ∧
      SveAbortTrace va a (Register.SEE.set p.descriptor.seeIndex sX.regs) z ∧
      z.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf z.regs.PSTATE.EL) = va ∧
      ∀ final, userEnd z = .ok () final →
        final.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf final.regs.PSTATE.EL) = va := by
  obtain ⟨rfl,va,a,ty,trace⟩ := gb10_sve_changed_access H matched reach p hp hit bad changed
  obtain ⟨q,eq,_⟩ := sve_fetch_query w p hp hit
  have ep := sve_taken_ready H reach q eq matched bad
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  let u : State := {sX with regs := Register.SEE.set p.descriptor.seeIndex sX.regs}
  have phase : CycleExecReady u := cycleExecReady_see _ _ (sve_fetch_frame H reach mem).1
  have before := sve_fetch_match H reach matched
  have mt : MatchesChipFull gb10 u.regs := before
  have dataAcc : (a.acctype == .AccessType_IFETCH) = false := by rw [ty]; rfl
  exact ⟨rfl,va,a,ty,trace,(sve_trace_far (u := u) trace dataAcc phase mt).1,
    fun _ done => sve_trace_end_far (u := u) trace dataAcc phase mt ep done⟩

end IsaWitness.Chip.GB10
end
