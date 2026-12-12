/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAbortEnd
public import IsaWitness.Chip.GB10.St1bBiFinishTrace
public import IsaWitness.Chip.GB10.Ld1bBiFinishAbortTrace
public import IsaWitness.Chip.GB10.SveFetchRelease
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false


open IsaWitness.Std.SimdLength
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

/-- Both observed memory fault paths preserve the exception vector and
save the original decoder PC in the final target level's ELR. -/
theorem sve_byte_abort_end {real : Type} [SailReal real]
    {s sF sX z u final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (q : Query) (eq : q.word = w) (matched : MatchesChipFull gb10 s.regs)
    (dec : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
      .error (.User (.Error_ExceptionTaken ())) z)
    (done : userEnd z = .ok () final) (ready : CycleExecReady u)
    (fault : (u.regs = Register.SEE.set ld1bBi.seeIndex sX.regs ∧
        ∃ x, Ld1bRegistry.AbortTrace x (lengthAt sX.regs).toNat u z) ∨
      (u.regs = Register.SEE.set st1bBi.seeIndex sX.regs ∧
        ∃ x, St1bBiFault x (lengthAt sX.regs).toNat u z)) :
    final.regs._PC = z.regs._PC ∧ final.regs.PSTATE.EL = z.regs.PSTATE.EL ∧
    final.regs.bank_BitVec_64 (Exception.elrOf final.regs.PSTATE.EL) = sX.regs._PC := by
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  have outcome := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1.2.2
  rw [dec] at outcome
  have ep : CycleEpilogueReady z := by
    simpa only [CycleOutcomeReady,show IsExceptionTaken (.Error_ExceptionTaken ()) = true from rfl,ite_true] using outcome
  have mt := sve_fetch_match H reach matched
  have transport (see : Int) (hr : u.regs = Register.SEE.set see sX.regs)
      {addr : BitVec 64} {a : AccessDescriptor} (trace : SveAbortTrace addr a u.regs z)
      (data : (a.acctype == .AccessType_IFETCH) = false) :
      final.regs._PC = z.regs._PC ∧ final.regs.PSTATE.EL = z.regs.PSTATE.EL ∧
      final.regs.bank_BitVec_64 (Exception.elrOf final.regs.PSTATE.EL) = sX.regs._PC := by
    obtain ⟨pc,el,saved,_⟩ := sve_abort_end trace data ready (by rw [hr]; exact mt) ep done
    rw [hr] at saved
    exact ⟨pc,el,saved⟩
  rcases fault with ⟨hr,x,v,seed,d,i,_,_,_,_,_,_,_,_,_,_,trace⟩ | ⟨hr,x,_,v,seed,vr,_,_,_,_,_,_,_,_,_,_,_,_,trace⟩
  · exact transport _ hr trace rfl
  · rw [vr] at trace
    exact transport _ hr trace rfl

end IsaWitness.Chip.GB10
end
