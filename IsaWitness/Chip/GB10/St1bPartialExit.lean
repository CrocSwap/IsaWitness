/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bLateSyndrome
public import IsaWitness.Chip.GB10.St1bLateExit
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

/-- Lift a one-byte prefix of an interrupted ST1B to the complete cycle.
The byte and exception entry are both visible in the same final state. -/
theorem gb10_st1b_partial_exit {real : Type} [SailReal real]
    {s sF sX z : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {pa : Nat} {old new : BitVec 8}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s sF sX drawn 0xe400e000#32)
    (dec : (__DecodeExecute (real := real) .__A64 0xe400e000#32 : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z)
    (orig : sX.mem.get? pa = some old) (put : z.mem = sX.mem.insert pa new) (different : new ≠ old) :
    cycleA64Word s = some 0xe400e000#32 ∧
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      userEnd z = .ok () final ∧ final.mem = sX.mem.insert pa new ∧
      final.mem.get? pa = some new ∧ final.mem ≠ sX.mem ∧
      let el := final.regs.PSTATE.EL
      (el = EL1 ∨ el = EL2) ∧ final.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
      ∃ (before : State) (rec : ExceptionRecord) (q : EntryQ) (d : EntryDraws),
        rec.exceptype = .Exception_DataAbort ∧
        AArch64_TakeException el rec s.regs._PC 0 before = .error (.User (.Error_ExceptionTaken ())) z ∧
        q.Reads el rec 0 before ∧ final.regs._PC = q.pc ∧
        final.regs.bank_BitVec_64 (esrOf el) = esrValue q rec ∧
        final.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d := by
  have updated : z.mem.get? pa = some new := by
    rw [put, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert_self]
  have diff : z.mem ≠ sX.mem := by
    intro same
    rw [same,orig] at updated
    exact different (Option.some.inj updated.symm)
  obtain ⟨obs,_,final,ok,done,mem,_⟩ := gb10_st1bBi_late_exit H reach matched dec
  let p : Pattern model := ⟨st1bBiKey,st1bBi⟩
  obtain ⟨level,saved,_,_,syndrome⟩ :=
    gb10_sve_changed_taken H matched reach p (by simp [patterns,p]) (by decide +kernel) dec done diff
  refine ⟨obs,final,ok,done,mem.trans put,?_,fun eq => diff (mem.symm.trans eq),level,saved,syndrome⟩
  rw [mem,updated]

end IsaWitness.Chip.GB10
end
