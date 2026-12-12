/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveWordIff
public import IsaWitness.Chip.GB10.SvePatternUndefined
public import IsaWitness.Chip.GB10.SvePatternBranch
public import IsaWitness.Chip.GB10.SveStageOneEndFlags
public import IsaWitness.Chip.GB10.SveFlagsFrame
public import IsaWitness.Chip.GB10.SveInterruptReturn
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
public import IsaWitness.Chip.GB10.SveTakenReady
public import IsaWitness.Chip.GB10.SveTakenEnd
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

/-- Combine the decoder frame with the interrupt and Undefined receipts,
including the effect of the exception epilogue. -/
theorem gb10_sve_pattern_exception {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (above : final.regs.PSTATE.EL ≠ EL0)
    (frame : ∀ {sF sX z : State} {drawn}, ReachExec s sF sX drawn w →
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z →
      z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = sX.regs._PC ∧
      z.regs.PSTATE.N = sX.regs.PSTATE.N ∧ z.regs.PSTATE.Z = sX.regs.PSTATE.Z ∧
      z.regs.PSTATE.C = sX.regs.PSTATE.C ∧ z.regs.PSTATE.V = sX.regs.PSTATE.V) :
    final.regs.bank_BitVec_64 (Exception.elrOf final.regs.PSTATE.EL) = s.regs._PC ∧
    final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V := by
  have paths := (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp above
  rcases paths with ⟨req,draw,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,path⟩
  · have obs := sve_taken_no_word H draw taken
    refine ⟨(gb10_sve_interrupt_return H matched aligned view ok obs).2.2.1,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,receipt,_⟩ := gb10_sve_stage_one_preempt H matched aligned view ok obs
    obtain ⟨_,_,_,_,_,ps,_⟩ := receipt
    rw [ps]
    exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨q,eq,_⟩ := sve_fetch_query w p hp hit
  obtain ⟨n,b,c',v⟩ := sve_fetch_flags H reach
  rcases path with ⟨taken,done⟩ | ⟨rfl,entry⟩
  · have exEq : ex = .Error_ExceptionTaken () := by cases ex <;> first | rfl | contradiction
    subst ex
    obtain ⟨saved,zn,zb,zc,zv⟩ := frame reach dec
    have phase := sve_taken_ready H reach q eq matched dec
    have branch := gb10_sve_pattern_branch H matched reach p hp hit dec
    obtain ⟨_,level,e1,e2,e3⟩ := sve_taken_end phase branch done
    refine ⟨?_,gb10_sve_stage_one_end_flags (real := real) (detail := fun _ _ => True)
      H q eq matched ⟨drawn,sF,sX,z,reach,⟨zn.trans n,zb.trans b,zc.trans c',zv.trans v⟩,
        .inr ⟨dec,done,trivial⟩⟩⟩
    rw [level,← (sve_reached_pc H reach).1,← saved]
    unfold Exception.elrOf
    split <;> assumption
  · obtain ⟨_,regs⟩ := gb10_sve_pattern_undefined_regs H matched reach p hp hit dec
    refine ⟨(gb10_sve_pattern_undefined_return H matched reach p hp hit dec entry).2.1,
      gb10_sve_stage_one_end_flags (real := real) (detail := fun _ _ => True)
        H q eq matched ⟨drawn,sF,sX,z,reach,?_,.inl ⟨dec,entry⟩⟩⟩
    rw [regs]
    exact ⟨n,b,c',v⟩

end IsaWitness.Chip.GB10
end
