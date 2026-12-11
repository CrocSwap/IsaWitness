/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.EntryWitnessQueries
import all IsaWitness.Chip.GB10.EntryWitnessQueries
import IsaWitness.Std.Arch.Exception.Internal.EntryFps
import IsaWitness.Std.Arch.Exception.Internal.MemTags
import IsaWitness.Std.Kit.Core.ObservationFrame
import all IsaWitness.Std.Arch.Exception.Internal.Entry

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

private noncomputable abbrev pre : State := vheWitness (-1)
private abbrev rec := entryWitnessRecord
private abbrev q := entryWitnessQueries
private noncomputable abbrev run := AArch64_TakeException 2#2 rec 4#64 0 pre
private noncomputable abbrev post := stateOf run

private def writtenFootprint : Footprint :=
  [.bBitVec_64 .ESR_EL2, .bBitVec_64 .FAR_EL2, .bBitVec_64 .HPFAR_EL2, .bBitVec_64 .SPSR_EL2,
   .bBitVec_64 .ELR_EL2, .field ._PC, .field .BTypeNext, .field .Branchtypetaken,
   .field .«__BranchTaken», .bBool .SPESamplePreviousBranchAddressValid] ++
  ([PField.EXLOCK, .EL, .nRW, .SP, .SS, .ALLINT, .D, .A, .I, .F, .IL, .PAN, .UAO, .BTYPE, .SSBS, .TCO].map .pstate)

private def afterWrites (r : Regs) (p : ProcState) (pc : BitVec 64) : Regs :=
  { r with
    PSTATE := { r.PSTATE with
      EXLOCK := p.EXLOCK, EL := p.EL, nRW := p.nRW, SP := p.SP, SS := p.SS, ALLINT := p.ALLINT,
      D := p.D, A := p.A, I := p.I, F := p.F, IL := p.IL, PAN := p.PAN, UAO := p.UAO,
      BTYPE := p.BTYPE, SSBS := p.SSBS, TCO := p.TCO }
    _PC := pc
    BTypeNext := 0#2
    Branchtypetaken := .BranchType_EXCEPTION
    __BranchTaken := true
    bank_Bool := RegMap.set r.bank_Bool .SPESamplePreviousBranchAddressValid false
    bank_BitVec_64 := RegMap.set (RegMap.set
      (RegMap.set (RegMap.set (RegMap.set r.bank_BitVec_64 .ESR_EL2 0x56000000#64)
        .FAR_EL2 0#64) .HPFAR_EL2 0#64) .SPSR_EL2 0#64) .ELR_EL2 4#64 }

private theorem afterWrites_restore (r : Regs) (p : ProcState) (pc : BitVec 64) :
    writtenFootprint.restore r (afterWrites r p pc) = r := by
  simp only [writtenFootprint, afterWrites, Footprint.restore, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, Loc.copy,
    PField.set, PField.get]
  congr 1
  case e_bank_BitVec_64 =>
    funext k
    by_cases hElr : k = .ELR_EL2
    · subst k; rfl
    by_cases hSpsr : k = .SPSR_EL2
    · subst k; rfl
    by_cases hHpfar : k = .HPFAR_EL2
    · subst k; rfl
    by_cases hFar : k = .FAR_EL2
    · subst k; rfl
    by_cases hEsr : k = .ESR_EL2
    · subst k; rfl
    simp [RegMap.set, hElr, hSpsr, hHpfar, hFar, hEsr]
  case e_bank_Bool =>
    rw [IsaWitness.Std.UserView.LocAlg.regmap_set_set, IsaWitness.Std.UserView.LocAlg.regmap_set_self]

private theorem runWrites :
    post.regs = afterWrites pre.regs (entryPState q 2#2 pre.regs.PSTATE) q.pc := rfl

private theorem witnessRestore :
    Footprint.restore (entryFootprint 2#2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe))
      pre.regs post.regs = pre.regs := by
  have hs : writtenFootprint ⊆ entryFootprint 2#2 (sveFp ++ brbeFp ++ speSub) := by decide
  have hd := entryFootprint_pairwise 2#2 (by decide)
  have small : writtenFootprint.restore pre.regs post.regs = pre.regs :=
    (congrArg (writtenFootprint.restore pre.regs) runWrites).trans
      (afterWrites_restore pre.regs (entryPState q 2#2 pre.regs.PSTATE) q.pc)
  exact restore_mono writtenFootprint (by decide) _ hs hd pre.regs post.regs small

private theorem receipt : Iesb.Receipt Iesb.entrySub 2#2 rec 4#64 0 pre post := by
  have hmem := takeException_memTags 2#2 rec 4#64 0 pre
  change (post.mem, post.tags) = (pre.mem, pre.tags) at hmem
  refine ⟨q, ⟨false, 0, 0⟩, entryWitness_reads, ?_, ?_, ?_, ?_, ?_, witnessRestore,
    congrArg Prod.fst hmem, congrArg Prod.snd hmem⟩
  · exact congrArg (fun r : Regs => r.bank_BitVec_64 .ELR_EL2) runWrites
  · exact congrArg (fun r : Regs => r.bank_BitVec_64 .SPSR_EL2) runWrites
  · exact congrArg Regs.PSTATE runWrites
  · exact congrArg Regs._PC runWrites
  · intro _
    exact congrArg (fun r : Regs => r.bank_BitVec_64 .ESR_EL2) runWrites

/-- An EL0 supervisor call takes an exception at EL2 on the GB10 VHE witness with IESB enabled,
including the registers preserved outside the entry footprint. -/
public theorem gb10_iesb_entry_observed :
    let s := vheWitness (-1)
    MatchesChipCensus gb10 s.regs ∧ Iesb.EntryCtx 2#2 s ∧ CatchQuiet s ∧
    Query (HaveIESB ()) s true ∧ Query (HaveDoubleFaultExt ()) s true ∧
    _get_SCTLRType_IESB (Register.SCTLR_EL2.get s.regs) = 1#1 ∧
    ∃ (rec : ExceptionRecord) (t : State),
      rec.exceptype = .Exception_SupervisorCall ∧
      AArch64_TakeException 2#2 rec 4#64 0 s = .error (.User (.Error_ExceptionTaken ())) t ∧
      Iesb.Receipt Iesb.entrySub 2#2 rec 4#64 0 s t :=
  ⟨vheWitnessMatches (-1), entryWitness_ctx, entryWitness_quiet, rfl, rfl, entryWitness_iesbLive, rec, post, rfl,
    entryWitness_target, receipt⟩

end IsaWitness.Chip.GB10
