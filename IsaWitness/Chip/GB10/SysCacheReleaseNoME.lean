/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SysCacheDispatchNoME
public import IsaWitness.Chip.GB10.SysCacheOutcome
public import IsaWitness.Chip.GB10.SysReleaseNoME
public import IsaWitness.Chip.GB10.CacheTagProducer
public import IsaWitness.Chip.GB10.CacheDataNoME
public import IsaWitness.Chip.GB10.CacheZeroOperationNoME
import all IsaWitness.Chip.GB10.CacheZeroOperationNoME
import all IsaWitness.Chip.GB10.CacheTaggedMaintenancePhase
import all IsaWitness.Chip.GB10.CacheInstructionNoME
import all IsaWitness.Chip.GB10.SysCacheDispatchNoME
import all IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Forms.AddSubShift.Core

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
open IsaWitness.Std.UserView.Decode.CacheWalk IsaWitness.Chip
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Chip.GB10
open CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 15000

/-- SYS cache operations use the operand read by the selected wrapper. Zeroing
aligns it to the measured block and GZVA may revisit the resulting page tables. -/
def SysCacheReleaseBacking (x : Sys.Fields) (s : State) : Prop :=
  let operand := rd64 x.rt s.regs
  if x.crm = 4#4 then ZeroOperationBacking s operand (selectedZeroKind x.op2 == .CacheType_Data_Tag)
  else CacheAddressBacking s operand

private theorem cacheSelectedBacking (x : Sys.Fields) (s : State)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (faults : ReturnedCacheFaults s) (tags : TagZeroTranslation s)
    (backing : SysCacheReleaseBacking x s) :
    NoMESelectedOperations (x.op1, x.crn, x.crm, x.op2) x.rt s := by
  unfold NoMESelectedOperations SysCacheReleaseBacking at *
  dsimp only at *
  split at backing <;> rename_i zero
  · rw [ite_eq_left zero]
    intro t regs mem
    have kind : selectedZeroKind x.op2 = .CacheType_Data ∨ selectedZeroKind x.op2 = .CacheType_Tag ∨
        selectedZeroKind x.op2 = .CacheType_Data_Tag := by
      unfold selectedZeroKind
      split
      · exact .inl rfl
      · split
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
    have here : ZeroOperationBacking t (rd64 x.rt s.regs) (selectedZeroKind x.op2 == .CacheType_Data_Tag) := by
      refine ⟨backing.1.keep regs mem, ?_⟩
      intro tagged acc before after same beforeMem actual
      exact backing.2 tagged acc before after (same.trans regs) (beforeMem.trans mem) actual
    exact memZero_noME t (rd64 x.rt s.regs) _ kind (Decode.cycleExecReady_sameRegs regs phase)
      (regs.symm ▸ latch) (vheShapeOfRegs regs shape)
      (fun va acc aligned kind el ns ls64 q same => faults va acc aligned kind el ns ls64 q
        (same.trans (congrArg (Footprint.restore walkWrites default) regs)))
      (fun va size acc kind el ns ls64 access checked q same => by
        have sameRegs := congrArg (Footprint.restore walkWrites default) regs
        exact tags va size acc kind el ns ls64 access checked q (same.trans sameRegs))
      here
  · rw [ite_eq_right zero]
    split
    · intro t regs mem
      obtain ⟨c, cfg, host, ha, bytes⟩ := backing.keep regs mem
      exact icByVa_noME t _ (Decode.cycleExecReady_sameRegs regs phase) (regs.symm ▸ latch)
        (vheShapeOfRegs regs shape)
        (fun va acc aligned kind el ns ls64 q same => faults va acc aligned kind el ns ls64 q
          (same.trans (congrArg (Footprint.restore walkWrites default) regs))) c cfg host ha bytes
    · intro cachetype op scope sw poe popa inv t regs mem
      obtain ⟨c, cfg, host, ha, bytes⟩ := backing.keep regs mem
      exact dcByVa_noME t _ cachetype op scope (Decode.cycleExecReady_sameRegs regs phase)
        (regs.symm ▸ latch) (vheShapeOfRegs regs shape)
        (fun va acc aligned kind el ns ls64 q same => faults va acc aligned kind el ns ls64 q
          (same.trans (congrArg (Footprint.restore walkWrites default) regs))) sw poe popa inv c cfg host ha bytes

private theorem cacheFaultsAtSysSee (s : State) (shape : VheWitnessShape s) (phase : CycleExecReady s)
    (kernel : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    (tlb : Register.__tlb_enabled.get s.regs = false) :
    ReturnedCacheFaults {s with regs := Register.SEE.set Sys.form.seeIndex s.regs} := by
  intro va acc aligned kind el ns ls64 t same ad u actual isFault
  have noFetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases kind with k | k | k <;> rw [k] <;> rfl
  exact gb10_cacheFullTranslate_fault (vheShape_sysSee s shape) (cycleExecReady_see s Sys.form.seeIndex phase)
    kernel tlb same va acc aligned el ns ls64 noFetch ad u actual isFault

private theorem cacheTagsAtSysSee (s : State) (shape : VheWitnessShape s) (phase : CycleExecReady s)
    (kernel : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    (tlb : Register.__tlb_enabled.get s.regs = false) :
    TagZeroTranslation {s with regs := Register.SEE.set Sys.form.seeIndex s.regs} := by
  apply tagZeroTranslation_of_full _ (cycleExecReady_see s Sys.form.seeIndex phase)
    (cacheFaultsAtSysSee s shape phase kernel tlb)
  intro va acc aligned kind el ns ls64 t same ad u actual
  have noFetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [kind]; rfl
  exact gb10_cacheFullTranslate_untagged (vheShape_sysSee s shape) (cycleExecReady_see s Sys.form.seeIndex phase)
    kernel tlb same va acc aligned el ns ls64 noFetch ad u actual

/-- Decoder-level SYS liveness on the measured host and backed cache addresses. -/
theorem gb10_sys_release_noME {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (ready : UserReady Sys.form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (gcs : Gb10ScrGcsEnRes0 s)
    (cache : (x.op1, x.crn, x.crm, x.op2) ∈ sysCacheKeys →
      let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
      vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs) ∧
        Register.__tlb_enabled.get s.regs = false ∧
        SysCacheReleaseBacking x after) :
    NoME (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  apply gb10_sys_noME_of_cache x s ready phase latch shape gcs
  intro selected
  obtain ⟨kernel, tlb, backing⟩ := cache selected
  let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  have ph := cycleExecReady_see s Sys.form.seeIndex phase
  have enc : ThisInstrA64 after.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have cfg := vheShape_sysSee s shape
  have faults := cacheFaultsAtSysSee s shape phase kernel tlb
  have tags := cacheTagsAtSysSee s shape phase kernel tlb
  exact gb10_sys_cache_noME_of_selectedOperations x s selected ready phase latch shape
    ⟨operationsOfTranslation _ after ph enc cfg ⟨faults, tags⟩,
      cacheSelectedBacking x after ph enc cfg faults tags backing⟩


end IsaWitness.Chip.GB10
end
