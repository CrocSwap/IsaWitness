
/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SysSelectorPartition
public import IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Chip.GB10.SysSelectorPartition
public import IsaWitness.Chip.GB10.ReleaseSystemDecoderOutcome
public import IsaWitness.Chip.GB10.SystemTrapPhaseFrame
public import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.Decode.SystemPhase IsaWitness.Std.SimdAccess IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Forms.System IsaWitness.Chip

namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

/-- The cache operations reached by each selector family, at the register state of the source handler. -/
def OperationsFor (key : BitVec 3 × BitVec 4 × BitVec 4 × BitVec 3) (base : State) : Prop :=
  if key.2.2.1 = 4#4 then
    ∀ va kind, (kind = CacheType.CacheType_Data ∨ kind = .CacheType_Tag ∨ kind = .CacheType_Data_Tag) →
      OutcomeFrom base (AArch64_MemZero va kind)
  else if key.2.2.1 = 5#4 then
    ∀ va, OutcomeFrom base (AArch64_IC__1 va .CacheOpScope_PoU)
  else
    ∀ va kind op scope, (scope == CacheOpScope.CacheOpScope_SetWay) = false →
      (scope == CacheOpScope.CacheOpScope_PoE) = false → (scope == CacheOpScope.CacheOpScope_PoPA) = false →
      (op == CacheOp.CacheOp_Invalidate) = false → OutcomeFrom base (AArch64_DC va kind op scope)


local macro "sys_cache_source" base:ident ph:ident enc:ident shape:ident ops:ident : tactic =>
  `(tactic| repeat' first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; first
        | refine terminalBind $base _ _ ?_ (fun _ => ?_)
        | refine framedBind $base _ _ ?_ (fun _ => ?_))
    | (ev_head ite; first | apply terminalIte | apply framedIte)
    | (ev_head Pure.pure; first
        | exact framedPure _ _ $ph
        | exact fun s same => (framedPure _ _ $ph s same).1)
    | (ev_head ArmFull.readReg; exact framedRead _ _ $ph)
    | (ev_head EL2Enabled; exact framedEL2Enabled _ $ph)
    | (ev_head HaveEL; exact framedHaveEL _ _ $ph)
    | (ev_head X_read; exact framedXRead _ _ $ph)
    | (ev_head IsFeatureImplemented; exact framedFeature _ _ $ph)
    | (ev_head AArch64_DC; exact $ops _ _ _ _ rfl rfl rfl rfl)
    | (ev_head AArch64_IC__1; exact $ops _)
    | (ev_head AArch64_MemZero; first
        | exact $ops _ _ (Or.inl rfl)
        | exact $ops _ _ (Or.inr (Or.inl rfl))
        | exact $ops _ _ (Or.inr (Or.inr rfl)))
    | (ev_head sailThrow; intro t same; exact cycleDecodeOutcome_of_undefined rfl (Decode.cycleExecReady_sameRegs same $ph))
    | (ev_head AArch64_SystemAccessTrap; intro s same; first
        | exact (systemPhaseTrap $base EL1 $ph $enc $shape (Or.inl rfl) s same).1
        | exact (systemPhaseTrap $base EL2 $ph $enc $shape (Or.inr (Or.inl rfl)) s same).1
        | exact (systemPhaseTrap $base EL3 $ph $enc $shape (Or.inr (Or.inr rfl)) s same).1))

private abbrev Key := BitVec 3 × BitVec 4 × BitVec 4 × BitVec 3

private def fields (key : Key) (rt : BitVec 5) : Sys.Fields := ⟨key.1, key.2.1, key.2.2.1, key.2.2.2, rt⟩

private def Handled (key : Key) : Prop :=
  ∀ rt s, CycleExecReady s → ThisInstrA64 s.regs → VheWitnessShape s → OperationsFor key s →
    DecoderOutcome (Sys.execute (fields key rt)) s

private theorem handle_dc_zva : Handled (3#3, 7#4, 4#4, 1#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 4#4 rt.toNat) := by
    unfold DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_dc_gva : Handled (3#3, 7#4, 4#4, 3#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_GVA_SysOpsWrite_26c60f1734aa9835 s.regs.PSTATE.EL 1#2 3#3 7#4 3#3 4#4 rt.toNat) := by
    unfold DC_GVA_SysOpsWrite_26c60f1734aa9835
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_dc_gzva : Handled (3#3, 7#4, 4#4, 4#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_GZVA_SysOpsWrite_6a4bc458b38a36cd s.regs.PSTATE.EL 1#2 3#3 7#4 4#3 4#4 rt.toNat) := by
    unfold DC_GZVA_SysOpsWrite_6a4bc458b38a36cd
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_ic_ivau : Handled (3#3, 7#4, 5#4, 1#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (IC_IVAU_SysOpsWrite_f40d5c6453a840a5 s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 5#4 rt.toNat) := by
    unfold IC_IVAU_SysOpsWrite_f40d5c6453a840a5
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_dc_cvac : Handled (3#3, 7#4, 10#4, 1#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_CVAC_SysOpsWrite_a3e7839db596aa73 s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 10#4 rt.toNat) := by
    unfold DC_CVAC_SysOpsWrite_a3e7839db596aa73
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_dc_cgvac : Handled (3#3, 7#4, 10#4, 3#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_CGVAC_SysOpsWrite_c31db9a0c232aa17 s.regs.PSTATE.EL 1#2 3#3 7#4 3#3 10#4 rt.toNat) := by
    unfold DC_CGVAC_SysOpsWrite_c31db9a0c232aa17
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_dc_cgdvac : Handled (3#3, 7#4, 10#4, 5#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3 s.regs.PSTATE.EL 1#2 3#3 7#4 5#3 10#4 rt.toNat) := by
    unfold DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_dc_cvau : Handled (3#3, 7#4, 11#4, 1#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_CVAU_SysOpsWrite_994be56e554e4f7c s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 11#4 rt.toNat) := by
    unfold DC_CVAU_SysOpsWrite_994be56e554e4f7c
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_dc_cvap : Handled (3#3, 7#4, 12#4, 1#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_CVAP_SysOpsWrite_6979d303ac43aa55 s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 12#4 rt.toNat) := by
    unfold DC_CVAP_SysOpsWrite_6979d303ac43aa55
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_dc_cgvap : Handled (3#3, 7#4, 12#4, 3#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_CGVAP_SysOpsWrite_884677eb0934135e s.regs.PSTATE.EL 1#2 3#3 7#4 3#3 12#4 rt.toNat) := by
    unfold DC_CGVAP_SysOpsWrite_884677eb0934135e
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_dc_cgdvap : Handled (3#3, 7#4, 12#4, 5#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f s.regs.PSTATE.EL 1#2 3#3 7#4 5#3 12#4 rt.toNat) := by
    unfold DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_dc_cvadp : Handled (3#3, 7#4, 13#4, 1#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_CVADP_SysOpsWrite_2fe8e7b346963113 s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 13#4 rt.toNat) := by
    unfold DC_CVADP_SysOpsWrite_2fe8e7b346963113
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_dc_cgvadp : Handled (3#3, 7#4, 13#4, 3#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_CGVADP_SysOpsWrite_6e93030bf0a27352 s.regs.PSTATE.EL 1#2 3#3 7#4 3#3 13#4 rt.toNat) := by
    unfold DC_CGVADP_SysOpsWrite_6e93030bf0a27352
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_dc_cgdvadp : Handled (3#3, 7#4, 13#4, 5#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3 s.regs.PSTATE.EL 1#2 3#3 7#4 5#3 13#4 rt.toNat) := by
    unfold DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_dc_civac : Handled (3#3, 7#4, 14#4, 1#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_CIVAC_SysOpsWrite_aa1291714e4724c8 s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 14#4 rt.toNat) := by
    unfold DC_CIVAC_SysOpsWrite_aa1291714e4724c8
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_dc_cigvac : Handled (3#3, 7#4, 14#4, 3#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_CIGVAC_SysOpsWrite_8404661bd642a412 s.regs.PSTATE.EL 1#2 3#3 7#4 3#3 14#4 rt.toNat) := by
    unfold DC_CIGVAC_SysOpsWrite_8404661bd642a412
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private theorem handle_dc_cigdvac : Handled (3#3, 7#4, 14#4, 5#3) := by
  intro rt s phase latch shape ops
  have reached : OutcomeFrom s (DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f s.regs.PSTATE.EL 1#2 3#3 7#4 5#3 14#4 rt.toNat) := by
    unfold DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f
    sys_cache_source s phase latch shape ops
  exact reached s rfl

private def allocatedCacheRows : List {key : Key // Handled key} := [
  ⟨(3#3, 7#4, 4#4, 1#3), handle_dc_zva⟩,
  ⟨(3#3, 7#4, 4#4, 3#3), handle_dc_gva⟩,
  ⟨(3#3, 7#4, 4#4, 4#3), handle_dc_gzva⟩,
  ⟨(3#3, 7#4, 5#4, 1#3), handle_ic_ivau⟩,
  ⟨(3#3, 7#4, 10#4, 1#3), handle_dc_cvac⟩,
  ⟨(3#3, 7#4, 10#4, 3#3), handle_dc_cgvac⟩,
  ⟨(3#3, 7#4, 10#4, 5#3), handle_dc_cgdvac⟩,
  ⟨(3#3, 7#4, 11#4, 1#3), handle_dc_cvau⟩,
  ⟨(3#3, 7#4, 12#4, 1#3), handle_dc_cvap⟩,
  ⟨(3#3, 7#4, 12#4, 3#3), handle_dc_cgvap⟩,
  ⟨(3#3, 7#4, 12#4, 5#3), handle_dc_cgdvap⟩,
  ⟨(3#3, 7#4, 13#4, 1#3), handle_dc_cvadp⟩,
  ⟨(3#3, 7#4, 13#4, 3#3), handle_dc_cgvadp⟩,
  ⟨(3#3, 7#4, 13#4, 5#3), handle_dc_cgdvadp⟩,
  ⟨(3#3, 7#4, 14#4, 1#3), handle_dc_civac⟩,
  ⟨(3#3, 7#4, 14#4, 3#3), handle_dc_cigvac⟩,
  ⟨(3#3, 7#4, 14#4, 5#3), handle_dc_cigdvac⟩]

/-- The real generated dispatcher reaches the checked cache action or its architectural trap. -/
theorem executeOfOperations (x : Sys.Fields) (s : State)
    (selected : (x.op1, x.crn, x.crm, x.op2) ∈ sysCacheKeys)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (ops : OperationsFor (x.op1, x.crn, x.crm, x.op2) s) : DecoderOutcome (Sys.execute x) s := by
  have allKeys : allocatedCacheRows.map Subtype.val = sysCacheKeys := rfl
  rw [← allKeys] at selected
  obtain ⟨row, _, keyed⟩ := List.mem_map.mp selected
  have ran := row.property x.rt s phase latch shape
  rw [keyed] at ran
  exact ran ops

end IsaWitness.Chip.GB10.CacheMaintenance
end
