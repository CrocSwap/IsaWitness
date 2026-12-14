/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Supply.Model.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Step.Supply.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open IsaWitness.Std.SimdAccess
open IsaWitness.Std
namespace IsaWitness.ModelIface.Step.Supply.Model.SimdAccess
open IsaWitness.ModelIface.Step.Supply.ModelDefs
noncomputable section
theorem testRegs_reads {ls : List Loc} {c : Regs → Bool} {y n : Prog} (hc : ReadsRegs ls c)
    (hy : y.Reads ls) (hn : n.Reads ls) : (testRegs c y n).Reads ls :=
  .test (fun s s' h => hc s.regs s'.regs h) hy hn

open Lean Elab Tactic in
elab "simd_reads " mem:term : tactic => do
  evalTactic (← `(tactic|
    (intro r r' h
     have feat := agree_features h ($mem _ (by decide : Loc.field .FeatureImpl ∈ accessReads))
     have reg64 (reg : Bank_BitVec_64) (hm : Loc.bBitVec_64 reg ∈ accessReads) :=
       agree_b64 h reg ($mem _ hm)
     have reg32 (reg : Bank_BitVec_32) (hm : Loc.bBitVec_32 reg ∈ accessReads) :=
       agree_b32 h reg ($mem _ hm)
     have sm := agree_pstateField h .SM ($mem _ (by decide : Loc.pstate .SM ∈ accessReads))
     change r.PSTATE.SM = r'.PSTATE.SM at sm
     simp only [hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed, hostBits, el2At, hostAt,
                el3TrapEnabled,
       el3TrapUndefined, haltedAt, el2TrapFpenDisabled, el2TrapUsesFpen, el2TrapTfp,
           el1FpenDisabled,
       fullA64El1, fullA64El2, fullA64El3, streaming, hcrTge, featureAt_congr feat,
       Register.SCR_EL3, Register.HCR_EL2, Register.CPACR_EL1, Register.CPTR_EL2, Register.CPTR_EL3,
       Register.SMCR_EL1, Register.SMCR_EL2, Register.SMCR_EL3, Register._EDSCR,
           Register.MDCCSR_EL0,
       Regs.ref_BitVec_64, Regs.ref_BitVec_32,
       show r.bank_BitVec_64 .SCR_EL3 = r'.bank_BitVec_64 .SCR_EL3 from reg64 .SCR_EL3 (by decide),
       show r.bank_BitVec_64 .HCR_EL2 = r'.bank_BitVec_64 .HCR_EL2 from reg64 .HCR_EL2 (by decide),
       show r.bank_BitVec_64 .CPACR_EL1 = r'.bank_BitVec_64 .CPACR_EL1 from reg64 .CPACR_EL1
           (by decide),
       show r.bank_BitVec_64 .CPTR_EL2 = r'.bank_BitVec_64 .CPTR_EL2 from reg64 .CPTR_EL2
           (by decide),
       show r.bank_BitVec_64 .CPTR_EL3 = r'.bank_BitVec_64 .CPTR_EL3 from reg64 .CPTR_EL3
           (by decide),
       show r.bank_BitVec_64 .SMCR_EL1 = r'.bank_BitVec_64 .SMCR_EL1 from reg64 .SMCR_EL1
           (by decide),
       show r.bank_BitVec_64 .SMCR_EL2 = r'.bank_BitVec_64 .SMCR_EL2 from reg64 .SMCR_EL2
           (by decide),
       show r.bank_BitVec_64 .SMCR_EL3 = r'.bank_BitVec_64 .SMCR_EL3 from reg64 .SMCR_EL3
           (by decide),
       show r.bank_BitVec_64 .MDCCSR_EL0 = r'.bank_BitVec_64 .MDCCSR_EL0 from reg64 .MDCCSR_EL0
           (by decide),
       show r.bank_BitVec_32 ._EDSCR = r'.bank_BitVec_32 ._EDSCR from reg32 ._EDSCR (by decide), sm]
    )))

variable {ls : List Loc}
theorem askEL2_reads (mem : ∀ l ∈ accessReads, l ∈ ls) {k : Bool → Prog}
    (hk : ∀ b, (k b).Reads ls) : (askEL2 k).Reads ls := by
  unfold askEL2
  repeat' first
  | exact hk _
  | apply testRegs_reads
  | apply Prog.Reads.bump
  | exact BtiStep.bumps_reads _ _ (testRegs_reads (by simd_reads mem) (hk true) (hk false))
  | simd_reads mem

theorem askHost_reads (mem : ∀ l ∈ accessReads, l ∈ ls) {k : Bool → Prog}
    (hk : ∀ b, (k b).Reads ls) : (askHost k).Reads ls := by
  have he : (askEL2 fun enabled => if enabled then testRegs hostBits (k true) (k false) else k
             false).Reads ls :=
    by
    apply askEL2_reads mem
    intro enabled
    cases enabled
    · exact hk false
    · exact testRegs_reads (by simd_reads mem) (hk true) (hk false)
  unfold askHost
  exact testRegs_reads (by simd_reads mem)
    (testRegs_reads (by simd_reads mem) (.bump (BtiStep.bumps_reads _ _ he))
     (BtiStep.bumps_reads _ _ he)) (hk false)

theorem fpTrap_reads (el : BitVec 2) : (fpTrap el).Reads ls :=
  .call (by intros; rfl) (fun _ => .done)

theorem checkFpen_reads (mem : ∀ l ∈ accessReads, l ∈ ls) {p : Prog}
    (hp : p.Reads ls) : (checkFpen p).Reads ls := by
  have he3 : (checkEL3 p).Reads ls := by
    exact testRegs_reads (by simd_reads mem)
      (testRegs_reads (by simd_reads mem) (.raise (by intros; rfl)) (fpTrap_reads EL3)) hp
  have hc : (checkCptr p).Reads ls := by
    unfold checkCptr
    apply askEL2_reads mem
    intro b
    cases b
    · exact he3
    · exact testRegs_reads (by simd_reads mem)
        (.bump (testRegs_reads (by simd_reads mem) (fpTrap_reads EL2) he3))
        (testRegs_reads (by simd_reads mem) (fpTrap_reads EL2) he3)
  unfold checkFpen
  apply askHost_reads mem
  intro b
  cases b
  · exact .bump (testRegs_reads (by simd_reads mem) (fpTrap_reads EL1) hc)
  · exact hc

theorem askFullA64_reads (mem : ∀ l ∈ accessReads, l ∈ ls) {k : Bool → Prog}
    (hk : ∀ b, (k b).Reads ls) : (askFullA64 k).Reads ls := by
  have h3 : (testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)).Reads ls :=
    testRegs_reads (by simd_reads mem) (hk true) (hk false)
  have h2 : (askEL2 fun enabled =>
      if enabled then testRegs fullA64El2 (testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true)
                                           (k false)) (k false)
      else testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)).Reads ls := by
    apply askEL2_reads mem
    intro b
    cases b
    · exact h3
    · exact testRegs_reads (by simd_reads mem) h3 (hk false)
  unfold askFullA64
  apply testRegs_reads (by simd_reads mem) _ (hk false)
  apply askHost_reads mem
  intro b
  cases b
  · exact testRegs_reads (by simd_reads mem) h2 (hk false)
  · exact h2

theorem enterStreamingTrap_reads (mem : ∀ l ∈ accessReads, l ∈ ls) (el : BitVec 2) :
    (enterStreamingTrap el).Reads ls := by
  refine .choose (fun _ => .choose (fun _ => .choose (fun _ => .call ?_ (fun _ => .done))))
  intro s s' h
  rw [agree_PC h (mem _ (by decide : Loc.field ._PC ∈ accessReads))]

theorem checkAdvSimd_reads (mem : ∀ l ∈ accessReads, l ∈ ls) {p : Prog}
    (hp : p.Reads ls) : (checkAdvSimd p).Reads ls := by
  have ht : streamingTrap.Reads ls := by
    unfold streamingTrap
    apply askEL2_reads mem
    intro b
    cases b
    · exact enterStreamingTrap_reads mem EL1
    · exact testRegs_reads (by simd_reads mem) (enterStreamingTrap_reads mem EL2)
        (enterStreamingTrap_reads mem EL1)
  unfold checkAdvSimd checkStreaming
  apply checkFpen_reads mem
  apply testRegs_reads (by simd_reads mem) _ hp
  apply askFullA64_reads mem
  intro full
  cases full
  · exact ht
  · exact hp





end
end IsaWitness.ModelIface.Step.Supply.Model.SimdAccess

namespace IsaWitness.Std.SimdAccess
export IsaWitness.ModelIface.Step.Supply.Model.SimdAccess (testRegs_reads askEL2_reads askHost_reads
  fpTrap_reads checkFpen_reads askFullA64_reads enterStreamingTrap_reads checkAdvSimd_reads)
end IsaWitness.Std.SimdAccess
