/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.UserView
public import IsaWitness.Std.Kit.UserView.Liftable.Defs
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Kit.UserView.Liftable.Defs
public import IsaWitness.Std.Cycle.Proof.S3SysRegPremises

/-!
# Projected registers from agreement on `userLocs` (burn-5, generic PreGuard run, pipeline D367)

`projRegs_of_agree`: a state that agrees with `a` on every location of `userLocs` has `a`'s projected registers.
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

private theorem get_of_copy {l : Loc} {a b : Regs} {α : Type} (f : Regs → α) (h : l.copy a b = b)
    (hf : f (l.copy a b) = f a) : f b = f a := by rw [← hf, h]

theorem projRegs_of_agree {a b : State} (h : Agree userLocs a.regs b.regs) : projRegs b = projRegs a := by
  have g : ∀ l ∈ userLocs, l.copy a.regs b.regs = b.regs := h
  have hpc := get_of_copy (fun r => r._PC) (g (.field ._PC) (by decide +kernel)) rfl
  have hsp := get_of_copy (fun r => r.SP_EL0) (g (.field .SP_EL0) (by decide +kernel)) rfl
  have hcr := get_of_copy (fun r => r.FPCR) (g (.field .FPCR) (by decide +kernel)) rfl
  have hsr := get_of_copy (fun r => r.FPSR) (g (.field .FPSR) (by decide +kernel)) rfl
  have hel := get_of_copy (fun r => r.PSTATE.EL) (g (.pstate .EL) (by decide +kernel)) rfl
  have hN := get_of_copy (fun r => r.PSTATE.N) (g .nzcv (by decide +kernel)) rfl
  have hZ := get_of_copy (fun r => r.PSTATE.Z) (g .nzcv (by decide +kernel)) rfl
  have hC := get_of_copy (fun r => r.PSTATE.C) (g .nzcv (by decide +kernel)) rfl
  have hV := get_of_copy (fun r => r.PSTATE.V) (g .nzcv (by decide +kernel)) rfl
  have hb : ∀ k : Bank_BitVec_64, Loc.bBitVec_64 k ∈ userLocs → b.regs.bank_BitVec_64 k = a.regs.bank_BitVec_64 k :=
    fun k hk => get_of_copy (fun r => r.bank_BitVec_64 k) (g _ hk) (by simp [Loc.copy])
  have hg : ∀ i : Fin 31, b.regs.gpr[i] = a.regs.gpr[i] := fun i =>
    get_of_copy (fun r => r.gpr[i]) (g (.gpr i) (by simp [userLocs, List.mem_finRange])) (by simp [Loc.copy])
  have hz : ∀ i : Fin 32, b.regs._Z[i] = a.regs._Z[i] := fun i =>
    get_of_copy (fun r => r._Z[i]) (g (.z i) (by simp [userLocs, List.mem_finRange])) (by simp [Loc.copy])
  have h1 := hb .TPIDR_EL0 (by decide +kernel)
  have h2 := hb .TPIDRRO_EL0 (by decide +kernel)
  have h3 := hb .ELR_EL1 (by decide +kernel)
  have h4 := hb .ELR_EL2 (by decide +kernel)
  have h5 := hb .ELR_EL3 (by decide +kernel)
  have h6 := hb .SPSR_EL1 (by decide +kernel)
  have h7 := hb .SPSR_EL2 (by decide +kernel)
  have h8 := hb .SPSR_EL3 (by decide +kernel)
  unfold projRegs elrAt spsrAt
  simp only [hpc, hsp, hcr, hsr, hel, hN, hZ, hC, hV, h1, h2, h3, h4, h5, h6, h7, h8, hg, hz]

end

end IsaWitness.Std.Cycle.Proof
