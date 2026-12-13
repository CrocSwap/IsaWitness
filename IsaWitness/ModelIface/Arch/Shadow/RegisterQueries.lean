/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.VectorTransfer.CopyProgram.ReadGeneral
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Catch
public import IsaWitness.ModelIface.Arch.Exception.Internal.Only
public import IsaWitness.ModelIface.Arch.VectorTransfer.CopyProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Arch.LoadStore.Pair
public import IsaWitness.ModelIface.Arch.Kit.LoadStore.LS64V0
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Igp
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Direct model links for the register views used across the debug and translation proofs. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Shadow

set_option autoImplicit false

theorem edeccr_read_value (s : State) :
    EDECCR_read () s = .ok (Debug.Off.edeccrValue s) s := rfl

theorem osec_read (s : State) :
    readReg Register.OSECCR_EL1 s = .ok (Exception.osec s) s := rfl

theorem vectorTransfer_readGpr_run (n : Fin 32) (s : State) :
    X_read n.val 64 s = .ok (Forms.VectorTransfer.readGpr n s.regs) s :=
  Forms.VectorTransfer.readGeneral_run .double n s

theorem setInGuardedPage_run (g : Bool) (s : State) :
    SetInGuardedPage g s = .ok () (Translate.Proof.igp g s) := rfl

theorem spe_gpr_run (s : State) :
    SPESampleGeneralPurposeLoadStore () s = .ok () { s with regs := LdstKit.speGPR s.regs } := rfl

-- CORE: Translate the model's PA[55:16] comparison into the view's natural-number page coordinate.
/-- The physical memory operations' device-page comparison, before any access-size guard. -/
theorem isMMIO_pageBits (pa : BitVec 56) :
    Translate.isMMIO pa.toNat =
      ((pa.extractLsb' 16 40 == GIC_BASE.zeroExtend 40) ||
        (pa.extractLsb' 16 40 == UART_BASE.zeroExtend 40)) := by
  have hi : (pa.extractLsb' 16 40).toNat = pa.toNat >>> 16 := by
    rw [BitVec.extractLsb'_toNat]
    apply Nat.mod_eq_of_lt
    rw [Nat.shiftRight_eq_div_pow]
    change pa.toNat / (2 ^ 16) < 2 ^ 40
    have bound : pa.toNat < 2 ^ 56 := pa.isLt
    omega
  have bitEq (x y : BitVec 40) : (x == y) = (x.toNat == y.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  have gic : (GIC_BASE.zeroExtend 40).toNat = GIC_BASE.toNat := by decide
  have uart : (UART_BASE.zeroExtend 40).toNat = UART_BASE.toNat := by decide
  simp only [Translate.isMMIO, bitEq, hi, gic, uart]

theorem pair_bigEndProg_run (s : State) (ctx : ReadyBtiStep.ExecutionConfig s.regs)
    (k : Bool → Prog) :
    (BigEndian .AccessType_GPR >>= fun b => (k b).run) s = (LdstKit.bigEndProg k).run s := by
  rw [Regime.bind_okS (LdstKit.bigEndian_run s ctx.el0 ctx.aarch64 ctx.noAArch32Above ctx.aa64el0)]
  simp [LdstKit.bigEndProg, LdstKit.bigEndState, Prog.run_bump, Prog.run_skip, Prog.run_peek,
    Regime.bump_regs, skipState_regs]

theorem userSysReg_access_model (r : UserSysReg) (target : BitVec 5) (read : Bool) :
    UserSysReg.access r target read = (do
      AArch64_CheckSystemAccess r.op0 r.op1 r.crn r.crm r.op2 target (if read then 1#1 else 0#1)
      execute_aarch64_instrs_system_register_system read r.crm.toNat r.crn.toNat r.op0.toNat
        r.op1.toNat r.op2.toNat target.toNat : SailM Unit) := rfl

/-- The output width stored in the translation configuration comes from the
model's physical-address-size query for the walk parameters. -/
theorem cfg_oaBits {s : State} {va : BitVec 64} {c : Translate.Cfg} {wp : S1TTWParams}
    (facts : Translate.Proof.CfgFacts s va c wp) :
    ∃ o, Translate.runVal (AArch64_PhysicalAddressSize wp.d128 wp.ps wp.tgx) s = some o ∧
      c.oaBits = o.toNat :=
  facts.oa

/-- The EL0 LS64 descriptor program runs the model query before its continuation. -/
theorem accLS64Prog_model (memop : MemOp) (tagchecked : Bool) (k : AccessDescriptor → Prog)
    (s : State) (ready : MemStep.MemReady s) :
    (LdstKit.accLS64Prog memop tagchecked k).run s =
      (CreateAccDescLS64 memop tagchecked >>= fun d => (k d).run) s := by
  rw [LdstKit.accLS64Prog_run, Regime.bind_okS (LdstKit.createAccDescLS64_run memop tagchecked s
      ready)]

/-- An earlier EL1 or EL2 trap bypasses the EL3 undefined-instruction query. -/
theorem lsoUndef_model (s : State) :
    ((if LdstKit.lsoTrapB s.regs then pure false else EL3SDDUndef ()) : SailM Bool) s =
      .ok (LdstKit.lsoUndef s.regs) s := by
  by_cases trap : LdstKit.lsoTrapB s.regs = true <;>
    simp [LdstKit.lsoUndef, trap, SimdAccess.el3TrapUndefined_run, pure, EStateM.pure]


end IsaWitness.Std.Shadow
