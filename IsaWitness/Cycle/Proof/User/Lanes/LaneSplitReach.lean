/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.FetchProjection
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs

public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3V2
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.SimdAccess

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [hEC : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]

variable {canon inv : InventoryWitnesses} {s sF sX : State} {c : Translate.Cfg}
  {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
  (hCL : ArchFacts.CfgAtControlLocal) (hS4 : s4_fetchInstr_stmt)
  (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF sX drawn w)
include hCL hS4 H reach

/-- X1 and the low 128 bits of V0 at case entry, even after setting the decode latch. -/
theorem laneSplitEntryRegs (see : Int) :
    (projRegs {sX with regs := Register.SEE.set see sX.regs}).gpr 1 = (projRegs s).gpr 1 ∧
    (projRegs {sX with regs := Register.SEE.set see sX.regs}).vlow 0 = (projRegs s).vlow 0 := by
  rw [← projRegs_of_reachExec hCL hS4 H reach]
  exact ⟨rfl, rfl⟩

/-- A successful fetch with no translation update leaves the entire physical map unchanged. -/
theorem laneSplitEntryMem {pa : Nat}
    (noneAt : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, none)) :
    sX.mem = s.mem := by
  obtain ⟨s4, rf, fetch, mid⟩ := reach
  obtain ⟨_, cf, _, _, _, _, _, alt, hm, _, _, _, _, ok, mem, _⟩ :=
    fetchInstr_ok_facts_v2 hCL hF.singleAlt hS4 H rf fetch
  obtain ⟨x, step, _, kept, _⟩ := hEC.userMid_step sF .__A64 w cf
  have eq := (EStateM.Result.ok.inj (step.symm.trans mid)).2
  subst x
  rw [kept, mem]
  rw [← hF.ifetchAcc_access H.hacc] at noneAt
  unfold okResult at noneAt
  split at noneAt
  · rename_i alts
    rw [alts, List.mem_singleton] at hm
    subst alt
    cases noneAt
    rfl
  · contradiction

/-- In particular, both eight-byte ranges used by the split LD2 read are preserved. -/
theorem fetchNoUpdateReads {pa : Nat}
    (noneAt : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, none))
    (i : Fin 8) :
    sX.mem.get? (0xff8 + i.val) = s.mem.get? (0xff8 + i.val) ∧
    sX.mem.get? (0x1000 + i.val) = s.mem.get? (0x1000 + i.val) := by
  rw [laneSplitEntryMem hCL hS4 H reach noneAt]
  exact ⟨rfl, rfl⟩

/-- The fetch prelude, userMid and the SEE write preserve the six SIMD guard observations. -/
theorem laneSplitEntrySimd (see : Int) :
    hostAt (Register.SEE.set see sX.regs) = hostAt s.regs ∧
    el2At (Register.SEE.set see sX.regs) = el2At s.regs ∧
    el2TrapUsesFpen (Register.SEE.set see sX.regs) = el2TrapUsesFpen s.regs ∧
    el2TrapFpenDisabled (Register.SEE.set see sX.regs) = el2TrapFpenDisabled s.regs ∧
    (hasEL3 (Register.SEE.set see sX.regs) && el3TrapEnabled (Register.SEE.set see sX.regs)) =
      (hasEL3 s.regs && el3TrapEnabled s.regs) ∧
    streaming (Register.SEE.set see sX.regs) = streaming s.regs := by
  obtain ⟨s4, rf, fetch, mid⟩ := reach
  obtain ⟨regsF, cf, _, regs4, _⟩ := fetchInstr_ok_facts_v2 hCL hF.singleAlt hS4 H rf fetch
  obtain ⟨x, step, _, _, _, _, _, rest⟩ := hEC.userMid_step sF .__A64 w cf
  have eq := (EStateM.Result.ok.inj (step.symm.trans mid)).2
  subst x
  have keep (l : Loc) (hd : ∀ l' ∈ IsaWitness.ModelIface.Step.S3ExecChain.userMidFp,
      LocAlg.overlap l l' = false) : l.copy sX.regs sF.regs = sF.regs := by
    have comm := LocAlg.copy_restore_comm hd sX.regs sF.regs sX.regs
    rw [rest, LocAlg.copy_self] at comm
    exact comm.trans rest
  have e0 : sX.regs.FeatureImpl = s.regs.FeatureImpl := by
    have eq := congrArg (fun r : Regs => r.FeatureImpl)
      (keep (.field .FeatureImpl) (by decide))
    simp only [Loc.copy] at eq
    have mid : sF.regs.FeatureImpl = s4.regs.FeatureImpl := by
      rw [regsF]; rfl
    exact eq.trans (mid.trans (by rw [regs4]; rfl))
  have e1 : sX.regs.PSTATE.SM = s.regs.PSTATE.SM := by
    have eq := congrArg (fun r : Regs => r.PSTATE.SM)
      (keep (.pstate .SM) (by decide))
    simp only [Loc.copy, PField.set, PField.get] at eq
    have mid : sF.regs.PSTATE.SM = s4.regs.PSTATE.SM := by
      rw [regsF]; rfl
    exact eq.trans (mid.trans (by rw [regs4]; rfl))
  have e2 : sX.regs.bank_BitVec_64 .SCR_EL3 = s.regs.bank_BitVec_64 .SCR_EL3 := by
    have eq := congrArg (fun r : Regs => r.bank_BitVec_64 .SCR_EL3)
      (keep (.bBitVec_64 .SCR_EL3) (by decide))
    simp only [Loc.copy] at eq
    have mid : sF.regs.bank_BitVec_64 .SCR_EL3 = s4.regs.bank_BitVec_64 .SCR_EL3 := by
      rw [regsF]; rfl
    exact eq.trans (mid.trans (by rw [regs4]; rfl))
  have e3 : sX.regs.bank_BitVec_64 .HCR_EL2 = s.regs.bank_BitVec_64 .HCR_EL2 := by
    have eq := congrArg (fun r : Regs => r.bank_BitVec_64 .HCR_EL2)
      (keep (.bBitVec_64 .HCR_EL2) (by decide))
    simp only [Loc.copy] at eq
    have mid : sF.regs.bank_BitVec_64 .HCR_EL2 = s4.regs.bank_BitVec_64 .HCR_EL2 := by
      rw [regsF]; rfl
    exact eq.trans (mid.trans (by rw [regs4]; rfl))
  have e4 : sX.regs.bank_BitVec_64 .CPTR_EL2 = s.regs.bank_BitVec_64 .CPTR_EL2 := by
    have eq := congrArg (fun r : Regs => r.bank_BitVec_64 .CPTR_EL2)
      (keep (.bBitVec_64 .CPTR_EL2) (by decide))
    simp only [Loc.copy] at eq
    have mid : sF.regs.bank_BitVec_64 .CPTR_EL2 = s4.regs.bank_BitVec_64 .CPTR_EL2 := by
      rw [regsF]; rfl
    exact eq.trans (mid.trans (by rw [regs4]; rfl))
  have e5 : sX.regs.bank_BitVec_64 .CPTR_EL3 = s.regs.bank_BitVec_64 .CPTR_EL3 := by
    have eq := congrArg (fun r : Regs => r.bank_BitVec_64 .CPTR_EL3)
      (keep (.bBitVec_64 .CPTR_EL3) (by decide))
    simp only [Loc.copy] at eq
    have mid : sF.regs.bank_BitVec_64 .CPTR_EL3 = s4.regs.bank_BitVec_64 .CPTR_EL3 := by
      rw [regsF]; rfl
    exact eq.trans (mid.trans (by rw [regs4]; rfl))
  change hostAt sX.regs = hostAt s.regs ∧
    el2At sX.regs = el2At s.regs ∧
    el2TrapUsesFpen sX.regs = el2TrapUsesFpen s.regs ∧
    el2TrapFpenDisabled sX.regs = el2TrapFpenDisabled s.regs ∧
    (hasEL3 sX.regs && el3TrapEnabled sX.regs) =
      (hasEL3 s.regs && el3TrapEnabled s.regs) ∧
    streaming sX.regs = streaming s.regs
  simp only [hostAt, el2At, hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed,
    hostBits, el2TrapUsesFpen, el2TrapFpenDisabled, el3TrapEnabled, streaming, featureAt,
    Register.SCR_EL3, Register.HCR_EL2, Register.CPTR_EL2,
    Register.CPTR_EL3, Regs.ref_BitVec_64, e0, e1, e2, e3, e4, e5, and_self]

end IsaWitness.Cycle.Proof.User.Lanes
