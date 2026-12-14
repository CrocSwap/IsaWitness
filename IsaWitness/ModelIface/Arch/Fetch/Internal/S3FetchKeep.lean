/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.AbsTactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
include hMF

/-!
# Simultaneous `_EDSCR` + `ShouldAdvanceIT` + `ShouldAdvanceSS` write-keep (`S3FetchKeep`)

Proves `cfgAt`, `fetchWord?`, `ifetchAcc`, and `InScope` are invariant across the
pre-fetch writes (`EDSCR.PipeAdv`, `ShouldAdvanceIT`, `ShouldAdvanceSS`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Arch.S3FetchKeep

def fetchPrefSameRegs (a b : Regs) : Prop :=
  sameRegs Register._EDSCR a b ∨
  sameRegs Register.ShouldAdvanceIT a b ∨
  sameRegs Register.ShouldAdvanceSS a b

@[irreducible] def Keep {α : Type} (p : IsaWitness.Std.Kit.Closure.M α) : Prop :=
  WKeep Register._EDSCR p ∧
  WKeep Register.ShouldAdvanceIT p ∧
  WKeep Register.ShouldAdvanceSS p

theorem Keep.iff {α : Type} (p : IsaWitness.Std.Kit.Closure.M α) :
    Keep p ↔ WKeep Register._EDSCR p ∧ WKeep Register.ShouldAdvanceIT p ∧
      WKeep Register.ShouldAdvanceSS p := by
  unfold Keep; exact Iff.rfl

theorem Keep.closed : ClosedRL fetchPrefSameRegs @Keep where
  pure a := (Keep.iff _).2
    ⟨(wClosed Register._EDSCR).pure a, (wClosed Register.ShouldAdvanceIT).pure a,
     (wClosed Register.ShouldAdvanceSS).pure a⟩
  bind p f hp hf := (Keep.iff _).2
    ⟨(wClosed Register._EDSCR).bind p f ((Keep.iff _).1 hp).1
       (fun x => ((Keep.iff _).1 (hf x)).1),
     (wClosed Register.ShouldAdvanceIT).bind p f ((Keep.iff _).1 hp).2.1
       (fun x => ((Keep.iff _).1 (hf x)).2.1),
     (wClosed Register.ShouldAdvanceSS).bind p f ((Keep.iff _).1 hp).2.2
       (fun x => ((Keep.iff _).1 (hf x)).2.2)⟩
  throw e := (Keep.iff _).2
    ⟨(wClosed Register._EDSCR).throw e, (wClosed Register.ShouldAdvanceIT).throw e,
     (wClosed Register.ShouldAdvanceSS).throw e⟩
  readReg r hr := (Keep.iff _).2
    ⟨(wClosed Register._EDSCR).readReg r (fun a b h => hr a b (.inl h)),
     (wClosed Register.ShouldAdvanceIT).readReg r (fun a b h => hr a b (.inr (.inl h))),
     (wClosed Register.ShouldAdvanceSS).readReg r (fun a b h => hr a b (.inr (.inr h)))⟩
  logEvent e := (Keep.iff _).2
    ⟨(wClosed Register._EDSCR).logEvent e, (wClosed Register.ShouldAdvanceIT).logEvent e,
     (wClosed Register.ShouldAdvanceSS).logEvent e⟩
  occLabel n := (Keep.iff _).2
    ⟨(wClosed Register._EDSCR).occLabel n, (wClosed Register.ShouldAdvanceIT).occLabel n,
     (wClosed Register.ShouldAdvanceSS).occLabel n⟩
  chooseAt q l := (Keep.iff _).2
    ⟨(wClosed Register._EDSCR).chooseAt q l, (wClosed Register.ShouldAdvanceIT).chooseAt q l,
     (wClosed Register.ShouldAdvanceSS).chooseAt q l⟩
  choose q := (Keep.iff _).2
    ⟨(wClosed Register._EDSCR).choose q, (wClosed Register.ShouldAdvanceIT).choose q,
     (wClosed Register.ShouldAdvanceSS).choose q⟩
  writeByte a v := (Keep.iff _).2
    ⟨(wClosed Register._EDSCR).writeByte a v, (wClosed Register.ShouldAdvanceIT).writeByte a v,
     (wClosed Register.ShouldAdvanceSS).writeByte a v⟩
  tryCatch p h hp hh := (Keep.iff _).2
    ⟨(wClosed Register._EDSCR).tryCatch p h ((Keep.iff _).1 hp).1
       (fun e => ((Keep.iff _).1 (hh e)).1),
     (wClosed Register.ShouldAdvanceIT).tryCatch p h ((Keep.iff _).1 hp).2.1
       (fun e => ((Keep.iff _).1 (hh e)).2.1),
     (wClosed Register.ShouldAdvanceSS).tryCatch p h ((Keep.iff _).1 hp).2.2
       (fun e => ((Keep.iff _).1 (hh e)).2.2)⟩

theorem Keep.writeReg {τ : Type} (r : RegisterRef Regs τ) (v : τ)
    (hE : ∀ w s, Register._EDSCR.set w (r.set v s) = r.set v (Register._EDSCR.set w s))
    (hI : ∀ w s, Register.ShouldAdvanceIT.set w (r.set v s) =
      r.set v (Register.ShouldAdvanceIT.set w s))
    (hS : ∀ w s, Register.ShouldAdvanceSS.set w (r.set v s) =
      r.set v (Register.ShouldAdvanceSS.set w s)) :
    Keep (Sail.ConcurrencyInterfaceV1.PreSail.writeReg r v) :=
  (Keep.iff _).2 ⟨writeRegW _ _ _ hE, writeRegW _ _ _ hI, writeRegW _ _ _ hS⟩

private theorem runVal_write {α τ : Type} {r : RegisterRef Regs τ} {f : SailM α} (h : WKeep r f)
    (v : τ) (s : State) : runVal f (W r v s) = runVal f s := by
  have eqRun := run_eq r h v s
  change f (W r v s) = _ at eqRun
  unfold runVal
  rw [eqRun]
  cases f s <;> rfl

set_option hygiene false in
macro "s3f_reg" : tactic =>
  `(tactic| (intro a b h; rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> rfl))

set_option hygiene false in
macro "s3f_tac " pfx:ident : tactic =>
  `(tactic| repeat (first
    | ev_abs_let_beta
    | rl_heads Keep.closed resolving s3f_reg
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
        refine Keep.writeReg _ _ ?_ ?_ ?_ <;> wk_reg)
    | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg;
        refine Keep.writeReg _ _ ?_ ?_ ?_ <;> wk_reg)
    | ev_known_inst $pfx
    | rl_prims Keep.closed resolving s3f_reg
    | (ev_unfold_head)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

#prop_gen ArmFull.Functions.TranslationRegime Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.EL2Enabled Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.HaveRME Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.Have52BitPAExt Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.AArch64_PAMax Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults Keep S3FAuto by s3f_tac S3FAuto
#prop_gen ArmFull.Functions.CreateAccDescIFetch Keep S3FAuto by s3f_tac S3FAuto

private theorem cfgAt_of_wkeep {τ : Type} {R : RegisterRef Regs τ}
    (hTlb : ∀ v r, Register.__tlb_enabled.get (R.set v r) = Register.__tlb_enabled.get r)
    (hTcr1 : ∀ v r, Register.TCR_EL1.get (R.set v r) = Register.TCR_EL1.get r)
    (hTcr2 : ∀ v r, Register.TCR_EL2.get (R.set v r) = Register.TCR_EL2.get r)
    (hRegime : ∀ x, WKeep R (TranslationRegime x))
    (hS1En : ∀ x y, WKeep R (AArch64_S1Enabled x y))
    (hEL2 : ∀ x, WKeep R (EL2Enabled x))
    (hRME : ∀ x, WKeep R (HaveRME x))
    (hWP : ∀ x y z, WKeep R (AArch64_GetS1TTWParams x y z))
    (hTG : ∀ x, WKeep R (AArch64_HaveS1TG x))
    (hPOE : ∀ x y, WKeep R (AArch64_S1E0POEnabled x y))
    (hMin : ∀ w x y z, WKeep R (AArch64_S1MinTxSZ w x y z))
    (hMax : ∀ x, WKeep R (AArch64_MaxTxSZ x))
    (hMair : ∀ x y, WKeep R (S1ConstrainUnpredictableRESMAIR x y))
    (hEPD : ∀ x y, WKeep R (AArch64_S1EPD x y))
    (hTTBR : ∀ x y, WKeep R (AArch64_S1TTBR x y))
    (h52 : ∀ x, WKeep R (Have52BitPAExt x))
    (hPAMax : ∀ x, WKeep R (AArch64_PAMax x))
    (hPASz : ∀ x y z, WKeep R (AArch64_PhysicalAddressSize x y z))
    (hDC : ∀ x, WKeep R (AArch64_S1DCacheEnabled x))
    (hIC : ∀ x, WKeep R (AArch64_S1ICacheEnabled x))
    (hImp : ∀ x, WKeep R (__IMPDEF_boolean x))
    (hNT : ∀ {k_N} x y, WKeep R (@AArch64_BlocknTFaults k_N x y))
    (s : State) (v : τ) (va : BitVec 64) : cfgAt (W R v s) va = cfgAt s va := by
  unfold cfgAt
  simp only [runVal_write (hRegime _), runVal_write (hS1En _ _), runVal_write (hEL2 _),
    runVal_write (hRME _), runVal_write (hWP _ _ _), runVal_write (hTG _),
    runVal_write (hPOE _ _), runVal_write (hMin _ _ _ _), runVal_write (hMax _),
    runVal_write (hMair _ _), runVal_write (hEPD _ _), runVal_write (hTTBR _ _),
    runVal_write (h52 _), runVal_write (hPAMax _), runVal_write (hPASz _ _ _),
    runVal_write (hDC _), runVal_write (hIC _), runVal_write (hImp _),
    runVal_write (hNT _ _),
    show Register.__tlb_enabled.get (W R v s).regs = Register.__tlb_enabled.get s.regs from
      hTlb v s.regs,
    show Register.TCR_EL1.get (W R v s).regs = Register.TCR_EL1.get s.regs from hTcr1 v s.regs,
    show Register.TCR_EL2.get (W R v s).regs = Register.TCR_EL2.get s.regs from hTcr2 v s.regs]

theorem cfgAt_edscr (s : State) (v : BitVec 32) (va : BitVec 64) :
    cfgAt (W Register._EDSCR v s) va = cfgAt s va :=
  cfgAt_of_wkeep (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.TranslationRegime x)).1)
    (fun x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1Enabled x y)).1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.EL2Enabled x)).1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.HaveRME x)).1)
    (fun x y z => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_GetS1TTWParams x y z)).1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_HaveS1TG x)).1)
    (fun x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1E0POEnabled x y)).1)
    (fun w x y z => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1MinTxSZ w x y z)).1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_MaxTxSZ x)).1)
    (fun x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR x y)).1)
    (fun x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1EPD x y)).1)
    (fun x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1TTBR x y)).1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.Have52BitPAExt x)).1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_PAMax x)).1)
    (fun x y z => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_PhysicalAddressSize x y z)).1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1DCacheEnabled x)).1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1ICacheEnabled x)).1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.__IMPDEF_boolean x)).1)
    (fun {_} x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_BlocknTFaults x y)).1)
    s v va

theorem cfgAt_it (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.ShouldAdvanceIT b s) va = cfgAt s va :=
  cfgAt_of_wkeep (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.TranslationRegime x)).2.1)
    (fun x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1Enabled x y)).2.1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.EL2Enabled x)).2.1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.HaveRME x)).2.1)
    (fun x y z => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_GetS1TTWParams x y z)).2.1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_HaveS1TG x)).2.1)
    (fun x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1E0POEnabled x y)).2.1)
    (fun w x y z => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1MinTxSZ w x y z)).2.1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_MaxTxSZ x)).2.1)
    (fun x y =>
      ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR x y)).2.1)
    (fun x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1EPD x y)).2.1)
    (fun x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1TTBR x y)).2.1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.Have52BitPAExt x)).2.1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_PAMax x)).2.1)
    (fun x y z =>
      ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_PhysicalAddressSize x y z)).2.1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1DCacheEnabled x)).2.1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1ICacheEnabled x)).2.1)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.__IMPDEF_boolean x)).2.1)
    (fun {_} x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_BlocknTFaults x y)).2.1)
    s b va

theorem cfgAt_ss (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.ShouldAdvanceSS b s) va = cfgAt s va :=
  cfgAt_of_wkeep (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.TranslationRegime x)).2.2)
    (fun x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1Enabled x y)).2.2)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.EL2Enabled x)).2.2)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.HaveRME x)).2.2)
    (fun x y z => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_GetS1TTWParams x y z)).2.2)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_HaveS1TG x)).2.2)
    (fun x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1E0POEnabled x y)).2.2)
    (fun w x y z => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1MinTxSZ w x y z)).2.2)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_MaxTxSZ x)).2.2)
    (fun x y =>
      ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR x y)).2.2)
    (fun x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1EPD x y)).2.2)
    (fun x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1TTBR x y)).2.2)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.Have52BitPAExt x)).2.2)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_PAMax x)).2.2)
    (fun x y z =>
      ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_PhysicalAddressSize x y z)).2.2)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1DCacheEnabled x)).2.2)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_S1ICacheEnabled x)).2.2)
    (fun x => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.__IMPDEF_boolean x)).2.2)
    (fun {_} x y => ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.AArch64_BlocknTFaults x y)).2.2)
    s b va

theorem ifetchAcc_edscr (s : State) (v : BitVec 32) :
    ifetchAcc (W Register._EDSCR v s) = ifetchAcc s :=
  runVal_write ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.CreateAccDescIFetch ())).1 v s

theorem ifetchAcc_it (s : State) (b : Bool) :
    ifetchAcc (W Register.ShouldAdvanceIT b s) = ifetchAcc s :=
  runVal_write ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.CreateAccDescIFetch ())).2.1 b s

theorem ifetchAcc_ss (s : State) (b : Bool) :
    ifetchAcc (W Register.ShouldAdvanceSS b s) = ifetchAcc s :=
  runVal_write ((Keep.iff _).1 (S3FAuto.ArmFull.Functions.CreateAccDescIFetch ())).2.2 b s

theorem cfgAt_pref (s s4 : State) (v : BitVec 32) (va : BitVec 64)
    (hregs : s4.regs = (W Register.ShouldAdvanceSS true
      (W Register.ShouldAdvanceIT false (W Register._EDSCR v s))).regs) :
    cfgAt s4 va = cfgAt s va := by
  have h1 := hFT.cfgAt_regs_only (W Register.ShouldAdvanceSS true
    (W Register.ShouldAdvanceIT false (W Register._EDSCR v s))) s4 va hregs
  rw [h1, cfgAt_ss, cfgAt_it, cfgAt_edscr]

theorem fetchWord_pref (s s4 : State) (v : BitVec 32) (va : BitVec 64)
    (hregs : s4.regs = (W Register.ShouldAdvanceSS true
      (W Register.ShouldAdvanceIT false (W Register._EDSCR v s))).regs)
    (hmem : s4.mem = s.mem) :
    fetchWord? s4 va = fetchWord? s va := by
  have hbyte (x : BitVec 64) : el0FetchByte? s4 x = el0FetchByte? s x := by
    unfold el0FetchByte? memOf
    rw [cfgAt_pref s s4 v x hregs, hmem]
  unfold fetchWord?
  rw [hbyte, hbyte, hbyte, hbyte]

end IsaWitness.ModelIface.Arch.S3FetchKeep
