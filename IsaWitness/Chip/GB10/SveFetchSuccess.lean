/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Std.Cycle.Proof.S3CycleEvents
public import IsaWitness.Chip.GB10.SveFetchFacts
public import IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S3Parts
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
variable {s s4 : State} {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

public theorem sve_fetch_success {w : BitVec 32} (H : SveFetchHyp s c acc)
    (rf : ReachFetch s s4 drawn) (aligned : s.regs._PC.toNat % 4 = 0)
    (view : fetchWord? s s.regs._PC = some w) : ∃ sF sX, ReachExec s sF sX drawn w := by
  obtain ⟨_,_,pc,_,_,_,_,fw,scope,_⟩ := sve_s4_chain _ _ _ H H.hnoReset s4 drawn rf
  have mapped : InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  have base : FetchScope s :=
    ⟨⟨H.ready.el0,H.ready.aarch64,H.hnoIllegal,aligned,H.noStep⟩,
      H.ready.cfg.debugOff.mdscr.1,⟨acc,c,H.hacc,mapped⟩⟩
  have v4 : fetchWord? s4 s4.regs._PC = some w := by rw [fw,pc]; exact view
  obtain ⟨sF,_,_,_,hF,_⟩ := s4_fetchInstr_mapped s4 (scope base) _ v4
  rw [pc] at hF
  obtain ⟨_,_,_,step,_⟩ := sve_fetchInstr_ok_facts _ _ _ H H.hnoReset H.noResidual H.hnoIllegal
    H.syncCfg H.nonSecure s4 drawn rf _ sF hF
  obtain ⟨sX,mid⟩ := userMid_ok sF .__A64 w step
  exact ⟨sF,sX,s4,rf,hF,mid⟩

public theorem sve_fetch_mapped (H : SveFetchHyp s c acc) (rf : ReachFetch s s4 drawn)
    (aligned : s.regs._PC.toNat % 4 = 0) {alt : Translate.Alt}
    (ha : alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts)
    {pa a g p} (ok : alt.outcome = .ok pa a g p) :
    ∃ sF sX, ReachExec s sF sX drawn (Cycle.readWordLE (applyUpdate c.ee s.mem alt.update) pa) := by
  apply sve_fetch_success H rf aligned
  cases H.tr with
  | fault k l _ _ hf => rw [hf alt ha] at ok; cases ok
  | mapped scope _ allOk =>
    obtain ⟨_,_,_,_,mapped,mmio,_,back⟩ := allOk alt ha
    rw [ok] at mapped
    cases mapped
    refine fetchWord_readWordLE s _ c pa alt.update scope.cfg aligned ?_ mmio back
    obtain ⟨a', _, _, ha', _, hfa, _, _⟩ := ifetchAcc_run H.hacc
    rw [ha'] at hfa
    rw [← hfa]
    have len := Translate.singleAlt c (memOf s) (accessOf acc true) s.regs._PC H.noResidual
    generalize (translate c (memOf s) (accessOf acc true) s.regs._PC) = r at ha len ⊢
    unfold okResult
    cases hl : r.alts with
    | nil => simp [hl] at ha
    | cons x xs =>
      rw [hl] at len ha
      cases xs with
      | cons => simp at len
      | nil =>
        obtain rfl := List.mem_singleton.mp ha
        cases alt with
        | mk o u => simp only at ok; subst o; rfl

end IsaWitness.Chip.GB10
