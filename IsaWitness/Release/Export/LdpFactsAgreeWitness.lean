/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.LdpFactsAgree
public import IsaWitness.Release.TwoRun.CT0T6W3Cyc
public import IsaWitness.Release.TwoRun.DecodeNoErrRetWitness
public import IsaWitness.Release.TwoRun.CoreFrameWitness
/-!
# `Release.Export.LdpFactsAgreeWitness`: D2049 joint witnesses of `Export.LdpFactsAgree`

At the CT0 witness state `stK true` with the card's `LDP` word (`x1`-based pair at VA `0x48`):
`ldpReadFacts_of_agree`'s premises at `s = t = stK true`, and `ldpReadFacts_fetch`'s at the real
instruction fetch of `stK true`'s `PC` (`0x80`), `t` being `stK true` with the fetch walk's
access-flag update applied to memory.
-/

@[expose] public section
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Release.TwoRun IsaWitness.Std.Mem.Store IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Release.TwoRun.LdpScope IsaWitness.Release.TwoRun.LdpReadFacts
open IsaWitness.Release.TwoRun.LdpReadOk
open IsaWitness.Std.UserView (NonSecureCycle)
open IsaWitness.Release.Export.LtbCt0Witness (stK regs_stK secK)
namespace IsaWitness.Release.Export.LdpFactsAgreeWitness
set_option autoImplicit false

private theorem t16_stK (k : Bool) : (stK k).regs.«__ThisInstrEnc» ≠ .__T16 := by
  rw [regs_stK]; intro h; cases h

/-- **D2049 joint witness of `LdpFactsAgree.ldpReadFacts_of_agree`.** -/
theorem ldpReadFacts_of_agree_witness :
    ∃ (pubMem : Nat → Prop) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields)
      (s t : State),
      (Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs t.regs) ∧
      (t.mem = s.mem) ∧
      (ViewKeep.ViewKeep s t) ∧
      (ldpVA x t.regs = ldpVA x s.regs) ∧
      (UserView.StepReady t) ∧
      (NonSecureCycle t.regs) ∧
      (t.regs.«__ThisInstrEnc» ≠ .__T16) ∧
      (_get_EDSCR_Type_HDE (Register._EDSCR.get t.regs) = 0#1) ∧
      (LdpReadFacts.LdpReadFacts pubMem x s) :=
  ⟨fun p => ¬ secK p, ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩, stK true, stK true,
    fun l _ => IsaWitness.Std.UserView.LocAlg.copy_self l _, rfl,
    ViewKeep.viewKeep_of_cfg_mem (fun _ => rfl) rfl, rfl,
    (retDecodeNoErr_nonvacuous true).2.1, (coreFrame_nonvacuous true).2.2.1, t16_stK true,
    (CT0T6W3.fetchReady_stK true).hdeOff,
    IsaWitness.Release.Export.CT0LdpCard.ldpReadFacts_stK true⟩

/-- **D2049 joint witness of `LdpFactsAgree.ldpReadFacts_fetch`.** -/
theorem ldpReadFacts_fetch_witness :
    ∃ (pubMem : Nat → Prop) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields)
      (s t : State) (c : Cfg) (pa : Nat) (upd : Option LeafUpdate),
      (cfgAt s s.regs._PC = some c) ∧
      (okResult (translate c (memOf s) IsaWitness.Std.UserView.fetchAccess s.regs._PC) =
        some (pa, upd)) ∧
      (t.mem = applyUpdate c.ee s.mem upd) ∧
      (Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs t.regs) ∧
      (∀ y, cfgAt t y = cfgAt s y) ∧
      (ldpVA x t.regs = ldpVA x s.regs) ∧
      (UserView.StepReady t) ∧
      (NonSecureCycle t.regs) ∧
      (t.regs.«__ThisInstrEnc» ≠ .__T16) ∧
      (_get_EDSCR_Type_HDE (Register._EDSCR.get t.regs) = 0#1) ∧
      (LdpReadFacts.LdpReadFacts pubMem x s) := by
  have h := (CT0T6W3.codeAtK true).2.2.2.2.1
  unfold el0FetchPA? at h
  cases hc : cfgAt (stK true) (stK true).regs._PC with
  | none => simp [hc] at h
  | some c =>
  cases hr : okResult (translate c (memOf (stK true)) IsaWitness.Std.UserView.fetchAccess
      (stK true).regs._PC) with
  | none =>
    change okResult (translate c (memOf (stK true))
      { fetch := true, read := false, write := false, aligned := true } (stK true).regs._PC) =
      none at hr
    simp [hc, hr] at h
  | some r =>
  exact ⟨fun p => ¬ secK p, ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩, stK true,
    { stK true with mem := applyUpdate c.ee (stK true).mem r.2 }, c, r.1, r.2, hc, hr, rfl,
    fun l _ => IsaWitness.Std.UserView.LocAlg.copy_self l _,
    fun y => cfgAt_with_mem _ _ y, rfl,
    IsaWitness.Release.Export.CT0LdpCard.stepReady_same_regs (s := stK true) rfl
      (retDecodeNoErr_nonvacuous true).2.1,
    (coreFrame_nonvacuous true).2.2.1, t16_stK true, (CT0T6W3.fetchReady_stK true).hdeOff,
    IsaWitness.Release.Export.CT0LdpCard.ldpReadFacts_stK true⟩

end IsaWitness.Release.Export.LdpFactsAgreeWitness
