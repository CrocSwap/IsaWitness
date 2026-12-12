module
public import IsaWitness.Std.Cycle.Proof.DcVa.Defs
public import IsaWitness.Std.Arch.Translate.Internal.L2.DcTopAddr
import IsaWitness.Std.Cycle.Proof.S3StoreOrdered
import IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false
variable {W : Footprint} {sX s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}

/-- Any actual descriptor write is the update of a walk from the current state.
An absent update keeps the memory unchanged, including on a fault. -/
private theorem cacheFrame (hs : ExecInvW W sX s) (I : DcScope s va acc c)
    {o : Translate.Outcome} {up : Option LeafUpdate} {evs : List Event}
    (frame : FrameUpd c.ee s t evs up) (ev : DcEvidence c (memOf s) acc va o up) :
    ExecInvW W sX t := by
  obtain ⟨hr, hm, _, _, _, _, ht⟩ := frame
  cases up with
  | none => exact execInvW_same hr hm ht hs
  | some lu =>
    obtain ⟨a, alt, member, eq⟩ := ev.1 lu rfl
    exact execInvW_walkUpdate hs I.cfg member hr (by rw [eq]; exact hm) ht

/-- Every outcome of an aligned cache translation satisfies the cycle contract. -/
public theorem dcTranslateOutcome_cache (step : StDcS1) (hs : ExecInvW W sX s)
    (I : DcScope s va acc c) (size : Int) :
    DcTranslateOutcome W sX s (AArch64_TranslateAddress va acc true size s) := by
  obtain ⟨ad, u, hrun, o, up, evs, agree, frame, ev, fields⟩ := translateAddress_cache step I size
  have hu := cacheFrame hs I frame ev
  rw [hrun]
  refine ⟨?_, fun _ _ h => by cases h⟩
  intro ad' u' he
  cases he
  refine ⟨fun _ => hu, fun hf => ?_⟩
  cases o with
  | ok pa attrs ng gp =>
    simp only [Agrees] at agree
    simp only [IsFault, agree.2.1] at hf
    cases hf
  | fault k l =>
    simp only [Agrees] at agree
    obtain ⟨stage, gpc⟩ := fields k l rfl
    have level := ev.2.2 k l rfl
    obtain ⟨_, code, lvl, access⟩ := agree
    refine ⟨⟨?_, ?_, ?_, stage, gpc, ?_⟩, ?_, frame.1, frame.2.2.2.2.2.2, takenInv_of_execInvW hu⟩
    · rw [code]
      cases k <;> simp [FaultKind.code]
    · rw [lvl]; omega
    · rw [lvl]; omega
    · rw [access]; exact I.plain.2.2.2.1
    · rw [access]
      rcases I.kind.2 with h | h | h <;> rw [h.1] <;> rfl


/-- A successful cache descriptor constructor may change bookkeeping but
preserves registers, memory and tags at the translation boundary. -/
public theorem dcTranslateOutcome_bind (step : StDcS1) (hs : ExecInvW W sX s)
    (size : Int) {x : SailM AccessDescriptor} (hrun : x s = .ok acc t)
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags)
    (I : DcScope t va acc c) :
    DcTranslateOutcome W sX s ((x >>= fun a => AArch64_TranslateAddress va a true size) s) := by
  have h := dcTranslateOutcome_cache step (execInvW_same hr hm ht hs) I size
  rw [IsaWitness.Std.Regime.bind_okS hrun]
  refine ⟨fun ad u eq => ?_, h.2⟩
  obtain ⟨ok, fault⟩ := h.1 ad u eq
  refine ⟨ok, fun hf => ?_⟩
  obtain ⟨shape, nf, regs, tags, inv⟩ := fault hf
  exact ⟨shape, nf, regs.trans hr, tags.trans ht, inv⟩

end IsaWitness.Std.Cycle.Proof.DcVa
