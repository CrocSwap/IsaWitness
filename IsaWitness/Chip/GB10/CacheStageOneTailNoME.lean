/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Translate.Internal.L2.Tail
import all IsaWitness.Std.Arch.Translate.Internal.L2.Tail

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate.Loop.StageLoopBodies

namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1900000
set_option Elab.async false

/-- The TLB-off stage-one tail completes using a checked leaf, with LS64 disabled. -/
theorem cacheS1Tail_runs {s s0 t : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (H : L4Hyp s s0 va c wp0 w) (acc : AccessDescriptor) (noLs64 : acc.ls64 = false)
    (lvl : Nat) (d : BitVec 64) (ws : TTWState) (da : AccessDescriptor) (ipa : AddressDescriptor)
    (descriptor : BitVec 128) (f : FaultRecord) (memDesc newDesc : BitVec 128)
    (a64 aligned : Bool) (same : t.regs = s0.regs)
    (leaf : f.statuscode = .Fault_None →
      (lvl = 3 ∨ c.blockOK lvl = true) ∧ ws.level = (lvl : Int) ∧
      ws.baseaddress.address.toNat = c.leafBase lvl d.toNat ∧
      ws.baseaddress.paspace = .PAS_NonSecure ∧ (ws.contiguous == 1#1) = c.contiguous lvl d.toNat) :
    RunsE (s1Tail c.regime va acc w (da, ipa, descriptor, f, memDesc, newDesc, a64, aligned, ws)) t
      (fun _ _ => True) (fun _ _ => False) := by
  have tlb : ArmFull.readReg Register.__tlb_enabled t = .ok false t := by
    have off : Register.__tlb_enabled.get t.regs = false := by rw [same, ← H.regs]; exact H.facts.tlb
    change EStateM.Result.ok (Register.__tlb_enabled.get t.regs) t = _
    rw [off]
  unfold s1Tail
  dsimp only
  refine RunsE.bind (RunsE.bind (RunsE.lift ⟨false, t, tlb, ?_⟩))
  refine RunsE.bind (RunsE.pure ?_)
  refine RunsE.pure ?_
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
  refine RunsE.ite ?_ ?_
  · intro _
    exact RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun _ _ _ => RunsE.pure trivial)
  · intro clean
    obtain ⟨legal, level, base, space, contiguous⟩ := leaf (flaggedFault f |>.mp (Bool.eq_false_iff.mpr clean))
    have output : RegsRuns (StageOA va w.d128 w.tgx ws) s0 (fun pa => pa.paspace = .PAS_NonSecure) := by
      intro v regs
      obtain ⟨pa, u, observed, frame, _⟩ := oa_ok s s0 va c wp0 w H lvl d ws legal level base contiguous v regs
      have source : StageOA va w.d128 w.tgx ws v = .ok pa u := by rwa [H.zero.1]
      exact ⟨pa, u, source, frame, ((oaSpace va w ws) v pa u source).trans space⟩
    refine RunsE.bind (RunsE.lift (Runs.regsRuns output same fun oa u g1 pas => ?_))
    refine RunsE.bind (RunsE.bind (RunsE.liftFrame (by frame2_tac) fun _ _ g2 => ?_))
    refine RunsE.liftFrame (by unfold undefined_MemoryAttributes; frame2_tac) fun _ v g3 => ?_
    have start := g1.trans (g2.trans g3)
    have atStart := start.1.trans same
    have ic := EvalTo.ofDetH (icache_det c.regime s0 H.facts.v1) H.facts.ic H.regs
    have dc := EvalTo.ofDetH (dcache_det c.regime s0 H.facts.v1) H.facts.dc H.regs
    refine RunsE.bind (RunsE.mono (fetchNC_runs c.regime acc ws.memattrs v s0 atStart c.icache ic)
      (fun fetch before hf => ?_) (fun _ _ fail => fail))
    refine RunsE.bind (RunsE.mono (P := fun _ finish => Frame v finish) ?_ ?_ (fun _ _ fail => fail))
    · apply RunsE.ite
      · intro _
        exact RunsE.bind (RunsE.lift (Runs.mono (normalNC_run before) fun _ _ h => RunsE.pure (hf.1.trans h.1)))
      · intro _
        refine RunsE.bind (RunsE.mono (dataNC_runs c.regime acc ws.memattrs before s0 (hf.1.1.trans atStart) c.dcache dc)
          (fun _ after hd => ?_) (fun _ _ fail => fail))
        refine RunsE.ite ?_ ?_
        · intro _
          refine RunsE.bind (RunsE.lift (Runs.mono (normalNC_run after) fun _ _ hn => ?_))
          refine RunsE.bind (RunsE.mono (tailTagChoice ws.memattrs _) (fun _ _ finish => ?_) (fun _ _ fail => fail))
          exact RunsE.pure (hf.1.trans (hd.1.trans (hn.1.trans finish)))
        · exact fun _ => RunsE.pure (hf.1.trans hd.1)
    · intro attrs after prepared
      refine RunsE.bind (RunsE.mono (tailEL2_off H _ after ((start.trans prepared).1.trans same))
        (fun _ z checked => ?_) (fun _ _ fail => fail))
      simp only [checked.2, noLs64, Bool.false_and, Bool.false_eq_true, ite_false]
      refine RunsE.bind (RunsE.pure ?_)
      refine RunsE.bind (RunsE.lift (Runs.mono (createAddress_run va oa _ z) fun ad result made => ?_))
      refine RunsE.bind (RunsE.lift ⟨DEFAULT_MECID, result, ?_, RunsE.pure trivial⟩)
      simpa only [made.2.2.1, pas] using outputMecid_nonSecure w c.regime va descriptor result

end IsaWitness.Chip.GB10.CacheMaintenance
end
