module
public import IsaWitness.Std.Cycle.Proof.S3ProfileWeak
import all IsaWitness.Std.Cycle.Proof.S3ProfileWeak
public import IsaWitness.Std.Cycle.Proof.S3TakenOutcome
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.Transport

/-!
# S3: `Call.profile` in the strong `RunOK2` shape (decision 112 / stage 3 P2)

Since decision 112 `callKindWrites .profile = CycleAmbient.tail` (`profAmbient`). Under the stage-3 premise
`∀ l ∈ CycleAmbient.tail, l ∈ W` (supplied by the census from `.profile ∈ calls`), every profile op run from a strong
state ends in a strong state: `Debug.Off.profileOff` changes registers only inside `CycleAmbient` (and keeps `_EDSCR`),
memory, tags and events, so `ExecW` holds (`execW_of_profAmbient`), entry-read agreement holds because
`profAmbient` is disjoint from `entryReadLocs`, and the `W` restore extends by `restore_mono_dup`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

private theorem entryRead_profAmbient_disjoint :
    ∀ k ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ profAmbient, UserView.LocAlg.overlap k l = false := by
  unfold Exception.Iesb.entryReadLocs
  decide +kernel

/-- **Profile ops, strong shape**: with `CycleAmbient.tail ⊆ W`, a profile op from a strong state ends strong. -/
theorem profile_runOK2_strong {W : Footprint} {sX u : IsaWitness.Std.State}
    (hWd : W.Pairwise Exception.Disj) (hI : ExecInvW W sX u)
    (hAmb : ∀ l ∈ CycleAmbient.tail, l ∈ W) (op : ProfOp) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.profile op).run u) := by
  have hW : ExecW sX u := hI.1.1
  obtain ⟨t, hrun, hmem, htags, hev, _, hrest⟩ := Debug.Off.profileOff u op hW.1.1.off hW.1.1.user
  have hdbg : readinessDebug t = readinessDebug u :=
    call_profile_readinessDebug_of_off hW.1.1.off op (by simpa only [Call.run] using hrun)
  have hEW : ExecW sX t := execW_of_profAmbient hW hmem htags hev hrest hdbg
  have hedscr : t.regs.bank_BitVec_32 ._EDSCR = u.regs.bank_BitVec_32 ._EDSCR := congrArg Prod.fst hdbg
  have hprof : profAmbient.restore u.regs t.regs = u.regs := by
    rw [cycleAmbient_eq_cons] at hrest
    simpa only [Footprint.restore, List.foldl_cons, copy_edscr_self hedscr] using hrest
  let g : Regs → Regs := fun r => profAmbient.restore t.regs r
  have hfr : profAmbient.Frames g := by
    intro r
    change profAmbient.restore r (profAmbient.restore t.regs r) = r
    rw [Exception.restore_restore profAmbient profAmbient_pairwise r t.regs r,
      Exception.restore_self profAmbient r]
  have hgu : g u.regs = t.regs := by
    change profAmbient.restore t.regs u.regs = t.regs
    rw [← hprof, Exception.restore_restore profAmbient profAmbient_pairwise t.regs u.regs t.regs,
      Exception.restore_self profAmbient t.regs]
  have hAgree : Agree Exception.Iesb.entryReadLocs sX.regs t.regs := fun k hk => by
    have hut : UserView.LocAlg.AgreeAt k u.regs t.regs := by
      rw [← hgu]
      exact UserView.LocAlg.agreeAt_symm
        (UserView.LocAlg.frames_unchanged hfr (entryRead_profAmbient_disjoint k hk) u.regs)
    exact UserView.LocAlg.agreeAt_trans (hI.1.2 k hk) hut
  have hRes : W.restore sX.regs t.regs = sX.regs :=
    Exception.restore_trans hWd _ _ _ hI.2
      (restore_mono_dup profAmbient W hAmb hWd u.regs t.regs hprof)
  have hSt : ExecInvW W sX t := ⟨⟨hEW, hAgree⟩, hRes⟩
  simpa only [Call.run, hrun, RunOK2] using hSt

end

end IsaWitness.Std.Cycle.Proof
