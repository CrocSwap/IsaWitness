module
public import IsaWitness.Std.Cycle.Proof.S3ProfileStrong
public import IsaWitness.Std.Cycle.Proof.S3PacKeyed
import all IsaWitness.Std.Cycle.Proof.S3TakenQ

/-!
# S3 gap 15 `otherCalls` (profile, pac, query, defect), in the stage-3 shape of `s3_partTaken_of_gaps2`

* profile: `profile_runOK2_strong` under the census premise `CycleAmbient.tail ⊆ W` (decision 112 / P2);
* pac: `otherCalls_pac` (S3PacKeyed) under `RC ∈ W`, with the EL3 PAC trap through `EL3TrapsAt` (decision 128) and
  `S3HypBase.mte4PAuth2` (decision 133) through `GapCtx`;
* query: `PartTakenQ`'s own clause;
* defect: `PartTakenQ u (.defect _) = False`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **Gap 15 (`otherCalls`) at `Q := PartTakenQ`.** -/
theorem otherCalls_gap {W : Footprint} {sX u : IsaWitness.Std.State}
    (hC : GapCtx W sX) (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hI : ExecInvW W sX u) (hT : EL3TrapsAt W sX) :
    (∀ op, PartTakenQ u (.profile op) → (∀ l ∈ CycleAmbient.tail, l ∈ W) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.profile op).run u)) ∧
    (∀ op, PartTakenQ u (.pac op) → Loc.field .RC ∈ W →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.pac op).run u)) ∧
    (∀ {α : Type} (q : RegQuery α), PartTakenQ u (.query q) → LdstKit.BigEnd.bigEndPre u.regs → q.pre u.regs) ∧
    (∀ d, PartTakenQ u (.defect d) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.defect d).run u)) :=
  ⟨fun op _ hAmb => profile_runOK2_strong hWd hI hAmb op,
   fun op hQ hRC => otherCalls_pac hC hW hWd ha64 hI hT op hQ hRC,
   fun _ hQ hB => hQ hB,
   fun _ hQ => (show False from hQ).elim⟩

end

end IsaWitness.Std.Cycle.Proof
