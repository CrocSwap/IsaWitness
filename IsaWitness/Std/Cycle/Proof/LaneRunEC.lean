/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureAbortEC
public import IsaWitness.Std.Cycle.Proof.LaneRunECDefs
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.Transport
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.SimdVectorStore.Defs
import all IsaWitness.Std.Kit.LoadStore.Sequence
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Base.Schema.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.SimdControlFacts
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

namespace LaneRunEC
variable {ts : List (Fin 32)}

theorem finish {k : Prog} (h : BranchTail k) : LaneRunEC [] k := by
  intro W x _ _ _ hs G _ t _ hi e u he
  obtain ⟨z,hz⟩ := h hs hi.1.1
  rw [hz] at he
  cases he

theorem peek {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ a, LaneRunEC ts (k a)) : LaneRunEC ts (.peek f k) := by
  intro W x ctx hw hd hs G ha t hg hi e u he
  cases hs with | peek sk =>
    rw [Prog.run_peek] at he
    exact h _ ctx hw hd (sk _) _ (ha _) t ⟨hg,rfl⟩ hi e u he

theorem read (i : Fin 32) (addr : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    {k : BitVec (n * 8) → Prog} (h : ∀ a, LaneRunEC (i :: ts) (k a)) :
    LaneRunEC (i :: ts) (.call (fun _ => .mem (.read addr n acc)) k) := by
  intro W x ctx hw hd hs G ha t hg hi e u he
  cases hs with | call sk =>
    obtain ⟨_, _, _, _, _, _, _, H, reach⟩ := ctx.reach
    obtain ⟨_, back, a64, _⟩ := reachExec_execInv H reach
    have mem := memPremises_reachExec H reach H.memCfg
    have q : PartTakenQ t (.mem (.read addr n acc)) := (ha.1 t hg).scope
    have hp := memReadPremise_of_readQ_any (va := addr) back mem hi (readQ_of q)
    rw [Prog.run_call] at he
    rcases readFrame_of_premise hi.1.1 hp with ⟨v,z,ok,same⟩ | ⟨z,err,ep,pr⟩
    · have inv := memRead_runOK2_of_premise hw a64 hi hp
      rw [ok] at inv
      have hrun : (Call.mem (.read addr n acc)).run t = .ok v z := ok
      rw [hrun] at he
      have res := h v ctx hw hd (sk v) _ (ha.2 v) z ⟨t,z,hg,hrun,rfl⟩
        ((runOK2_ok _ _).1 inv) e u he
      have eq : projRegs z = projRegs t := by unfold projRegs; rw [same]
      rw [eq] at res
      exact res
    · have hrun : (Call.mem (.read addr n acc)).run t = .error (.User (.Error_ExceptionTaken ())) z := err
      rw [hrun] at he
      cases he
      exact ⟨rfl, ⟨[], i, ts, rfl, by rw [pr]; exact ⟨rfl, fun _ _ => rfl⟩,
        ep, t, addr, n, acc, err, pr⟩, (structureAbortEC hi.1.1 hp err).2⟩

theorem closed (is : List (Fin 32)) : ControlClosed (LaneRunEC is) where
  test {c a b} ha hb := by
    intro W x ctx hw hd hs G arg t hg hi e u he
    cases hs with | test sa sb =>
      rw [Prog.run_test] at he
      split at he
      · rename_i h
        exact ha ctx hw hd sa _ arg.1 t ⟨hg,t,rfl,h⟩ hi e u he
      · rename_i h
        exact hb ctx hw hd sb _ arg.2 t ⟨hg,t,rfl,by simpa using h⟩ hi e u he
  bump {site p} h := by
    intro W x ctx hw hd hs G arg t hg hi e u he
    cases hs with | bump sk =>
      rw [Prog.run_bump] at he
      exact h ctx hw hd sk G arg (bumpState site t) hg (execInvW_same (s := t) rfl rfl rfl hi) e u he

theorem choice {α : Type} {site : Nat} {d : Undef α} {k : α → Prog} (safe : d.Safe)
    (h : ∀ a, LaneRunEC ts (k a)) : LaneRunEC ts (.choose site d k) := by
  intro W x ctx hw hd hs G arg t hg hi e u he
  cases hs with | choose sk =>
    obtain ⟨v,hv⟩ := undef_pure d safe (nextLabel site t) (bumpState site t)
    rw [Prog.run_choose, hv] at he
    exact h v ctx hw hd (sk v) G (arg v) (bumpState site t) hg (execInvW_same (s := t) rfl rfl rfl hi) e u he

theorem write (i : Fin 32) (v : State → Regs → BitVec 2048) {fr} {k : Prog}
    (h : LaneRunEC ts k) : LaneRunEC (i :: ts)
      (.setRegs (fun s r => SimdReg.updateZ i (v s r) r) [.z i] fr k) := by
  intro W x ctx hw hd hs G arg t hg hi e u he
  cases hs with | setRegs sub sk =>
    let z := {t with regs := SimdReg.updateZ i (v t t.regs) t.regs}
    have dis : ∀ r ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ [Loc.z i], LocAlg.overlap r l = false := by
      suffices ∀ j : Fin 32, ∀ r ∈ Exception.Iesb.entryReadLocs,
          ∀ l ∈ [Loc.z j], LocAlg.overlap r l = false from this i
      unfold Exception.Iesb.entryReadLocs
      decide +kernel
    have hz : ExecInvW W x z := execInvW_set_census W hd _ _ sub dis fr t hi
    rw [Prog.run_setRegs] at he
    obtain ⟨herr, fault⟩ := h ctx hw hd sk _ arg z ⟨t,hg,rfl⟩ hz e u he
    exact ⟨herr, fault.1.prepend (updateZ_agree t i _), fault.2⟩

private theorem through (is : List (Fin 32)) (k : Prog) :
    ControlClosed (fun p => LaneRunEC is (p.thenProg k)) where
  test ha hb := (closed _).test ha hb
  bump h := (closed _).bump h

theorem writeThen {n : Nat} (i : Fin 32) (v : Regs → BitVec n) {k : Prog} (h : LaneRunEC ts k) :
    LaneRunEC (i :: ts) ((SimdReg.writeV i v).thenProg k) := by
  apply (through _ k).test
  · apply lengthSetup (through _ k) true
    apply askEnabled (through _ k)
    intro _
    exact choice trivial fun _ => write i _ h
  · apply lengthSetup (through _ k) false
    apply askEnabled (through _ k)
    intro _
    exact choice trivial fun _ => write i _ h

end LaneRunEC
end
end IsaWitness.Std.Cycle.Proof
