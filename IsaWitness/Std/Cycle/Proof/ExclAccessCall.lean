/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.ExclusiveFaultOrder
public import IsaWitness.Std.Cycle.Proof.MoveExit
public import IsaWitness.Std.Cycle.Proof.ReadPairContinuation
import all IsaWitness.Std.Cycle.Proof.AccessOrdering
import all IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
import all IsaWitness.Std.Cycle.Proof.S3TakenFp
import all IsaWitness.Std.Cycle.Proof.S3ProjFrame
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.Transport
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Model.ProgTakenOnly

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace AccessExit
variable {W : Footprint} {x : State}

theorem callWith {α : Type} {c : State → Call α} {k : α → Prog}
    (h : ∀ t, ErrorCallQ t (c t) → ExecInvP W x t →
      RunOK2 (ExecInvP W x) (fun v => projRegs v = projRegs x) (TakenRegs x) ((c t).run t))
    (next : ∀ t, ErrorCallQ t (c t) → ExecInvP W x t → ∀ a z, (c t).run t = .ok a z →
      ExecInvP W x z → ∀ G, (k a).CallArgs @ErrorCallQ G → G z.regs → FormExitFP (k a) x z) :
    AccessExit W x (.call c k) := by
  intro G hG t hg hi u
  have q := hG.1 t hg
  have hr := h t q hi
  have pt := projRegs_of_execInvP hi
  rw [Prog.run_call]
  cases eq : (c t).run t with
  | ok v z =>
    rw [eq] at hr
    have hz : ExecInvP W x z := hr
    have e := (projRegs_of_execInvP hz).trans pt.symm
    obtain ⟨bad,taken⟩ := next t q hi v z eq hz _ (hG.2 v) ⟨t,z,hg,eq,rfl⟩ u
    exact ⟨fun a he hk hw => (bad a he hk hw).trans e,
      fun he => (takenRegsFP_congr e).1 (taken he)⟩
  | error err t' =>
    rw [eq] at hr
    cases err with
    | User e =>
      simp only [RunOK2] at hr
      refine ⟨fun e' he hk _ => ?_, fun he => ?_⟩
      · cases he
        have no : IsExceptionTaken e = false := by
          cases e <;> simp [IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken] at hk ⊢
        simp only [no, Bool.false_eq_true, ite_false] at hr
        exact hr.2.trans pt.symm
      · cases he
        simp only [IsExceptionTaken, ite_true] at hr
        exact (takenRegsFP_congr pt.symm).1 (takenRegsFP_of_takenRegs hr.2)
    | _ => exact hr.elim


theorem callNext {α : Type} {c : State → Call α} {k : α → Prog}
    (h : ∀ t, ErrorCallQ t (c t) → ExecInvP W x t →
      RunOK2 (ExecInvP W x) (fun v => projRegs v = projRegs x) (TakenRegs x) ((c t).run t))
    (next : ∀ a, AccessExit W x (k a)) : AccessExit W x (.call c k) :=
  callWith h fun _ _ _ a z _ hz G hG hg => next a G hG z hg hz

theorem peekAt {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ r, AccessExit W x (k (f r))) : AccessExit W x (.peek f k) := by
  intro G hG t hg hi u
  obtain ⟨h1,h2⟩ := h t.regs _ (hG (f t.regs)) t ⟨hg, rfl⟩ hi u
  rw [Prog.run_peek]
  exact ⟨h1,h2⟩

theorem skipSites {ks : Regs → List Nat} {k : Prog} (h : AccessExit W x k) :
    AccessExit W x (.skip ks k) := by
  intro G hG t hg hi u
  let z := skipState (ks t.regs) t
  have r : z.regs = t.regs := skipState_regs _ _
  have mt : z.mem = t.mem ∧ z.tags = t.tags := skipState_mem_tags _ _
  have hz : ExecInvP W x z :=
    ⟨execInvW_same r mt.1 mt.2 hi.1, by rw [r]; exact hi.2⟩
  have e := (projRegs_of_execInvP hz).trans (projRegs_of_execInvP hi).symm
  rw [Prog.run_skip]
  obtain ⟨bad,taken⟩ := h _ hG z (by rw [r]; exact hg) hz u
  exact ⟨fun a he hk hw => (bad a he hk hw).trans e, fun he => (takenRegsFP_congr e).1 (taken he)⟩

end AccessExit

theorem execInvW_writeX {W : Footprint} {x s : State} (hi : ExecInvW W x s)
    (hd : W.Pairwise Exception.Disj) (hw : ∀ i, Loc.gpr i ∈ W) (rt : BitVec 5) (d : BitVec 64) :
    ExecInvW W x {s with regs := writeX64 rt d s.regs} := by
  have data (i : Fin 31) : Loc.gpr i ∈ s3DataLocs := by
    rw [s3DataLocs_eq]; simp [List.mem_finRange]
  have hc : CensusSet W (fun _ => writeX64 rt d) (xFp rt) := by
    unfold xFp
    split
    · exact ⟨by simpa using hw ⟨rt.toNat, by assumption⟩, Or.inl (by simpa using data ⟨rt.toNat, by assumption⟩)⟩
    · simp [CensusSet]
  refine execInvW_set_census W hd _ _ hc ?_ (fun _ => x_frames rt d) s hi
  have dis : ∀ r ∈ Exception.Iesb.entryReadLocs, ∀ i : Fin 31,
      LocAlg.overlap r (.gpr i) = false := by decide +kernel
  intro r hr
  unfold xFp
  split
  · simpa using dis r hr ⟨rt.toNat, by assumption⟩
  · simp

end
end IsaWitness.Std.Cycle.Proof
