/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.LDAXP
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
public import IsaWitness.Std.Cycle.Proof.S3CallsQLSKit
public import IsaWitness.Std.Cycle.Proof.S3CensusQ
public import IsaWitness.Std.Cycle.Proof.S3CensusDefectScope
public import IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.LDXP
public import IsaWitness.Std.UserView.Fetch.Internal.FetchFaultOutcome
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
open IsaWitness.Std.LdstKit.ExclPairLoad
open IsaWitness.Std.Cycle.Proof.S3CallsQ
namespace IsaWitness.Std.Cycle.Proof.S3CensusExclPair
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
private theorem alignmentAbort_ne_ok (va : BitVec 64) (acc : AccessDescriptor) (s t : State) (v : Unit) :
    (Call.exc (.alignmentAbort va acc)).run s ≠ .ok v t := by
  change (AlignmentFault acc >>= AArch64_Abort va) s ≠ _
  simp only [bind, EStateM.bind]
  cases h : AlignmentFault acc s with
  | error => simp
  | ok f u => exact IsaWitness.Std.Exception.abortNeverReturns va f u v t
open IsaWitness.Std.LdstKit IsaWitness.Std.Forms.AddSubShift IsaWitness.Std.MemStep
private theorem pairBody (ar : Bool) (rn rt rt2 : BitVec 5) (unk : Bool) (sz : Nat)
    (hs : sz = 32 ∨ sz = 64) :
    (exclLoadPairProg ar sz unk rn rt rt2).CallArgs CensusQ (fun _ => True) := by
  unfold exclLoadPairProg Mem.accExLDSTProg Mem.accDescProg
  refine .bump (.bump (.choose fun D => .skip (.peek fun acc => ?_)))
  let A := Mem.accExLDST0 .MemOp_LOAD ar (rn.toNat != 31) D
  let V := fun r : Regs => ∃ q, A q = acc ∧
    r.PSTATE.EL = q.PSTATE.EL ∧ Mem.security0 r = Mem.security0 q ∧ Mem.tmeFlag r = Mem.tmeFlag q
  have readQ : ∀ (a : BitVec 64) (u : State), V u.regs → CensusQ u (.mem (.read a 8 acc)) := by
    rintro a u ⟨q, hq, e, se, tx⟩ _
    rw [← hq]
    exact ⟨by decide, .inl rfl, rfl, rfl, rfl, rfl, .inl e.symm, .inl se.symm, .inl tx.symm,
      rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have frame : ∀ {α : Type} {m : Mem.Call α} {s t : State} {v : α}, OkFramed m →
      V s.regs → (Call.mem m).run s = .ok v t → V t.regs := by
    rintro α m s t v hk ⟨q, hq, e, se, tx⟩ h
    have hf := memCall_ok_accInputs hk h
    simp only [accInputs, Prod.mk.injEq] at hf
    exact ⟨q, hq, hf.1.trans e, hf.2.1.trans se, hf.2.2.trans tx⟩
  have wr : ∀ r v, V r → V (writeX64 rt v r) := by
    intro r v h
    unfold writeX64
    split
    · exact h
    · obtain ⟨q, hq, e, se, tx⟩ := h
      exact ⟨q, hq, e, se, tx⟩
  have spe : ∀ {G : Regs → Prop}, (speExtendedTail (ExclPairLoad.exclArBit ar) 1#1 0#1 true).CallArgs CensusQ G := by
    intro G
    refine .test (.call ?_ fun _ => .done) .done
    rintro u ⟨_, t, e, h⟩ _
    change Register.SPESampleInFlight.get u.regs = true
    rw [← e]; exact h
  have base : ∀ k : BitVec 64 → Prog, (∀ a, (k a).CallArgs CensusQ V) →
      (baseProg rn k).CallArgs CensusQ (fun r => True ∧ A r = acc) := by
    intro k h
    unfold baseProg
    split
    · refine .bump (.skip (.test (.call (fun _ _ _ => Or.inl trivial) fun v => .peek fun a =>
        Prog.CallArgs.mono ?_ (h a)) (.peek fun a => Prog.CallArgs.mono ?_ (h a))))
      · rintro r ⟨⟨s,t,_,hrun,_⟩,_⟩; exact (dead_sp hrun).elim
      · exact fun r hr => ⟨r, hr.1.1.2, rfl, rfl, rfl⟩
    · exact .peek fun a => Prog.CallArgs.mono (fun r hr => ⟨r, hr.1.2, rfl, rfl, rfl⟩) (h a)
  refine base _ fun addr => .call ?_ fun v => Prog.CallArgs.mono (G := V) ?_ ?_
  · intro u _ _
    simp only [PartTakenQ]
    rcases hs with rfl | rfl <;> decide
  · rintro r ⟨s,t,h,hrun,rfl⟩; refine frame ?_ h hrun; trivial
  cases unk
  · rcases hs with rfl | rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine .call (readQ addr) fun _ => .bump (.skip (.peek fun be => ?_))
      cases be <;> exact .setRegs (.setRegs spe)
    · simp only [Bool.false_eq_true, show ¬ (64:Nat) = 32 by decide, ↓reduceIte]
      have reads : (Prog.call (fun _ => .mem (.read (BitVec.addInt addr 0) 8 acc)) fun w13 =>
          setX rt w13 (.call (fun _ => .mem (.read (BitVec.addInt addr 8) 8 acc)) fun w14 =>
            setX rt2 w14 (speExtendedTail (ExclPairLoad.exclArBit ar) 1#1 0#1 true))).CallArgs CensusQ V := by
        refine .call (readQ _) fun _ => .setRegs (.call ?_ fun _ => .setRegs spe)
        rintro u ⟨z, ⟨s,t,h,hrun,eq⟩, ew⟩
        apply readQ
        rw [ew]; apply wr; rw [← eq]; refine frame ?_ h hrun; trivial
      split
      · refine .call ?_ fun _ => Prog.CallArgs.mono ?_ reads
        · rintro u ⟨q,hq,_⟩ _
          rw [← hq]; exact Or.inl ⟨rfl,rfl⟩
        · rintro r ⟨s,t,_,hrun,_⟩; exact (alignmentAbort_ne_ok _ _ _ _ _ hrun).elim
      · exact reads
  · rcases hs with rfl | rfl
    · exact .choose fun _ => .setRegs spe
    · exact .call (fun _ _ h => False.elim h) fun _ => .done

open IsaWitness.Std.LdstKit.ExclStoreCU
open IsaWitness.Std.Forms.LoadStore.Exclusive

/-! Both exclusive pair loads use the D167 guard in CensusQ. The overlapping
128-bit transfer calls the defect branch, where NoDefectQ is false. -/

private theorem prog_LDXP (bti : Bool) (x : LDXP.Fields) :
    (LDXP.prog bti x).CallArgs CensusQ (fun _ => True) := by
  have eod (p : Prog) (h : p.CallArgs CensusQ (fun _ => True)) :
      (EodCases.eodW bti p).CallArgs CensusQ (fun _ => True) := by
    cases bti
    · exact h
    · exact .test (.call_true (fun _ _ _ => Or.inl trivial) fun _ => h)
        (Prog.CallArgs.mono (fun _ _ => trivial) h)
  have size : LDXP.elsz x = 32 ∨ LDXP.elsz x = 64 := by unfold LDXP.elsz; split <;> simp
  unfold LDXP.prog exclLoadPairCUProg cuStep
  split
  · refine .choose fun r => ?_
    cases h : LdstKit.pairAction r with
    | stop => exact eod _ .raise
    | undefined => exact eod _ .raise
    | transfer b => exact eod _ (pairBody false _ _ _ b _ size)
  · exact eod _ (pairBody false _ _ _ false _ size)

theorem qx_LoadStore_Exclusive_LDXP : ∀ c ∈ LDXP.witness.spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).CallArgs CensusQ (fun _ => True) := by
  intro c hc real inst x
  cases_head hc
  repeat' (rcases hc with _ | ⟨_, hc⟩)
  all_goals exact .setRegs_true (prog_LDXP _ _)

private theorem prog_LDAXP (bti : Bool) (x : LDAXP.Fields) :
    (LDAXP.prog bti x).CallArgs CensusQ (fun _ => True) := by
  have eod (p : Prog) (h : p.CallArgs CensusQ (fun _ => True)) :
      (EodCases.eodW bti p).CallArgs CensusQ (fun _ => True) := by
    cases bti
    · exact h
    · exact .test (.call_true (fun _ _ _ => Or.inl trivial) fun _ => h)
        (Prog.CallArgs.mono (fun _ _ => trivial) h)
  have size : LDAXP.elsz x = 32 ∨ LDAXP.elsz x = 64 := by unfold LDAXP.elsz; split <;> simp
  unfold LDAXP.prog exclLoadPairCUProg cuStep
  split
  · refine .choose fun r => ?_
    cases h : LdstKit.pairAction r with
    | stop => exact eod _ .raise
    | undefined => exact eod _ .raise
    | transfer b => exact eod _ (pairBody true _ _ _ b _ size)
  · exact eod _ (pairBody true _ _ _ false _ size)

theorem qx_LoadStore_Exclusive_LDAXP : ∀ c ∈ LDAXP.witness.spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).CallArgs CensusQ (fun _ => True) := by
  intro c hc real inst x
  cases_head hc
  repeat' (rcases hc with _ | ⟨_, hc⟩)
  all_goals exact .setRegs_true (prog_LDAXP _ _)

end IsaWitness.Std.Cycle.Proof.S3CensusExclPair
