/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.ExclusiveFaultOrder
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle
import all IsaWitness.Std.Kit.Memory.Defs.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Defs.Atomic
import all IsaWitness.Std.Kit.Memory.Defs.Atomic128
import all IsaWitness.Std.Kit.Memory.Defs.MemFeatureGate
import all IsaWitness.Std.Kit.LoadStore.BigEndian.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Ordered.Defs
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Cycle.Proof.ErrorQuiet

open Sail ArmFull IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.LdstKit.Atomic128 IsaWitness.Std.LdstKit.MemFeatureGate
open IsaWitness.Std.Forms.LoadStore.Atomic
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace ProfileOrder

-- CORE: once a destination is changed only the total profiling tail remains.
theorem atomicCas (a r : Bool) (d n : Nat) (rn rs rt : BitVec 5) :
    ProfileOrder (casSingleProg a r d n rn rs rt) :=
  bump (descriptor _ fun _ => peek fun _ => peek fun _ => base rn fun _ =>
    call (fun _ h => h) fun _ => write (speReturns _ _ _ _))

theorem atomicSwap (a r : Bool) (d n : Nat) (rn rs rt : BitVec 5) :
    ProfileOrder (swpSingleProg a r d n rn rs rt) :=
  bump (descriptor _ fun _ => base rn fun _ => peek fun _ => choice fun _ =>
    call (fun _ h => h) fun _ => write (speReturns _ _ _ _))

theorem atomicLd (a r l : Bool) (op : MemAtomicOp) (d n : Nat) (rn rs rt : BitVec 5) :
    ProfileOrder (atomicLdProg a r l op d n rn rs rt) := by
  unfold atomicLdProg accAtomicOpProg
  refine bump (descriptor _ fun _ => peek fun _ => base rn fun _ => choice fun _ =>
    call (fun _ h => h) fun _ => ?_)
  split
  · exact write (speReturns _ _ _ _)
  · exact test (call (fun _ h => h) fun _ => done) done

-- CORE: in either byte order, the second write returns unconditionally.
theorem atomicWide (site : Nat) (op : Lse128Op) (a r : Bool) (rn rt rt2 : BitVec 5) :
    ProfileOrder (atomic128Prog site op a r rn rt rt2) := by
  unfold atomic128Prog accAtomicOpProg
  refine bump (peek fun _ => peek fun _ => descriptor _ fun _ => base rn fun _ =>
    bump (skip (peek fun _ => choice fun _ => call (fun _ h => h) fun _ =>
      bump (skip (peek fun be => ?_)))))
  cases be <;> exact write (fun _ => ⟨_, rfl⟩)

theorem wideGate (b : Bool) (rt rt2 : BitVec 5) (site : Option Nat) {p : Prog}
    (h : ProfileOrder p) : ProfileOrder (lse128DecodeProg b rt rt2 site p) := by
  unfold lse128DecodeProg
  refine test ?_ (eod b fail)
  split
  · exact eod b fail
  · cases site
    · exact eod b h
    · exact bump (eod b h)

end ProfileOrder

@[expose] def indexOfAtomic {f : Form} (_ : FormWitness f) : Form := f

private theorem okAtomic0 : ProfileFaultForm Forms.LoadStore.Atomic.CAS.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.cases
    intro x
    apply ProfileOrder.test
    · apply ProfileOrder.atomicCas
    · exact ProfileOrder.fail⟩

private theorem okAtomic1 : ProfileFaultForm Forms.LoadStore.Atomic.CASB.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.cases
    intro x
    apply ProfileOrder.test
    · apply ProfileOrder.atomicCas
    · exact ProfileOrder.fail⟩

private theorem okAtomic2 : ProfileFaultForm Forms.LoadStore.Atomic.CASH.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.cases
    intro x
    apply ProfileOrder.test
    · apply ProfileOrder.atomicCas
    · exact ProfileOrder.fail⟩

private theorem okAtomic3 : ProfileFaultForm Forms.LoadStore.Atomic.LDADD.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic4 : ProfileFaultForm Forms.LoadStore.Atomic.LDADDB.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic5 : ProfileFaultForm Forms.LoadStore.Atomic.LDADDH.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic6 : ProfileFaultForm Forms.LoadStore.Atomic.LDCLR.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic7 : ProfileFaultForm Forms.LoadStore.Atomic.LDCLRB.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic8 : ProfileFaultForm Forms.LoadStore.Atomic.LDCLRH.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic9 : ProfileFaultForm Forms.LoadStore.Atomic.LDEOR.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic10 : ProfileFaultForm Forms.LoadStore.Atomic.LDEORB.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic11 : ProfileFaultForm Forms.LoadStore.Atomic.LDEORH.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic12 : ProfileFaultForm Forms.LoadStore.Atomic.LDSET.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic13 : ProfileFaultForm Forms.LoadStore.Atomic.LDSETB.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic14 : ProfileFaultForm Forms.LoadStore.Atomic.LDSETH.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic15 : ProfileFaultForm Forms.LoadStore.Atomic.LDSMAX.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic16 : ProfileFaultForm Forms.LoadStore.Atomic.LDSMAXB.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic17 : ProfileFaultForm Forms.LoadStore.Atomic.LDSMAXH.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic18 : ProfileFaultForm Forms.LoadStore.Atomic.LDSMIN.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic19 : ProfileFaultForm Forms.LoadStore.Atomic.LDSMINB.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic20 : ProfileFaultForm Forms.LoadStore.Atomic.LDSMINH.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic21 : ProfileFaultForm Forms.LoadStore.Atomic.LDUMAX.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic22 : ProfileFaultForm Forms.LoadStore.Atomic.LDUMAXB.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic23 : ProfileFaultForm Forms.LoadStore.Atomic.LDUMAXH.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic24 : ProfileFaultForm Forms.LoadStore.Atomic.LDUMIN.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic25 : ProfileFaultForm Forms.LoadStore.Atomic.LDUMINB.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic26 : ProfileFaultForm Forms.LoadStore.Atomic.LDUMINH.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.test
    · apply ProfileOrder.bump
      apply ProfileOrder.eod
      apply ProfileOrder.atomicLd
    · exact ProfileOrder.eod b ProfileOrder.fail⟩

private theorem okAtomic27 : ProfileFaultForm Forms.LoadStore.Atomic.LDCLRP.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.wideGate
    apply ProfileOrder.atomicWide⟩

private theorem okAtomic28 : ProfileFaultForm Forms.LoadStore.Atomic.LDSETP.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.wideGate
    apply ProfileOrder.atomicWide⟩

private theorem okAtomic29 : ProfileFaultForm Forms.LoadStore.Atomic.SWP.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.cases
    intro x
    apply ProfileOrder.test
    · apply ProfileOrder.atomicSwap
    · exact ProfileOrder.fail⟩

private theorem okAtomic30 : ProfileFaultForm Forms.LoadStore.Atomic.SWPB.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.cases
    intro x
    apply ProfileOrder.test
    · apply ProfileOrder.atomicSwap
    · exact ProfileOrder.fail⟩

private theorem okAtomic31 : ProfileFaultForm Forms.LoadStore.Atomic.SWPH.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.cases
    intro x
    apply ProfileOrder.test
    · apply ProfileOrder.atomicSwap
    · exact ProfileOrder.fail⟩

private theorem okAtomic32 : ProfileFaultForm Forms.LoadStore.Atomic.SWPP.witness :=
  ⟨by decide +kernel, by decide +kernel, by
    apply ProfileOrder.eodCases
    intro b x
    apply ProfileOrder.wideGate
    apply ProfileOrder.atomicWide⟩

@[expose] noncomputable def formsAtomic : List Form :=
  [indexOfAtomic Forms.LoadStore.Atomic.CAS.witness,
   indexOfAtomic Forms.LoadStore.Atomic.CASB.witness,
   indexOfAtomic Forms.LoadStore.Atomic.CASH.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDADD.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDADDB.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDADDH.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDCLR.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDCLRB.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDCLRH.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDEOR.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDEORB.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDEORH.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDSET.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDSETB.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDSETH.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDSMAX.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDSMAXB.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDSMAXH.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDSMIN.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDSMINB.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDSMINH.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDUMAX.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDUMAXB.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDUMAXH.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDUMIN.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDUMINB.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDUMINH.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDCLRP.witness,
   indexOfAtomic Forms.LoadStore.Atomic.LDSETP.witness,
   indexOfAtomic Forms.LoadStore.Atomic.SWP.witness,
   indexOfAtomic Forms.LoadStore.Atomic.SWPB.witness,
   indexOfAtomic Forms.LoadStore.Atomic.SWPH.witness,
   indexOfAtomic Forms.LoadStore.Atomic.SWPP.witness]

theorem checkedAtomic : CheckedProfile formsAtomic := by
  refine CheckedProfile.cons Forms.LoadStore.Atomic.CAS.witness rfl okAtomic0 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.CASB.witness rfl okAtomic1 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.CASH.witness rfl okAtomic2 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDADD.witness rfl okAtomic3 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDADDB.witness rfl okAtomic4 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDADDH.witness rfl okAtomic5 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDCLR.witness rfl okAtomic6 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDCLRB.witness rfl okAtomic7 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDCLRH.witness rfl okAtomic8 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDEOR.witness rfl okAtomic9 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDEORB.witness rfl okAtomic10 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDEORH.witness rfl okAtomic11 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDSET.witness rfl okAtomic12 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDSETB.witness rfl okAtomic13 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDSETH.witness rfl okAtomic14 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDSMAX.witness rfl okAtomic15 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDSMAXB.witness rfl okAtomic16 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDSMAXH.witness rfl okAtomic17 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDSMIN.witness rfl okAtomic18 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDSMINB.witness rfl okAtomic19 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDSMINH.witness rfl okAtomic20 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDUMAX.witness rfl okAtomic21 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDUMAXB.witness rfl okAtomic22 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDUMAXH.witness rfl okAtomic23 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDUMIN.witness rfl okAtomic24 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDUMINB.witness rfl okAtomic25 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDUMINH.witness rfl okAtomic26 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDCLRP.witness rfl okAtomic27 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.LDSETP.witness rfl okAtomic28 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.SWP.witness rfl okAtomic29 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.SWPB.witness rfl okAtomic30 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.SWPH.witness rfl okAtomic31 ?_
  refine CheckedProfile.cons Forms.LoadStore.Atomic.SWPP.witness rfl okAtomic32 ?_
  exact CheckedProfile.nil

end
end IsaWitness.Std.Cycle.Proof

