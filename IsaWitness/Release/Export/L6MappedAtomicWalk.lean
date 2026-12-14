/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6AtomicTrace
public import IsaWitness.Release.L6.L4B.AtomicMappedRun
public import IsaWitness.ModelIface.Step.Export.L6MappedPage

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.L6.L3A (ReadDescDisjoint ReadPAInjOn)
open IsaWitness.Release.L6.L4B IsaWitness.Std.Release
namespace IsaWitness.Std.Leak
open StoreLoop TypedMem
open IsaWitness.Cycle.Proof.L6.L3A (data_backed_at_call)
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TypedMem
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start config memory)
open IsaWitness.Std.Leak.V3Scope
set_option maxRecDepth 30000

private def isHost : Option Regime → Bool
  | some .Regime_EL20 => true
  | _ => false

private theorem host {r : Option Regime} (h : isHost r = true) : r = some .Regime_EL20 := by
  cases r with
  | none => cases h
  | some r => cases r <;> first | rfl | cases h

theorem mapped_controls : TScope start := by
  refine ⟨⟨?_, ?_⟩, host ?_, ?_, ?_⟩ <;> decide +kernel

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]

theorem mapped_atomic_walk (request : Int) (q u : State) (ad : AddressDescriptor)
    (fr : Frame start q)
    (tr : AArch64_TranslateAddress 0#64 mappedCas true request q = .ok ad u)
    (_good : IsFault ad = false) :
    EventsPrefix q u ∧ dataVATraceV3 (eventDelta q u) = [] ∧
    isMMIO ad.paddress.address.toNat = false := by
  have scope : InScope q 0#64 mappedCas config :=
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem
      (hMF := inferInstance) mappedCasScope fr.1 fr.2.1
  obtain ⟨ad',u',run,alt,ha,evs,agree,walk,log⟩ :=
    IsaWitness.Std.Translate.Proof.translateAddress scope (.inl rfl) true request
  rw [tr] at run
  cases run
  have hm : memOf q = memOf start := by unfold memOf; rw [fr.2.1]
  rw [hm] at ha log
  obtain ⟨⟨a,g,p,ok⟩,_⟩ := mappedCasLeaf ha
  rw [ok] at agree
  obtain ⟨_, _, physical, _, _⟩ := agree
  obtain ⟨pref,events⟩ := walkEventsOfRegs mapped_controls fr.1 mappedCasScope.el0 tr
  refine ⟨pref,Sve.quiet events ?_,by rw [physical]; decide +kernel⟩
  have delta := walk.2.2.1
  unfold leafBase at delta
  have eq : u.events.toList = q.events.toList ++ evs := by
    split at delta <;> exact delta
  rw [eventDelta_of_append eq]
  rintro _ he pa n v k tag rfl
  have rd := read_in_walk ha log he
  exact (mappedCasScope.descMem pa rd 0 (by decide)).2.1

end TypedMem
end IsaWitness.Std.Leak
