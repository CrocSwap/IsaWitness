/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.LdpswNoME
public import IsaWitness.Chip.GB10.GprPairLiveness

import IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Chip.GB10.GprPairLiveness
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdpswNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Forms.LoadStore.LdpswOffset
set_option autoImplicit false
namespace IsaWitness.Chip.GB10
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Exception IsaWitness.Std.UserView.Decode

/-- Backing for the two actual word accesses of LDPSW. -/
def SignedPairReleaseBacking (va : BitVec 64) (acc : AccessDescriptor) (s : State) : Prop :=
  GprReadReleaseBacking s (BitVec.addInt va 0) 4 acc ∧
    ∀ v t, Mem_read (BitVec.addInt va 0) 4 acc s = .ok v t →
      GprReadReleaseBacking t (BitVec.addInt va 4) 4 acc

private theorem gprWordRead_regs {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (scope : GprReadReleaseBacking s va 4 acc) (gpr : acc.acctype = .AccessType_GPR)
    (data : DataLoadAcc acc) (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ value final, Mem_read va 4 acc s = .ok value final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_read va 4 acc s = .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨c, path, lanes, memory, little, whole, bytes⟩ := scope
  have noHalves : (acc.acctype == .AccessType_ASIMD && (4 : Nat) == 16 && IsAligned__1 va 8) = false := by rw [gpr]; rfl
  by_cases qty : inQuantity16 va 4
  · exact memRead_quantity_data_normal_or_fault_regs path noHalves (by decide) data unordered qty memory little
      (fun alt member pa a g p outcome =>
        releaseRead_backedConditions (by decide) (whole qty alt member pa a g p outcome)) (entry s rfl)
  · have aligned : isAligned va 4 = false := by
      cases result : isAligned va 4
      · rfl
      · exact False.elim (qty (inQuantity16_of_aligned (by decide) result))
    have misaligned : IsAligned__1 va 4 = false := isAligned1_false va 4 (by decide) aligned
    have raw := memRead2_dataByteCross_normal_or_fault_regs path (lanes qty) noHalves data memory unordered
      (by decide) false misaligned qty
      (fun i hi flag t regs stable alt member pa a g p outcome =>
        releaseRead_backedConditions (by decide) (bytes qty i hi flag t regs stable alt member pa a g p outcome))
      (fun _ _ t regs _ => entry t regs)
    unfold Mem_read
    rcases raw with ⟨v, t, read, regs⟩ | ⟨t, fault⟩
    · exact .inl ⟨v, t, by simp only [ArmFull.assert, PreSail.assert, Bool.true_or,
        Bool.false_or, Nat.reduceBEq, ite_true, pure_bind, Functor.map, EStateM.map, read, Sail.BitVec.castWidth_eq], regs⟩
    · exact .inr ⟨t, by simp only [ArmFull.assert, PreSail.assert, Bool.true_or,
        Bool.false_or, Nat.reduceBEq, ite_true, pure_bind, Functor.map, EStateM.map, fault]⟩

private theorem signedPairRead_release {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (scope : SignedPairReleaseBacking va acc s) (gpr : acc.acctype = .AccessType_GPR)
    (data : DataLoadAcc acc) (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) : SignedPairReadReady va acc s := by
  obtain ⟨first, second⟩ := scope
  rcases gprWordRead_regs first gpr data unordered entry with ⟨v, t, read, regs⟩ | fault
  · refine ⟨.inl ⟨v, t, read⟩, ?_⟩
    intro w u reached
    rw [read] at reached
    cases reached
    rcases gprWordRead_regs (second v t read) gpr data unordered
      (fun u same => entry u (same.trans regs)) with ⟨value, final, completed, _⟩ | fault
    · exact .inl ⟨value, final, completed⟩
    · exact .inr fault
  · refine ⟨.inr fault, ?_⟩
    obtain ⟨u, failed⟩ := fault
    intro value t reached
    rw [failed] at reached
    cases reached

theorem gb10_ldpswOffset_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := ldpswEntryState x s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ base before, SimdMemoryAddress x.Rn (pairBaseState cut) base before →
        SignedPairReleaseBacking (base + offset x) (pairLoadAccess (tc x) cut) before) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := ldpswEntryState x s
  have regs : cut.regs = (loadDecodeState form [] s).regs := by
    unfold cut ldpswEntryState
    split <;> rfl
  have cutState : cut = BtiStep.bumpsState (if ovLDP x then [1197] else [])
      {s with regs := Register.SEE.set form.seeIndex s.regs} := by
    unfold cut ldpswEntryState loadDecodeState
    split <;> rfl
  have bti : TakenBtiEdge cut := by
    rw [cutState]
    exact gb10_takenBtiEdge_of_matches (if ovLDP x then [1197] else []) s ready off encoding matched
  refine ldpswOffset_noME x s ready off (pairStackEntry_of_matches s cut x.Rn regs ready off encoding matched) ?_ bti
  dsimp only
  intro ordinary base before selected
  have regsBefore := (selected.regs.trans (pairBaseState_regs cut)).trans regs
  obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regsBefore ready off encoding matched
  exact signedPairRead_release (backing ordinary base before selected) rfl
    ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (dataAbortEntry_at_matches rfl user halted quiet enc profile)

end IsaWitness.Chip.GB10

end
