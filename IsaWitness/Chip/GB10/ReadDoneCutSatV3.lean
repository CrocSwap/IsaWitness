module
public import IsaWitness.Std.Cycle.Proof.TypedBytesDoneV3
import all IsaWitness.Chip.GB10.SplitStoreDisjoint
import all IsaWitness.Std.Arch.Memory.Internal.StorePair
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
import all IsaWitness.Chip.GB10.TypedWriteEventsSat
public import IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import IsaWitness.Std.Arch.Memory.Internal.LoadRead2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1MemRel2
public import IsaWitness.Std.Cycle.Proof.TypedBytesCall
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
public import IsaWitness.Std.Cycle.Proof.S3TypedPath
public import IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak.TypedMem
namespace IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
open IsaWitness.Chip.GB10.S3StoreOkSat
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
open IsaWitness.Std.Leak


private noncomputable abbrev memF : PhysMem := fun a => (MappedRW.lookupList (MappedRW.descs false) a).getD 0

private noncomputable def planR : Option (List (Nat × Option LeafUpdate)) :=
  (List.range 8).mapM fun i => (cfgAt s1 (0#64 + BitVec.ofNat 64 i)).bind fun c =>
    okResult (translate c memF { fetch := false, read := true, write := false, aligned := isAligned 0#64 8 }
      (0#64 + BitVec.ofNat 64 i))

private theorem readPlan_eqR : readPlan s1 0#64 8 = planR := by
  unfold readPlan readAt? planR
  rw [MappedRW.memOf_st]
  rfl

private theorem planR_isSome : planR.isSome = true := by decide +kernel

private noncomputable def planS : List (Nat × Option LeafUpdate) := planR.get planR_isSome

private theorem planS_eq : readPlan s1 0#64 8 = some planS := by
  rw [readPlan_eqR]; exact (Option.some_get _).symm

private theorem planS_ok : planS.all (fun p => !isMMIO p.1 && decide (p.1 + 1 < 2 ^ 56)) = true := by
  decide +kernel

private theorem planS_desc : (List.range 8).all (fun i => match cfgAt s1 (0#64 + BitVec.ofNat 64 i) with
    | none => true
    | some c' => (translate c' memF (accessOf (rd .AccessType_GPR false false) true) (0#64 + BitVec.ofNat 64 i)).reads.all fun a =>
        (List.range 8).all fun j => planS.all fun p => p.1 != a + j) = true := by
  decide +kernel

private theorem planS_planOk : PlanOk s1 0#64 (rd .AccessType_GPR false false) 8 planS := by
  have hok := List.all_eq_true.mp planS_ok
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun i hi c' hc a ha j hj p hp => ?_⟩
  · have := hok p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
    exact this.1
  · have := hok p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
    omega
  · have h := List.all_eq_true.mp planS_desc i (List.mem_range.mpr hi)
    rw [hc] at h
    rw [MappedRW.memOf_st] at ha
    have h2 := List.all_eq_true.mp h a ha
    have h3 := List.all_eq_true.mp h2 j (List.mem_range.mpr hj)
    have h4 := List.all_eq_true.mp h3 p hp
    simpa using h4

private theorem bit55R (i : Nat) (hi : i < 8) : (0#64 + BitVec.ofNat 64 i).getLsbD 55 = (0#64).getLsbD 55 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem readsSameR : (List.range 8).all (fun i =>
    (translate c1 memF (accessOf (rd .AccessType_GPR false false) true) (0#64 + BitVec.ofNat 64 i)).reads ==
      (translate c1 memF (accessOf (rd .AccessType_GPR false false) true) 0#64).reads) = true := by
  decide +kernel

private theorem byteScopeR (i : Nat) (hi : i < 8) : InScope s1 (0#64 + BitVec.ofNat 64 i) (rd .AccessType_GPR false false) c1 where
  cfg := by rw [UserView.cfgAt_sameVARange s1 _ 0#64 (bit55R i hi)]; exact (scope .AccessType_GPR false false (.inl rfl)).cfg
  el0 := (scope .AccessType_GPR false false (.inl rfl)).el0
  nonsecure := (scope .AccessType_GPR false false (.inl rfl)).nonsecure
  kind := (scope .AccessType_GPR false false (.inl rfl)).kind
  plain := (scope .AccessType_GPR false false (.inl rfl)).plain
  s1on := (scope .AccessType_GPR false false (.inl rfl)).s1on
  execEL0 := (scope .AccessType_GPR false false (.inl rfl)).execEL0
  aarch64 := (scope .AccessType_GPR false false (.inl rfl)).aarch64
  aa64el0 := (scope .AccessType_GPR false false (.inl rfl)).aa64el0
  noA32 := (scope .AccessType_GPR false false (.inl rfl)).noA32
  curSS := (scope .AccessType_GPR false false (.inl rfl)).curSS
  noSPE := (scope .AccessType_GPR false false (.inl rfl)).noSPE
  debugQuiet := (scope .AccessType_GPR false false (.inl rfl)).debugQuiet
  descMem := fun a ha => by
    have h := beq_iff_eq.mp (List.all_eq_true.mp readsSameR i (List.mem_range.mpr hi))
    have e : memOf s1 = memF := MappedRW.memOf_st
    simp only [e, h] at ha
    exact (scope .AccessType_GPR false false (.inl rfl)).descMem a (by rw [e]; exact ha)


private theorem planS_pa : (List.range 8).all (fun i =>
    decide ((planS.getD i (0, none)).1 = 0x20000 + i)) = true := by decide +kernel

private theorem planS_back (i : Nat) (hi : i < 8) :
    ((planUpd c1.ee planS s1.mem (i+1)).get? (planS.getD i (0,none)).1).isSome := by
  have hp := of_decide_eq_true (List.all_eq_true.mp planS_pa i (List.mem_range.mpr hi))
  rw [hp]
  have preserve (ps : List (Nat × Option LeafUpdate)) (m : Std.ExtHashMap Nat (BitVec 8))
      (h : (m.get? (0x20000 + i)).isSome) :
      ((ps.foldl (fun z p => applyUpdate c1.ee z p.2) m).get? (0x20000 + i)).isSome := by
    induction ps generalizing m with
    | nil => exact h
    | cons p ps ih => exact ih _ (applyUpdate_isSome _ _ _ _ h)
  exact preserve _ _ (MappedRW.backed (u := false) (0x20000 + i) (by omega)).1

/-- The mapped eight-byte GPR load at VA zero commits all its V3 data bytes. -/
public theorem read_done_cut_satV3 :
    ∃ (s t : State) (acc : AccessDescriptor) (v : BitVec 64),
      ReadReady s 0#64 acc 8 false ∧ (Mem.Call.read 0#64 8 acc).run s = .ok v t ∧
      MemFaultCutV3 s t [(false, 0#64, 8)] 8 [] ∧
      ∀ i < 8, el0ReadByte? s (0#64 + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) := by
  have hw : (8 = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hq := q0 8 hw
  have sc := scope .AccessType_GPR false false (.inl rfl)
  have hd := rdData .AccessType_GPR false (.inl rfl)
  have hl := rdLittle .AccessType_GPR false false (.inl rfl)
  have back := backedSome .AccessType_GPR false false (IsAligned__1 0#64 8) (.inl rfl) 8 (by decide)
  have notOrd : ((rd .AccessType_GPR false false).acqsc || (rd .AccessType_GPR false false).acqpc ||
      (rd .AccessType_GPR false false).relsc) = false := by decide +kernel
  have noH : ((rd .AccessType_GPR false false).acctype == .AccessType_ASIMD && 8 == 16 && IsAligned__1 0#64 8) =
      false := rfl
  have ready : ∀ alt ∈ (translate c1 (memOf s1) (accessOf (rd .AccessType_GPR false false)
      (IsAligned__1 0#64 (8 : Nat))) 0#64).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
        ∀ i < 8, ((applyUpdate c1.ee s1.mem alt.update).get? (pa + i)).isSome := by
    intro alt h
    obtain ⟨a, g, p, ho⟩ := okAltR .AccessType_GPR false false (.inl rfl) h
    exact ⟨0x20000, a, g, p, ho, back alt h _ _ _ _ ho⟩
  obtain ⟨value, final, completed, _⟩ := memRead2_quantitySingle_run false sc hd MappedRW.memPremises hw hq noH hl
    (fun o => by rw [notOrd] at o; cases o) ready

  have hrun : Mem_read 0#64 8 (rd .AccessType_GPR false false) s1 = .ok value final := by
    unfold Mem_read
    simp only [show (8 == 1 || 8 == 2 || 8 == 4 || 8 == 8 || 8 == 16) = true from rfl, ArmFull.assert,
      PreSail.assert, ite_true, pure_bind, Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
  have rr : ReadReady s1 0#64 (rd .AccessType_GPR false false) 8 false :=
    ⟨c1, planS, sc, hd, MappedRW.memPremises, hw, by simp, byteScopeR, planS_eq,
      planS_planOk, planS_back, hl, fun _ => by decide, by decide, by decide⟩
  obtain ⟨_, cut, vals⟩ := memRead_doneCutV3 (v := value) (t := final)
    witFp rfl MappedRW.dataBacked MappedRW.memPremises wbHost mappedWB rr
    SplitStore.split_disjoint (.inr ⟨rfl, hrun⟩) s1_inv
  exact ⟨s1, final, rd .AccessType_GPR false false, value, rr, hrun, cut, vals⟩

end IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
