/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreCall
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

import all IsaWitness.Std.Arch.Memory.Internal.StorePair
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.TerminalConfig
import all IsaWitness.Std.Arch.Translate.Defs.Run
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false
private theorem low_casts {a b d : Nat} {x : BitVec a} {j : Nat} {y : BitVec 8}
    (h : a = b) (e : b = d) (eq : x.extractLsb' j 8 = y) :
    (Sail.BitVec.castWidth (m := d) (Sail.BitVec.castWidth (m := b) x)).extractLsb' j 8 = y := by
  rw [extractLsb'_castWidth e, extractLsb'_castWidth h, eq]


private theorem simd_low {terminal : State → Prop} {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc)
    (memory : MemPremises s) (pair : Bool) (eightAligned : va.toNat % 8 = 0)
    (simd : acc.acctype = .AccessType_ASIMD) (little : runVal (BigEndian acc.acctype) s = some false)
    (v : BitVec 128) (Stable : State → Prop) (Post : State → Prop)
    (first : ∀ (value : BitVec 64) t, Frame s t →
      (∀ j < 8, value.extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8) →
      NormalOrTakenWith terminal (AArch64_MemSingle_set__1 va 8 acc (IsAligned__1 va (if pair then 8 else 16)) pair value) t
        (fun _ u => u.regs = s.regs ∧ Stable u))
    (second : ∀ (value : BitVec 64) t, t.regs = s.regs → Stable t →
      NormalOrTakenWith terminal (AArch64_MemSingle_set__1 (BitVec.addInt va 8) 8 acc
        (IsAligned__1 va (if pair then 8 else 16)) pair value) t (fun _ t => Post t)) :
    NormalOrTakenWith terminal (Mem_set__2 va 16 acc pair false v) s (fun _ t => Post t) := by
  let aligned := IsAligned__1 va (if pair then 8 else 16)
  have h8 : IsAligned__1 va 8 = true := isAligned1_of va 8 (by decide) eightAligned
  have two : (acc.acctype == .AccessType_ASIMD && (16 : Nat) == 16 && IsAligned__1 va 8) = true := by
    rw [simd, h8]; rfl
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [store.be] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  unfold Mem_set__2
  dsimp only
  simp only [two, ite_true]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
      (fun _ _ draw => draw))) fun _ u draw => ?_
  have init := frame.trans draw
  have gate : Runs (if !aligned then AArch64_UnalignedAccessFaults acc va 16 else pure false)
      u (fun flag next => flag = false ∧ Frame u next) := by
    cases align : aligned
    · exact unalignedFaults_run scope store memory init.1
    · exact Runs.pure ⟨rfl, Frame.refl u⟩
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run gate) fun _ before alignPost => ?_
  obtain ⟨rfl, alignFrame⟩ := alignPost
  simp only [Bool.false_eq_true, ite_false]
  have checked := init.trans alignFrame
  rw [store.be]
  have endian := LdstKit.bigEndian_run before
    (by rw [checked.1]; exact scope.execEL0) (by rw [checked.1]; exact scope.aarch64)
    (by rw [checked.1]; exact scope.noA32) (by rw [checked.1]; exact scope.aa64el0)
  have littleAt : LdstKit.bigEnd before.regs = false := by rw [checked.1]; exact hbe
  rw [littleAt] at endian
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, LdstKit.bigEndState before, endian, rfl, rfl⟩ :
      Runs (BigEndian .AccessType_GPR) before (fun big t => big = false ∧ t = LdstKit.bigEndState before)))
    fun _ endianState endianPost => ?_
  obtain ⟨rfl, rfl⟩ := endianPost
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  let atStore := LdstKit.bigEndState before
  have total := checked.trans (frame_bigEndState before)
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := atStore)
    (P := fun _ t => t = atStore) (by rfl) rfl)) fun _ state same => ?_
  subst state
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1652) (fun _ _ f => f))) fun label w f1 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ v1 f2 => ?_
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1653) (fun _ _ f => f))) fun label v2 f3 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ ready f4 => ?_
  have readyFrame := ((total.trans f1).trans f2).trans (f3.trans f4)
  refine normalOrTakenWith_bind (first _ ready readyFrame ?_) fun _ middle firstPost => ?_
  case refine_2 => exact second _ middle firstPost.1 firstPost.2
  · intro j hj
    refine low_casts (by decide) (by decide) ?_
    simpa only [Nat.zero_add] using byte_extract v 63 0 j (by omega)

private theorem simd_write_lane {W : Footprint} {sX s : State}
    (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} (host : c.regime = .Regime_EL20) (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (simd : acc.acctype = .AccessType_ASIMD) (aligned pair : Bool) (value : BitVec 64)
    (pairAligned : pair = true → aligned = true) (quantity : inQuantity16 va 8)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) :
    NormalOrTakenWith (fun u => (∀ q, cfgAt u q = cfgAt s q) ∧ EventsPrefix s u ∧ dataVATraceV2 (eventDelta s u) = [] ∧
        ∃ a ∈ (translate c (memOf s) (accessOf acc aligned) va).alts, u.mem = applyUpdate c.ee s.mem a.update) (AArch64_MemSingle_set__1 va 8 acc aligned pair value) s
      (fun _ t => PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 value t) := by
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [simd]; rfl
  have width : (8 : Nat) = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16 := by decide
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have good : ∀ selected ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 := by
      intro selected hmem
      rw [singleton, List.mem_singleton] at hmem
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases pair
    · refine normalOrTakenWith_of_run ((storeSingle_run (n := 8) aligned value scope store memory.lse2
        memory.noMTE2 width quantity good).mono ?_)
      intro _ t post
      obtain ⟨selected, hmem, p, a, ng, gp, ran, regs, mem, _, _, other⟩ := post
      exact ⟨selected, hmem, p, a, ng, gp, ran, regs, mem, other⟩
    · have h : aligned = true := pairAligned rfl
      subst aligned
      exact normalOrTakenWith_of_run (storePair_run (n := 8) value scope store memory.lse2 memory.noMTE2
        (.inl rfl) quantity good)
  · exact Or.inr (memSingleSet_fault_taken_with_terminal (fun u => (∀ q, cfgAt u q = cfgAt s q) ∧ EventsPrefix s u ∧ dataVATraceV2 (eventDelta s u) = [] ∧
        ∃ a ∈ (translate c (memOf s) (accessOf acc aligned) va).alts, u.mem = applyUpdate c.ee s.mem a.update) s va 8 acc aligned pair
      value width quantity memory.lse2 memory.noMTE2
      (abort_terminal_cfg (n := 8) h scope host store.gpr aligned faults))
end IsaWitness.Std.Translate.Proof
