/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.StxrFail.Frames

/-!
# STXR failure path, instruction level (Lane CO, O-StxrFail, burn-5 r7 R7-1)

Success frames on `rmteObs` (registers, memory, tags, events) for the address/data prelude of
`execute_aarch64_instrs_memory_exclusive_single`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
namespace IsaWitness.Std.Leak.StxrFail
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- Registers, memory, tags and events. -/
@[expose] def rmteObs (s : State) :=
  (s.regs, s.mem, s.tags, s.events)

theorem occLabel_rmte (site : Nat) :
    IsaWitness.Std.Kit.Core.SuccessFrame.Preserves rmteObs
      (PreSail.occLabel site : SailM ChoiceLabel) := by
  intro s v t h
  simp only [PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    EStateM.Result.ok.injEq] at h
  rcases h with ⟨_, rfl⟩
  rfl

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.StxrFail.occLabel_rmte" in
source_success_projection_frame RMTE.ArmFull.Functions.CreateAccDescExLDST :
  (fun (a0 : MemOp) (a1 a2 : Bool) => CreateAccDescExLDST a0 a1 a2) using rmteObs

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.StxrFail.occLabel_rmte" in
source_success_projection_frame RMTE.ArmFull.Functions.CheckSPAlignment :
  (fun (a0 : Unit) => CheckSPAlignment a0) using rmteObs

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.StxrFail.occLabel_rmte" in
source_success_projection_frame RMTE.ArmFull.Functions.SP_read :
  (fun (a0 : Unit) => SP_read a0) using rmteObs

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.StxrFail.occLabel_rmte" in
source_success_projection_frame RMTE.ArmFull.Functions.X_read :
  (fun (a0 : Int) (a1 : Nat) => X_read a0 a1) using rmteObs

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.StxrFail.occLabel_rmte" in
source_success_projection_frame RMTE.ArmFull.Functions.BigEndian :
  (fun (a0 : AccessType) => BigEndian a0) using rmteObs

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.StxrFail.occLabel_rmte" in
source_success_projection_frame RMTE.ArmFull.Functions.__UNKNOWN_bits :
  (fun (a0 : Nat) => __UNKNOWN_bits a0) using rmteObs

local notation "SP" => IsaWitness.Std.Kit.Core.SuccessFrame.Preserves rmteObs

private theorem bind_ok {α β : Type} {m : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (m >>= k) s = .ok b t) : ∃ a u, m s = .ok a u ∧ k a u = .ok b t := by
  simp only [Bind.bind, EStateM.bind] at h
  cases o : m s with
  | error e u => rw [o] at h; cases h
  | ok a u => rw [o] at h; exact ⟨a, u, rfl, h⟩

theorem sp_bind {α β : Type} {m : SailM α} {k : α → SailM β} (hm : SP m) (hk : ∀ a, SP (k a)) :
    SP (m >>= k) := by
  intro s b t h
  obtain ⟨a, u, h1, h2⟩ := bind_ok h
  exact (hk a u b t h2).trans (hm s a u h1)

theorem sp_pure {α : Type} (a : α) : SP (pure a : SailM α) := by
  intro s b t h
  simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  rw [h.2]

theorem sp_map {α β : Type} (f : α → β) {m : SailM α} (hm : SP m) : SP (f <$> m) := by
  intro s b t h
  simp only [Functor.map, EStateM.map] at h
  cases o : m s with
  | error e u => rw [o] at h; cases h
  | ok a u =>
    rw [o] at h; injection h with h1 h2; subst h2; exact hm s a _ o

theorem sp_undef (l : ChoiceLabel) (n : Nat) :
    SP (PreSail.undefined_bitvector_at l n : SailM (BitVec n)) := by
  intro s b t h
  simp only [PreSail.undefined_bitvector_at, PreSail.chooseAt, Bind.bind, EStateM.bind,
    get, getThe, MonadStateOf.get, EStateM.get, Pure.pure, EStateM.pure,
    EStateM.Result.ok.injEq] at h
  rw [h.2]

theorem sp_assert (b : Bool) (msg : String) : SP (ArmFull.assert b msg) := by
  intro s v t h
  unfold ArmFull.assert PreSail.assert at h
  split at h
  · simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h; rw [h.2]
  · cases h

/-- **STXR split (burn-5 r7 R7-1).** Every successful run of the STORE form of
`execute_aarch64_instrs_memory_exclusive_single` reaches its monitor check from a state with
the same registers, memory, tags and events. When the check returns `false`, the rest of the
run leaves the event log unchanged. -/
theorem stxr_store_split {acqrel : Bool} {datasize elsize n : Nat} {pair : Bool} {regsize : Nat}
    {rn_unknown rt_unknown : Bool} {rs rt rt2 : Nat} {tagchecked : Bool} {st fin : State}
    (h : execute_aarch64_instrs_memory_exclusive_single acqrel datasize elsize .MemOp_STORE n pair
      regsize rn_unknown rt_unknown rs rt rt2 tagchecked st = .ok () fin) :
    ∃ (addr : BitVec 64) (u : State) (b : Bool) (v : State), rmteObs u = rmteObs st ∧
      AArch64_ExclusiveMonitorsPass addr (Sail.Int.toNatChecked (Int.ediv datasize 8) : Int) u =
        .ok b v ∧
      (b = false → fin.events = v.events) := by
  unfold execute_aarch64_instrs_memory_exclusive_single at h
  simp only [bind_assoc] at h
  have ev : ∀ {α : Type} {m : SailM α} {s t : State} {a : α}, Preserves eventsObs m →
      m s = .ok a t → t.events = s.events := by
    intro α m s t a hp hr
    have := hp s
    rw [hr] at this
    exact this
  obtain ⟨_, u1, h1, h⟩ := bind_ok h
  obtain ⟨_, u2, h2, h⟩ := bind_ok h
  obtain ⟨_, u3, h3, h⟩ := bind_ok h
  obtain ⟨_, u4, h4, h⟩ := bind_ok h
  obtain ⟨acc, u5, h5, h⟩ := bind_ok h
  obtain ⟨addr, u6, h6, h⟩ := bind_ok h
  obtain ⟨_, u7, h7, h⟩ := bind_ok h
  obtain ⟨b, v, h8, h⟩ := bind_ok h
  have e1 := occLabel_rmte _ _ _ _ h1
  have e2 := sp_undef _ _ _ _ _ h2
  have e3 := occLabel_rmte _ _ _ _ h3
  have e4 := sp_map _ (sp_undef _ _) _ _ _ h4
  have e5 := RMTE.ArmFull.Functions.CreateAccDescExLDST _ _ _ _ _ _ h5
  have spAddr : SP (if (n == 31) = true then (CheckSPAlignment () >>= fun _ => SP_read ())
      else if rn_unknown = true then __UNKNOWN_bits 64 else X_read (↑n) 64) := by
    split
    · exact sp_bind (RMTE.ArmFull.Functions.CheckSPAlignment ()) fun _ =>
        RMTE.ArmFull.Functions.SP_read ()
    · split
      · exact RMTE.ArmFull.Functions.__UNKNOWN_bits 64
      · exact RMTE.ArmFull.Functions.X_read _ _
  have e6 := spAddr _ _ _ h6
  have e7 : rmteObs u7 = rmteObs u6 := by
    revert h7
    split
    · exact fun h7 => sp_map _ (RMTE.ArmFull.Functions.__UNKNOWN_bits _) _ _ _ h7
    · split
      · exact fun h7 => (sp_bind (sp_assert _ _) fun _ =>
          sp_bind (sp_map _ (RMTE.ArmFull.Functions.X_read _ _)) fun _ =>
          sp_bind (sp_map _ (RMTE.ArmFull.Functions.X_read _ _)) fun _ =>
          sp_bind (RMTE.ArmFull.Functions.BigEndian _) fun _ => sp_pure _) _ _ _ h7
      · exact fun h7 => (sp_bind (sp_assert _ _) fun _ =>
          sp_map _ (RMTE.ArmFull.Functions.X_read _ _)) _ _ _ h7
  refine ⟨addr, u7, b, v, e7.trans (e6.trans (e5.trans (e4.trans (e3.trans (e2.trans e1))))),
    h8, fun hb => ?_⟩
  subst hb
  simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc] at h
  obtain ⟨w9, v1, g1, h⟩ := bind_ok h
  have f1 : v1.events = v.events := ev (fun _ => rfl) g1
  obtain ⟨st1, v2, g2, h⟩ := bind_ok h
  have f2 : v2.events = v1.events := by
    revert g2
    split
    · intro g2
      obtain ⟨_, w, g3, g4⟩ := bind_ok g2
      have := ev (WalkEvents.ArmFull.Functions.SPESetDataVirtualAddress _) g3
      simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at g4
      rw [← g4.2, this]
    · intro g2
      simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at g2
      rw [g2.2]
  obtain ⟨_, v3, g5, h⟩ := bind_ok h
  have f3 := ev (WalkEvents.ArmFull.Functions.X_set _ _ _) g5
  obtain ⟨w15, v4, g6, h⟩ := bind_ok h
  have f4 : v4.events = v3.events := ev (fun _ => rfl) g6
  have f5 : fin.events = v4.events := by
    revert h
    split
    · exact fun h => ev (WalkEvents.ArmFull.Functions.SPESampleExtendedLoadStore _ _ _ _) h
    · intro h
      simp only [Pure.pure, EStateM.pure, EStateM.Result.ok.injEq] at h
      rw [h.2]
  rw [f5, f4, f3, f2, f1]

end IsaWitness.Std.Leak.StxrFail
end
