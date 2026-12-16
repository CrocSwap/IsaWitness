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

/-- The tail of the STORE form after the monitor check (verbatim from the model source). -/
def stxrTail (acqrel : Bool) (datasize : Nat) (rs : Nat) (address : BitVec 64)
    (accdesc : AccessDescriptor) (data : BitVec datasize) (w__7 : Bool) : SailM Unit := do
  let status : (BitVec 1) := 1#1
  let status ← (( do
    if (w__7 : Bool)
    then
      (do
        (Mem_set address (Sail.Int.toNatChecked ((Int.ediv datasize 8))) accdesc
          (Sail.BitVec.castWidth data))
        (ExclusiveMonitorsStatus ()))
    else
      (do
        let w__9 ← (( do readReg Register.SPESampleInFlight ) : SailM Bool )
        if (w__9 : Bool) then (do (SPESetDataVirtualAddress address)) else (pure (()))
        (pure (status))) ) : SailM (BitVec 1) )
  (X_set rs 32 (Sail.BitVec.zeroExtend status 32))
  let w__15 ← readReg Register.SPESampleInFlight
  if w__15 = true then
    SPESampleExtendedLoadStore (if acqrel = true then 1#1 else 0#1) (1#1) (0#1)
      (MemOp.MemOp_STORE == MemOp.MemOp_LOAD)
  else pure ()

/-- The prelude of the STORE form of `execute_aarch64_instrs_memory_exclusive_single`, up to the
monitor check: it returns the address, the access descriptor and the data. Verbatim from the
model source. -/
def stxrPre (acqrel : Bool) (datasize n : Nat) (pair rn_unknown rt_unknown : Bool)
    (rt rt2 : Nat) (tagchecked : Bool) :
    SailM (BitVec 64 × AccessDescriptor × BitVec datasize) := do
  let _ ← (( do (undefined_bitvector_at (← occLabel 4435) 64) ) : SailM (BitVec 64) )
  let _ ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 4436)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let accdesc ← (( do (CreateAccDescExLDST .MemOp_STORE acqrel tagchecked) ) :
    SailM AccessDescriptor )
  let address ← (( do
    if ((n == 31) : Bool)
    then (do (CheckSPAlignment ()); (SP_read ()))
    else (do if (rn_unknown : Bool) then (do (__UNKNOWN_bits 64)) else (do (X_read n 64))) ) :
    SailM (BitVec 64) )
  let data ← (( do
    if (rt_unknown : Bool)
    then (do ((Sail.BitVec.castWidth ) <$> (__UNKNOWN_bits datasize)))
    else
      (do
        if (pair : Bool)
        then
          (do
            ArmFull.assert (((Int.ediv datasize 2) == 8) || (((Int.ediv datasize 2) == 16) ||
              (((Int.ediv datasize 2) == 32) || ((Int.ediv datasize 2) == 64))))
              "sail-inputs/15-instrs64.sail:29382.135-29382.136"
            let el1 ← (( do ((Sail.BitVec.castWidth ) <$> (X_read rt
              (Sail.Int.toNatChecked ((Int.ediv datasize 2))))) ) : SailM (BitVec (datasize / 2)) )
            let el2 ← (( do ((Sail.BitVec.castWidth ) <$> (X_read rt2
              (Sail.Int.toNatChecked ((Int.ediv datasize 2))))) ) : SailM (BitVec (datasize / 2)) )
            let w__4 ← (( do (BigEndian accdesc.acctype) ) : SailM Bool )
            let w__5 : (BitVec datasize) :=
              if (w__4 : Bool)
              then (Sail.BitVec.castWidth (el1 +++ el2))
              else (Sail.BitVec.castWidth (el2 +++ el1))
            (pure ((w__5 : (BitVec datasize)))))
        else
          (do
            ArmFull.assert ((((datasize == 8) || (datasize == 16)) || (datasize == 32)) ||
              (datasize == 64)) "sail-inputs/15-instrs64.sail:29387.61-29387.62"
            ((Sail.BitVec.castWidth ) <$> (X_read rt datasize)))) ) : SailM (BitVec datasize) )
  pure (address, accdesc, data)

/-- The STORE form factors through `stxrPre` and then the monitor check. -/
theorem stxr_store_factor (acqrel : Bool) (datasize elsize n : Nat) (pair : Bool) (regsize : Nat)
    (rn_unknown rt_unknown : Bool) (rs rt rt2 : Nat) (tagchecked : Bool) :
    execute_aarch64_instrs_memory_exclusive_single acqrel datasize elsize .MemOp_STORE n pair
      regsize rn_unknown rt_unknown rs rt rt2 tagchecked =
    (stxrPre acqrel datasize n pair rn_unknown rt_unknown rt rt2 tagchecked >>= fun p =>
      AArch64_ExclusiveMonitorsPass p.1 (Sail.Int.toNatChecked (Int.ediv datasize 8) : Int) >>=
        fun w => stxrTail acqrel datasize rs p.1 p.2.1 p.2.2 w) := by
  unfold execute_aarch64_instrs_memory_exclusive_single stxrPre
  simp only [bind_assoc, pure_bind]
  rfl

/-- The prelude keeps registers, memory, tags and events. -/
theorem stxrPre_rmte (acqrel : Bool) (datasize n : Nat) (pair rn_unknown rt_unknown : Bool)
    (rt rt2 : Nat) (tagchecked : Bool) :
    SP (stxrPre acqrel datasize n pair rn_unknown rt_unknown rt rt2 tagchecked) := by
  unfold stxrPre
  refine sp_bind (sp_bind (occLabel_rmte _) fun _ => sp_undef _ _) fun _ => ?_
  refine sp_bind (sp_bind (occLabel_rmte _) fun _ => sp_map _ (sp_undef _ _)) fun _ => ?_
  refine sp_bind (RMTE.ArmFull.Functions.CreateAccDescExLDST _ _ _) fun acc => ?_
  refine sp_bind ?_ fun _ => ?_
  · split
    · exact sp_bind (RMTE.ArmFull.Functions.CheckSPAlignment ()) fun _ =>
        RMTE.ArmFull.Functions.SP_read ()
    · split
      · exact RMTE.ArmFull.Functions.__UNKNOWN_bits 64
      · exact RMTE.ArmFull.Functions.X_read _ _
  refine sp_bind ?_ fun _ => sp_pure _
  split
  · exact sp_map _ (RMTE.ArmFull.Functions.__UNKNOWN_bits _)
  · split
    · exact sp_bind (sp_assert _ _) fun _ =>
        sp_bind (sp_map _ (RMTE.ArmFull.Functions.X_read _ _)) fun _ =>
        sp_bind (sp_map _ (RMTE.ArmFull.Functions.X_read _ _)) fun _ =>
        sp_bind (RMTE.ArmFull.Functions.BigEndian _) fun _ => sp_pure _
    · exact sp_bind (sp_assert _ _) fun _ => sp_map _ (RMTE.ArmFull.Functions.X_read _ _)

/-- After a failed monitor check, the tail keeps the event log. -/
theorem stxrTail_false_events {acqrel : Bool} {datasize rs : Nat} {address : BitVec 64}
    {accdesc : AccessDescriptor} {data : BitVec datasize} {v fin : State}
    (h : stxrTail acqrel datasize rs address accdesc data false v = .ok () fin) :
    fin.events = v.events := by
  have ev : ∀ {α : Type} {m : SailM α} {s t : State} {a : α}, Preserves eventsObs m →
      m s = .ok a t → t.events = s.events := by
    intro α m s t a hp hr
    have := hp s
    rw [hr] at this
    exact this
  unfold stxrTail at h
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

/-- **STXR split, pinned to the run (burn-5 r7 R7-1, r8 R8-1).** A successful run of the STORE
form of `execute_aarch64_instrs_memory_exclusive_single` IS: its prelude `stxrPre` run from `st` to
`u` returning `p`, then the monitor check on `p.1` from `u` returning `b`, then `stxrTail` with `b`.
All three are deterministic state transformers, so `p`, `u`, `b` and `v` are this run's own. The
prelude keeps registers, memory, tags and events, and after `b = false` the tail keeps the
event log. -/
theorem stxr_store_split {acqrel : Bool} {datasize elsize n : Nat} {pair : Bool} {regsize : Nat}
    {rn_unknown rt_unknown : Bool} {rs rt rt2 : Nat} {tagchecked : Bool} {st fin : State}
    (h : execute_aarch64_instrs_memory_exclusive_single acqrel datasize elsize .MemOp_STORE n pair
      regsize rn_unknown rt_unknown rs rt rt2 tagchecked st = .ok () fin) :
    ∃ (p : BitVec 64 × AccessDescriptor × BitVec datasize) (u : State) (b : Bool) (v : State),
      stxrPre acqrel datasize n pair rn_unknown rt_unknown rt rt2 tagchecked st = .ok p u ∧
      AArch64_ExclusiveMonitorsPass p.1 (Sail.Int.toNatChecked (Int.ediv datasize 8) : Int) u =
        .ok b v ∧
      stxrTail acqrel datasize rs p.1 p.2.1 p.2.2 b v = .ok () fin ∧
      rmteObs u = rmteObs st ∧ (b = false → fin.events = v.events) := by
  rw [stxr_store_factor] at h
  obtain ⟨p, u, h1, h⟩ := bind_ok h
  obtain ⟨b, v, h2, h3⟩ := bind_ok h
  refine ⟨p, u, b, v, h1, h2, h3, stxrPre_rmte _ _ _ _ _ _ _ _ _ _ _ _ h1, fun hb => ?_⟩
  subst hb
  exact stxrTail_false_events h3

end IsaWitness.Std.Leak.StxrFail
end
