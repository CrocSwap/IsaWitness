/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.SplitBytes
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.SimdLow
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.SimdBytes
import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.CallBacking
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.FaultFrame
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Std.Arch.Translate.Defs.Run
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

open IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false

set_option maxHeartbeats 2000000
public theorem simd_store_frame {W : Footprint} {sX s : State}
    (hB : Cycle.DataMemoryBacked sX) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (host : c.regime = .Regime_EL20) (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (pair : Bool) (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (little : runVal (BigEndian acc.acctype) s = some false) (value : BitVec 128)
    (firstRam : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      PairPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee 8 low t →
      InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
          (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (one : ∀ (x t : State) (lo : BitVec 64), Frame s x →
      AArch64_MemSingle_set__1 va 8 acc (IsAligned__1 va (if pair then 8 else 16)) pair lo x = .ok () t →
      EventsPrefix x t ∧ dataVATraceV2 (eventDelta x t) = [(some va.toNat, 8, true)])
    (sep : DescDisjoint s) (low : va.toNat + 16 ≤ 2^55)
    (inj : El0PAInjOn s (fun q => va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + 16))
    {z : State} (ab : Mem_set__2 va 16 acc pair false value s = .error (.User (.Error_ExceptionTaken ())) z) :
    EventsPrefix s z ∧ ∃ k < 16, (k = 0 ∨ k = 8) ∧
      (∀ b, b ∈ runBytes s z ↔ b ∈ accBytes [(true, va, k)]) ∧
      (∀ q : BitVec 64, q.toNat < 2^55 → ∀ b, el0ReadByte? z q = some b →
        if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + k then
          value.extractLsb' (8 * (q.toNat - va.toNat)) 8 = b else el0ReadByte? s q = some b) := by
  let stop := fun z => EventsPrefix s z ∧ ∃ k < 16, (k = 0 ∨ k = 8) ∧
      (∀ b, b ∈ runBytes s z ↔ b ∈ accBytes [(true, va, k)]) ∧
      (∀ q : BitVec 64, q.toNat < 2^55 → ∀ b, el0ReadByte? z q = some b →
        if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + k then
          value.extractLsb' (8 * (q.toNat - va.toNat)) 8 = b else el0ReadByte? s q = some b)
  let aligned := IsAligned__1 va (if pair then 8 else 16)
  have pairAligned : pair = true → aligned = true := by
    intro hp
    subst pair
    exact isAligned1_of va 8 (by decide) eightAligned
  obtain ⟨firstQuantity, secondQuantity⟩ := simdHalf_quantities eightAligned
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [simd]; rfl
  have isWrite : (accessOf acc aligned).write = true := store.write
  have width8 : (8 : Nat) = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16 := by decide
  have result := simd_low (terminal := stop) scope store memory pair eightAligned simd little value
    (fun t => Cycle.Proof.ExecInvW W sX t ∧ EventsPrefix s t ∧
      dataVATraceV2 (eventDelta s t) = [(some va.toNat, 8, true)] ∧
      ∃ lo : BitVec 64, (∀ j < 8, lo.extractLsb' (8*j) 8 = value.extractLsb' (8*j) 8) ∧
        PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 lo t)
    (fun _ => True) ?_ ?_
  case refine_1 =>
    intro lo t frame vals
    have here := inScope_same_regs_mem scope frame.1 frame.2.1
    have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
    have hT := Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 h
    have st := EventsPrefix.of_eq frame.2.2.1
    have eq (x : State) : eventDelta s x = eventDelta t x := by unfold eventDelta; rw [frame.2.2.1]
    rcases simd_write_lane hT host here store (simdHalf_memPremises scope memory frame.1)
        simd aligned pair lo pairAligned firstQuantity (by rw [sameMem]; exact firstRam) with
        ⟨⟨⟩, u, completed, post⟩ | ⟨u, bad, cfg, p, tr, a, ha, mem⟩
    · obtain ⟨p, tr⟩ := one t u lo frame completed
      have hU := Cycle.Proof.execInvW_pairPost hB hT here.cfg noFetch isWrite
        (Cycle.Proof.storePage_of_quantity width8 firstQuantity) post
        (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := post; exact ht)
      rw [sameMem] at post
      have regs : u.regs = t.regs := by obtain ⟨_, _, _, _, _, _, _, e, _⟩ := post; exact e
      exact .inl ⟨(), u, completed, regs.trans frame.1, hU, st.trans p, by rw [eq, tr],
        lo, vals, PairPost.before frame post⟩
    · refine .inr ⟨u, bad, st.trans p, 0, by decide, .inl rfl, ?_, ?_⟩
      · intro b
        rw [runBytes, eq, tr, accBytes_one]
        simp [traceBytes, VaRange]
      · intro q _ b seen
        rw [sameMem] at ha
        rw [frame.2.1] at mem
        obtain ⟨_, _, byte, old⟩ := fault_update_frame (Cycle.takenInv_refl s) sep scope.cfg noFetch ha mem
          ((cfg q).trans (cfgAt_regs_only s t q frame.1)) seen
        rw [ite_eq_right (by omega)]
        exact old.trans byte
  case refine_2 =>
    intro high t regs stable
    obtain ⟨hT, p, tr, lo, vals, post⟩ := stable
    obtain ⟨here, ram⟩ := secondRam lo t post
    rcases simd_write_lane hT host here store (simdHalf_memPremises scope memory regs)
        simd aligned pair high pairAligned secondQuantity ram with
        ⟨v, u, ok, _⟩ | ⟨u, bad, cfg, tu, empty, a, ha, mem⟩
    · exact .inl ⟨v, u, ok, trivial⟩
    refine .inr ⟨u, bad, p.trans tu, 8, by decide, .inr rfl, ?_, ?_⟩
    · intro b
      rw [runBytes, p.eventDelta_append tu, dataVATraceV2_append, tr, empty, List.append_nil,
        traceBytes_one, accBytes_one]
    intro q ql b seen
    have ti := pair_inv (backed_at_call h hB) (Cycle.takenInv_refl s) scope.cfg noFetch isWrite
      (Cycle.Proof.storePage_of_quantity width8 firstQuantity) post
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := post; exact ht)
    have hc := (cfgAt_regs_only s t _ regs).symm.trans here.cfg
    obtain ⟨pa, addr, byte, old⟩ := fault_update_frame ti sep hc noFetch ha mem
      ((cfg q).trans (cfgAt_regs_only s t q regs)) seen
    have res := pair_post_bytes (Cycle.takenInv_refl s) scope.cfg store width8 eightAligned (by omega)
      sep (fun y hy => inj y ⟨hy.1, by omega⟩) (pair_aligned noFetch post) ql addr
    rw [res] at byte
    split
    · rename_i inside
      rw [ite_eq_left inside, vals _ (by omega)] at byte
      exact Option.some.inj byte
    · rename_i outside
      rw [ite_eq_right outside] at byte
      exact old.trans byte
  rcases result with ⟨_, _, ok, _⟩ | ⟨_, err, final⟩
  · rw [ab] at ok
    cases ok
  · rw [ab] at err
    cases err
    exact final
end IsaWitness.Std.Leak
