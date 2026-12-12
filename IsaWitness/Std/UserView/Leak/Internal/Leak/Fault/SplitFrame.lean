/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.SplitBytes
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.SplitConfig
import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.CallBacking
import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.StoreBytes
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
public theorem split_store_frame {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : Cycle.DataMemoryBacked sX) (h : Cycle.Proof.ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (host : c.regime = .Regime_EL20) (scope : InScope u va acc c) (store : StoreAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (memory : MemPremises u) (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (firstRam : ∀ alt ∈ (translate c (memOf u) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      StorePost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) low t →
      InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (one : ∀ (x t : State) (lo : BitVec (readHalf n * 8)), Frame u x →
      AArch64_MemSingle_set__1 va (readHalf n) acc true false lo x = .ok () t →
      EventsPrefix x t ∧ dataVATraceV2 (eventDelta x t) = [(some va.toNat, readHalf n, true)])
    (sep : DescDisjoint u)
    (low : va.toNat + n ≤ 2^55)
    (inj : El0PAInjOn u (fun q => va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n))
    {z : State} (ab : (Mem.Call.writeP va n acc true v).run u = .error (.User (.Error_ExceptionTaken ())) z) :
    EventsPrefix u z ∧ ∃ k < n, (k = 0 ∨ k = readHalf n) ∧
      (∀ b, b ∈ runBytes u z ↔ b ∈ accBytes [(true, va, k)]) ∧
      (∀ q : BitVec 64, q.toNat < 2^55 → ∀ b, el0ReadByte? z q = some b →
        if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + k then
          v.extractLsb' (8 * (q.toNat - va.toNat)) 8 = b else el0ReadByte? u q = some b) := by
  have cfg := split_cfg h host scope store gpr memory width aligned crosses little v firstRam secondRam ab
  obtain ⟨pref, k, hk, size, bytes, cut⟩ := split_store_bytes hW ha64 hB h host scope store gpr memory width
    aligned crosses little v firstRam secondRam one ab
  refine ⟨pref, k, hk, size, bytes, ?_⟩
  intro q ql b seen
  have data : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  rcases cut with ⟨rfl, a, ha, mem, _⟩ | ⟨rfl, t, lo, vals, post, a, ha, mem, _⟩
  · obtain ⟨_, _, byte, old⟩ := fault_update_frame (Cycle.takenInv_refl u) sep scope.cfg data ha mem (cfg q) seen
    rw [ite_eq_right (by omega)]
    exact old.trans byte
  have half : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨ readHalf n = 16 := by
    rw [readHalf_eq]; omega
  have al : isAligned va (readHalf n) = true := by rwa [readHalf_eq]
  have quantity := inQuantity16_of_aligned half al
  have ti := Cycle.takenInv_storePost (backed_at_call h hB) (Cycle.takenInv_refl u) scope.cfg data
    (show (accessOf acc true).write = true from store.write) (Cycle.Proof.storePage_of_quantity half quantity)
    post (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, tags⟩ := post; exact tags)
  have regs : t.regs = u.regs := by obtain ⟨_, _, _, _, _, _, _, r, _⟩ := post; exact r
  have hi := (secondRam _ _ post).1.cfg
  rw [cfgAt_regs_only u t _ regs] at hi
  obtain ⟨p, addr, byte, old⟩ := fault_update_frame ti sep hi data ha mem (cfg q) seen
  have inj' : El0PAInjOn u (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + readHalf n) := by
    intro y hy
    exact inj y ⟨hy.1, Nat.lt_trans hy.2 (by omega)⟩
  have result := store_post_bytes (Cycle.takenInv_refl u) scope.cfg store half (by simpa [isAligned] using al)
    (by omega) sep inj' post ql addr
  rw [result] at byte
  split
  · rename_i inside
    rw [ite_eq_left inside, extractLsb'_castWidth (Nat.mul_comm _ _), vals _ (by omega)] at byte
    exact Option.some.inj byte
  · rename_i outside
    rw [ite_eq_right outside] at byte
    exact old.trans byte
end IsaWitness.Std.Leak
