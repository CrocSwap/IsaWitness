/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.SplitStore
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Std.Arch.Translate.Defs.Run
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

set_option maxHeartbeats 2000000
/-- The successful single-copy trace premise is needed only at the actual low half.
The faulting half contributes no data bytes, even when it updates a descriptor. -/
public theorem split_store_bytes {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX u : State}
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
    {z : State} (ab : (Mem.Call.writeP va n acc true v).run u = .error (.User (.Error_ExceptionTaken ())) z) :
    EventsPrefix u z ∧ ∃ k < n, (k = 0 ∨ k = readHalf n) ∧
      (∀ b, b ∈ runBytes u z ↔ b ∈ accBytes [(true, va, k)]) ∧
      ((k = 0 ∧ ∃ a ∈ (translate c (memOf u) (accessOf acc true) va).alts,
        z.mem = applyUpdate c.ee u.mem a.update ∧ ∃ f l, a.outcome = .fault f l) ∨
       k = readHalf n ∧ ∃ (t : State) (lo : BitVec (readHalf n * 8)),
        (∀ j < readHalf n, lo.extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8) ∧
        StorePost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n)
          (Sail.BitVec.castWidth lo) t ∧
        ∃ a ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          z.mem = applyUpdate c.ee t.mem a.update ∧ ∃ f l, a.outcome = .fault f l) := by
  rcases split_store_abort hW ha64 hB h host scope store gpr memory width aligned crosses little v
      firstRam secondRam with ⟨_, _, _, _, ok, _⟩ | ⟨z', err, stop⟩
  · rw [ab] at ok
    cases ok
  rw [ab] at err
  cases err
  rcases stop with ⟨p, empty, initial⟩ | ⟨t, ⟨x, lo, f, bytes, ok, post⟩, p, empty, mem⟩
  · refine ⟨p, 0, by omega, .inl rfl, ?_, .inl ⟨rfl, initial⟩⟩
    intro b
    rw [accBytes_one, runBytes, empty]
    simp [traceBytes, VaRange]
  obtain ⟨q, tr⟩ := one x t lo f ok
  have ut := (EventsPrefix.of_eq f.2.2.1).trans q
  refine ⟨ut.trans p, readHalf n, by rw [readHalf_eq]; omega, .inr rfl, ?_,
    .inr ⟨rfl, t, lo, bytes, post, mem⟩⟩
  intro b
  have eq : eventDelta u t = eventDelta x t := by unfold eventDelta; rw [f.2.2.1]
  rw [runBytes, ut.eventDelta_append p, dataVATraceV2_append, empty, List.append_nil, eq, tr,
    traceBytes_one, accBytes_one]
end IsaWitness.Std.Translate.Proof
