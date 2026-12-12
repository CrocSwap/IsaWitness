/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.AbortConfig
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairTerminal
import all IsaWitness.Std.Arch.Translate.Defs.Run
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.SplitStore
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime

open IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false

set_option maxHeartbeats 2000000
private theorem split_cfg {W : Footprint} {sX u : State}
    (h : Cycle.Proof.ExecInvW W sX u)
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
    {z : State} (ab : (Mem.Call.writeP va n acc true v).run u = .error (.User (.Error_ExceptionTaken ())) z) :
    ∀ q, cfgAt z q = cfgAt u q := by
  have raw := memSet2_pairAlignedCross_normal_or_fault_with_terminal
    (terminal := fun t => ∀ q, cfgAt t q = cfgAt u q) scope store memory gpr v width aligned
    crosses little firstRam secondRam (by
      intro t regs addr fault before shape access br
      exact Cycle.Proof.dataAbort_cfg h addr acc (by rw [gpr]; rfl) fault before shape access
        (br.trans regs) scope host)
  change Mem_set__1 va n acc true v u = _ at ab
  unfold Mem_set__1 at ab
  simp only [Sail.BitVec.castWidth_eq] at ab
  rcases raw with ⟨_, ok, _⟩ | ⟨_, err, cfg⟩
  · rw [ab] at ok
    cases ok
  · rw [ab] at err
    cases err
    exact cfg
end IsaWitness.Std.Leak
