/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreByteCross
import all IsaWitness.Std.Cycle.Proof.S3StoreByteCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import IsaWitness.Std.Model.Run
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-!
# S3 write side: the crossing byte-by-byte store with walk-value agreement

`S3StoreByteCross.memSet2DataByteCross_runOK2` assumes each byte's backing (`ram`) at every state `t` with the call
registers whose memory satisfies `CrossingReadMemory`. That relation fixes only the walks' read addresses and byte
presence, not the values read, so once a lane's walk reaches a leaf a memory with the same reads can point it
anywhere: no completed crossing store meets the premise.

Here the backing is assumed only at memories reached from the call memory by the lanes' own steps (`StoreWalked`):
each step is a lane walk's descriptor update followed by that lane's one-byte store at its output address, exactly
the memory a lane's `StorePost` records. The byte tags premise (`chunkTags`) is dropped: `StorePost` carries the
tags. The proof is the original one with `StoreWalked` added to the byte loop's invariant. Suffix `V`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

public section

/-- One lane step of the crossing store: an ok alternative of some lane's walk (`va + j`, `j < n`) at `m`, its
descriptor update applied to `m`, and one byte stored at its output address. -/
def StoreStep (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64) (n : Nat)
    (m m' : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  ∃ (aligned : Bool) (j : Nat), j < n ∧
    ∃ alt ∈ (translate c (fun a => m.getD a 0) (accessOf acc aligned) (va + BitVec.ofNat 64 j)).alts,
      ∃ (pa : Nat) (attrs : Attrs) (ng gp : Bool), alt.outcome = .ok pa attrs ng gp ∧
        ∃ byte : BitVec (8 * 1), m' = storeBytes (applyUpdate c.ee m alt.update) pa byte

/-- `m` is `base` after a sequence of the crossing store's own lane steps (`StoreStep`): the reflexive-transitive
closure, stated as the least set containing `base` and closed under `StoreStep`. -/
def StoreWalked (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64) (n : Nat)
    (base m : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  ∀ P : Std.ExtHashMap Nat (BitVec 8) → Prop, P base → (∀ x y, P x → StoreStep c acc va n x y → P y) → P m

theorem StoreWalked.refl {c : Cfg} {acc : AccessDescriptor} {va : BitVec 64} {n : Nat}
    {base : Std.ExtHashMap Nat (BitVec 8)} : StoreWalked c acc va n base base :=
  fun _ h0 _ => h0

theorem StoreWalked.step {c : Cfg} {acc : AccessDescriptor} {va : BitVec 64} {n : Nat}
    {base m : Std.ExtHashMap Nat (BitVec 8)} (aligned : Bool) (j : Nat) (hj : j < n) {alt : Alt}
    (member : alt ∈ (translate c (fun a => m.getD a 0) (accessOf acc aligned) (va + BitVec.ofNat 64 j)).alts)
    {pa : Nat} {attrs : Attrs} {ng gp : Bool} (ok : alt.outcome = .ok pa attrs ng gp) (byte : BitVec (8 * 1))
    (h : StoreWalked c acc va n base m) :
    StoreWalked c acc va n base (storeBytes (applyUpdate c.ee m alt.update) pa byte) :=
  fun P h0 hs => hs _ _ (h P h0 hs) ⟨aligned, j, hj, alt, member, pa, attrs, ng, gp, ok, byte, rfl⟩
end

/-- **The crossing byte-by-byte store, as `NormalOrTakenWith`.** -/
private theorem memSet2DataByteCross_memV {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : Cycle.DataMemoryBacked sX) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c) (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      StoreWalked c acc va n s.mem t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
            ∀ k < 8, pa ≠ a + k) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_set__2 va n acc pair false value) s
      (fun _ t => t.regs = s.regs ∧ Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem ∧
        StoreWalked c acc va n s.mem t.mem) := by
  have notFetch : ∀ al, (accessOf acc al).fetch = false := by
    intro al
    unfold accessOf
    rcases store.gpr with kind | kind <;> rw [kind] <;> rfl
  have isWrite : ∀ al, (accessOf acc al).write = true := fun _ => store.write
  have raw := memSet2_byteCross_of_guard_state (terminal := Cycle.Proof.ReadAbortDone W sX) scope store.be memory
    (fun t frame => unalignedFaults_run scope store memory frame.1) noHalves value width
    pair misaligned crosses little
    (fun t => Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem ∧
      StoreWalked c acc va n s.mem t.mem) ⟨h, ⟨fun _ _ => rfl, fun _ => id⟩, .refl⟩
    (fun a b fr st => ⟨Cycle.Proof.execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 st.1, by rw [fr.2.1]; exact st.2.1,
      by rw [fr.2.1]; exact st.2.2⟩)
    (fun k a st => ⟨Cycle.Proof.execInvW_same (s := a) (t := bumpState k a) rfl rfl rfl st.1, st.2⟩) ?_
  case refine_1 =>
    intro i hi flag byte t regs ⟨hT, stable, walked⟩
    have here := inScope_transport (scopes i hi) regs (stable.1 i hi) stable.2
    have result := storeChunk_mem hW ha64 here store flag byte
      (by rw [regs]; exact memory.lse2) (by rw [regs]; exact memory.noMTE2)
      (fun alt member pa attrs ng gp outcome => by
        obtain ⟨ordinary, bound, _⟩ := ram i hi flag t regs stable walked alt member pa attrs ng gp outcome
        exact ⟨ordinary, bound⟩) hT
    rcases result with ⟨⟨⟩, final, completed, post⟩ | fault
    · have hF : Cycle.Proof.ExecInvW W sX final :=
        Cycle.Proof.execInvW_storePost hB hT here.cfg (notFetch flag) (isWrite flag)
          (by
            intro _ _ pa _ _ _ _ k hk
            obtain rfl : k = 0 := by omega
            rfl)
          post (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, tg⟩ := post; exact tg)
      have future j (hj : j < n) := storeDataPost_scopeFrame store.gpr flag (Sail.BitVec.castWidth byte) post
        (va + BitVec.ofNat 64 j) (accessOf acc true) (by
          intro alt member pa attrs ng gp outcome a found byte index k hk
          have zero : byte = 0 := by omega
          simpa only [zero, Nat.add_zero] using
            (ram i hi flag t regs stable walked alt member pa attrs ng gp outcome).2.2 j hj a
              (by rw [← stable.1 j hj]; exact found) k hk)
      have ⟨sameRegs, _, present⟩ := future i hi
      refine Or.inl ⟨(), final, completed, sameRegs.trans regs, hF, ⟨?_, ?_⟩, ?_⟩
      · intro j hj
        exact ((future j hj).2.1).trans (stable.1 j hj)
      · exact fun a initial => present a (stable.2 a initial)
      · obtain ⟨alt, member, pa, a, g, p, outcome, -, memEq, -⟩ := post
        rw [memEq]
        exact .step flag i hi member outcome _ walked
    · exact Or.inr fault
  exact raw

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **The crossing byte-by-byte store call obligation.** At a call state `u` (`ExecInvW W sX u`), a misaligned
plain data store (`Mem_set__2 … pair false`) crossing a 16-byte quantity either completes keeping `ExecInvW W sX`
or takes a data abort into `ReadAbortDone W sX`. Tags come from `StorePost`; the lane backing is assumed only at memories reached from `u.mem` by the lanes' own
walk updates and byte stores (`StoreWalked`). -/
theorem memSet2DataByteCross_runOK2V {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (scopes : ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c)
    (store : Mem.Store.StoreAcc acc) (memory : Mem.Store.MemPremises u)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ Mem.Store.inQuantity16 va n) (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (ram : ∀ i < n, ∀ aligned (t : State), t.regs = u.regs → Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.StoreWalked c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          Translate.isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true)
            (va + BitVec.ofNat 64 j)).reads, ∀ k < 8, pa ≠ a + k) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__2 va n acc pair false value u) := by
  rcases Translate.Proof.memSet2DataByteCross_memV hW ha64 hB h scope scopes store memory noHalves value width pair
    misaligned crosses little ram with ⟨⟨⟩, final, completed, _, hfin, _⟩ | ⟨tE, taken, hdone⟩
  · rw [completed]
    exact (runOK2_ok _ _).2 hfin
  · rw [taken]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

end


end IsaWitness.Std.Cycle.Proof
