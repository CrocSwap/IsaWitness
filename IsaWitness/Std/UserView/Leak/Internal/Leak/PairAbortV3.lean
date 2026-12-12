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
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SplitAbortV3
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
private theorem simd_write_laneV3 {W : Footprint} {sX s : State}
    (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} (host : c.regime = .Regime_EL20) (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (simd : acc.acctype = .AccessType_ASIMD) (aligned pair : Bool) (value : BitVec 64)
    (pairAligned : pair = true → aligned = true) (quantity : inQuantity16 va 8)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) :
    NormalOrTakenWith (fun u => (∀ q, cfgAt u q = cfgAt s q) ∧ EventsPrefix s u ∧ dataVATraceV3 (eventDelta s u) = [] ∧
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
  · exact Or.inr (memSingleSet_fault_taken_with_terminal (fun u => (∀ q, cfgAt u q = cfgAt s q) ∧ EventsPrefix s u ∧ dataVATraceV3 (eventDelta s u) = [] ∧
        ∃ a ∈ (translate c (memOf s) (accessOf acc aligned) va).alts, u.mem = applyUpdate c.ee s.mem a.update) s va 8 acc aligned pair
      value width quantity memory.lse2 memory.noMTE2
      (abort_terminal_cfgV3 (n := 8) h scope host store.gpr aligned faults))
end IsaWitness.Std.Translate.Proof

open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

open IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false

set_option maxHeartbeats 2000000
public theorem memSimd_store_abortCutV3 {W : Footprint} {sX s : State}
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
      EventsPrefix x t ∧ NoSveData x t ∧ dataVATraceV2 (eventDelta x t) = [(some va.toNat, 8, true)])
    (sep : DescDisjoint s) (low : va.toNat + 16 ≤ 2^55)
    (inj : El0PAInjOn s (fun q => va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + 16))
    {z : State} (ab : Mem_set__2 va 16 acc pair false value s = .error (.User (.Error_ExceptionTaken ())) z) :
    NoSveData s z ∧ ∃ k < 16, (k = 0 ∨ k = 8) ∧
      MemFaultCutV3 s z [(true, va, 16)] k (byteWrites va value k) := by
  let stop := fun u => NoSveData s u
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
      NoSveData s t ∧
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
    rcases simd_write_laneV3 hT host here store (simdHalf_memPremises scope memory frame.1)
        simd aligned pair lo pairAligned firstQuantity (by rw [sameMem]; exact firstRam) with
        ⟨⟨⟩, u, completed, post⟩ | ⟨u, bad, cfg, p, tr, a, ha, mem⟩
    · obtain ⟨p, ns, _⟩ := one t u lo frame completed
      have hU := Cycle.Proof.execInvW_pairPost hB hT here.cfg noFetch isWrite
        (Cycle.Proof.storePage_of_quantity width8 firstQuantity) post
        (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := post; exact ht)
      rw [sameMem] at post
      have regs : u.regs = t.regs := by obtain ⟨_, _, _, _, _, _, _, e, _⟩ := post; exact e
      exact .inl ⟨(), u, completed, regs.trans frame.1, hU, st.trans p, by unfold NoSveData; rw [eq]; exact ns,
        lo, vals, PairPost.before frame post⟩
    · exact .inr ⟨u, bad, noSveData_of_traceNilV3 (by rw [eq, tr])⟩
  case refine_2 =>
    intro high t regs stable
    obtain ⟨hT, p, ns, lo, vals, post⟩ := stable
    obtain ⟨here, ram⟩ := secondRam lo t post
    rcases simd_write_laneV3 hT host here store (simdHalf_memPremises scope memory regs)
        simd aligned pair high pairAligned secondQuantity ram with
        ⟨v, u, ok, _⟩ | ⟨u, bad, cfg, tu, empty, a, ha, mem⟩
    · exact .inl ⟨v, u, ok, trivial⟩
    exact .inr ⟨u, bad, ns.join (noSveData_of_traceNilV3 empty) p tu⟩
  rcases result with ⟨_, _, ok, _⟩ | ⟨_, err, final⟩
  · rw [ab] at ok; cases ok
  rw [ab] at err
  cases err
  obtain ⟨k, hk, which, cut⟩ := memSimd_store_abortCut hB h host scope store memory pair eightAligned
    simd little value firstRam secondRam (fun x t lo f e =>
      let ⟨p, _, tr⟩ := one x t lo f e
      ⟨p, tr⟩) sep low inj ab
  exact ⟨final, k, hk, which, (cut.toV3 final).1⟩

end IsaWitness.Std.Leak
