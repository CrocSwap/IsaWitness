/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.ReadFrame
import all IsaWitness.Std.Cycle.Proof.S3ReadSimd
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairAlignedCross
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
import IsaWitness.Std.Arch.Fetch.FetchTransport
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.TerminalConfig
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFree
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Translate.Defs.Run
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.Leak
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem simd_lane {W : Footprint} {sX s : State}
    (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} (host : c.regime = .Regime_EL20) (scope : InScope s va acc c) (data : DataLoadAcc acc) (memory : MemPremises s)
    (simd : acc.acctype = .AccessType_ASIMD) (aligned pair : Bool) (quantity : inQuantity16 va 8)
    (orderedAligned : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
          ReadBacked 8 pa {s with mem := applyUpdate c.ee s.mem alt.update}) :
    NormalOrTakenWith (fun u => (∀ q, cfgAt u q = cfgAt s q) ∧ EventsPrefix s u ∧ dataVATraceV2 (eventDelta s u) = [] ∧
        ∃ a ∈ (translate c (memOf s) (accessOf acc aligned) va).alts, u.mem = applyUpdate c.ee s.mem a.update) (AArch64_MemSingle_read__1 va 8 acc aligned pair) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8) := by
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [simd]; rfl
  have width : (8 : Nat) = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16 := by decide
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · refine normalOrTakenWith_of_run (readSingleChunk_run aligned pair scope data memory width
      (fun _ => Or.inl rfl) quantity ?_ orderedAligned)
    intro selected hmem
    rw [singleton, List.mem_singleton] at hmem
    subst selected
    obtain ⟨ordinary, bound, bytes⟩ :=
      backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome
    exact ⟨pa, attrs, ng, gp, outcome, ordinary, bound, fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
  · exact Or.inr (memSingleRead_fault_taken_with_terminal (fun u => (∀ q, cfgAt u q = cfgAt s q) ∧ EventsPrefix s u ∧ dataVATraceV2 (eventDelta s u) = [] ∧
        ∃ a ∈ (translate c (memOf s) (accessOf acc aligned) va).alts, u.mem = applyUpdate c.ee s.mem a.update) s va 8 acc aligned pair
      width quantity memory.lse2 memory.noMTE2
      (abort_terminal_cfg (n := 8) h scope host data.data aligned faults))

public theorem simd_read_trace {W : Footprint} {sX : State} {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (inv : Cycle.Proof.ExecInvW W sX s)
    (host : c.regime = .Regime_EL20) (sep : DescDisjoint s)
    (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (pair : Bool) (eight : va.toNat % 8 = 0)
    (simd : acc.acctype = .AccessType_ASIMD)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va (if pair then 8 else 16) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (firstBacking : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
          ReadBacked 8 pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (secondBacking : ∀ low t,
      ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee 8 low t →
      InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) (BitVec.addInt va 8)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
              ReadBacked 8 pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (one : ∀ (x t : State) (v : BitVec (8 * 8)), Frame s x →
      AArch64_MemSingle_read__1 va 8 acc (IsAligned__1 va (if pair then 8 else 16)) pair x = .ok v t →
      EventsPrefix x t ∧ dataVATraceV2 (eventDelta x t) = [(some va.toNat, 8, false)])
    {z : State} (ab : Mem_read__2 va 16 acc pair false s = .error (.User (.Error_ExceptionTaken ())) z) :
    EventsPrefix s z ∧ (dataVATraceV2 (eventDelta s z) = [] ∨
      dataVATraceV2 (eventDelta s z) = [(some va.toNat, 8, false)]) ∧
      ∀ q b, el0ReadByte? z q = some b → el0ReadByte? s q = some b := by
  obtain ⟨firstQuantity, secondQuantity⟩ := simdHalf_quantities eight
  let aligned := IsAligned__1 va (if pair then 8 else 16)
  have premises {t : State} (regs : t.regs = s.regs) : MemPremises t :=
    ⟨regs ▸ memory.lse2, regs ▸ memory.noMTE2,
      (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
  have nf : (accessOf acc (IsAligned__1 va (if pair then 8 else 16))).fetch = false := by unfold accessOf; rw [simd]; rfl
  let stop := fun z => EventsPrefix s z ∧ (dataVATraceV2 (eventDelta s z) = [] ∨
      dataVATraceV2 (eventDelta s z) = [(some va.toNat, 8, false)]) ∧
      ∀ q b, el0ReadByte? z q = some b → el0ReadByte? s q = some b
  have raw := read2_simdHalves_post (terminal := stop) scope data memory pair eight simd little ordered
    (fun t => EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [(some va.toNat, 8, false)] ∧
      ∃ low, ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee 8 low t) (fun _ => True) ?_ ?_
  case refine_1 =>
    intro t frame
    have translated := inScope_same_regs_mem scope frame.1 frame.2.1
    have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
    have atT := Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 inv
    have runHalf := simd_lane atT host translated data (premises frame.1) simd aligned pair firstQuantity ordered (by
        rw [sameMem]
        intro a ha pa attrs ng gp ok
        obtain ⟨ram, bound, dom⟩ := firstBacking a ha pa attrs ng gp ok
        refine ⟨ram, bound, ?_⟩
        unfold ReadBacked at dom ⊢
        simpa only [frame.2.1] using dom)
    have eq (x : State) : eventDelta s x = eventDelta t x := by unfold eventDelta; rw [frame.2.2.1]
    have st := EventsPrefix.of_eq frame.2.2.1
    rcases runHalf with ⟨v, u, ok, post⟩ | ⟨u, bad, cfg, p, tr, a, ha, mem⟩
    · obtain ⟨p, tr⟩ := one t u v frame ok
      rw [sameMem] at post
      have regs : u.regs = t.regs := by obtain ⟨_, _, _, _, _, _, _, e, _⟩ := post; exact e
      exact .inl ⟨v, u, ok, regs.trans frame.1, st.trans p, by rw [eq, tr], v, ReadPost.before frame post⟩
    · refine .inr ⟨u, bad, st.trans p, .inl (by rw [eq, tr]), ?_⟩
      intro q b seen
      rw [sameMem] at ha
      rw [frame.2.1] at mem
      obtain ⟨_, _, value, old⟩ := fault_update_frame (Cycle.takenInv_refl s) sep scope.cfg nf ha mem
        ((cfg q).trans (cfgAt_regs_only s t q frame.1)) seen
      exact old.trans value
  case refine_2 =>
    intro t regs h
    obtain ⟨p, tr, v, post⟩ := h
    obtain ⟨here, backing⟩ := secondBacking v t post
    have atT := Cycle.Proof.execInvW_readPostNT inv scope.cfg post
    rcases simd_lane atT host here data (premises regs) simd aligned pair secondQuantity ordered backing with
      ⟨w, u, ok, next⟩ | ⟨u, bad, cfg, tu, empty, a, ha, mem⟩
    · obtain ⟨_, _, _, _, _, _, _, r, _⟩ := next
      exact .inl ⟨w, u, ok, r.trans regs, trivial⟩
    · refine .inr ⟨u, bad, p.trans tu, .inr ?_, ?_⟩
      · rw [p.eventDelta_append tu, dataVATraceV2_append, tr, empty, List.append_nil]
      · intro q b seen
        obtain ⟨ti, same⟩ := read_post_frame (Cycle.takenInv_refl s) scope.cfg nf sep post
        have hc := (cfgAt_regs_only s t _ regs).symm.trans here.cfg
        obtain ⟨pa, addr, value, old⟩ := fault_update_frame ti sep hc nf ha mem
          ((cfg q).trans (cfgAt_regs_only s t q regs)) seen
        exact old.trans ((same q pa addr).symm.trans value)
  rcases raw with ⟨_, _, ok, _⟩ | ⟨_, err, final⟩
  · rw [ab] at ok
    cases ok
  · rw [ab] at err
    cases err
    exact final
end IsaWitness.Std.Translate.Proof
