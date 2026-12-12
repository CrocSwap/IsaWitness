/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.ReadFrame
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.ReadChunk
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

public theorem split_read_trace {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (inv : Cycle.Proof.ExecInvW W sX s)
    (host : c.regime = .Regime_EL20) (sep : DescDisjoint s)
    (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (width : n = 8 ∨ n = 16)
    (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (gpr : acc.acctype = .AccessType_GPR)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (firstBacking : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56 ∧
          ReadBacked (readHalf n) pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (secondBacking : ∀ low t,
      ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t →
      InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56 ∧
              ReadBacked (readHalf n) pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (one : ∀ (x t : State) (v : BitVec (readHalf n * 8)), Frame s x →
      AArch64_MemSingle_read__1 va (readHalf n) acc true false x = .ok v t →
      EventsPrefix x t ∧ dataVATraceV2 (eventDelta x t) = [(some va.toNat, readHalf n, false)])
    {z : State} (ab : Mem_read__2 va n acc true false s = .error (.User (.Error_ExceptionTaken ())) z) :
    EventsPrefix s z ∧ (dataVATraceV2 (eventDelta s z) = [] ∨
      dataVATraceV2 (eventDelta s z) = [(some va.toNat, readHalf n, false)]) ∧
      ∀ q b, el0ReadByte? z q = some b → el0ReadByte? s q = some b := by
  have halfWidth : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨ readHalf n = 16 := by
    rw [readHalf_eq]; omega
  have halfAligned : isAligned va (readHalf n) = true := by rwa [readHalf_eq]
  have firstQuantity := inQuantity16_of_aligned halfWidth halfAligned
  have secondQuantity := readSecond_quantity (va := va) width aligned
  have premises {t : State} (regs : t.regs = s.regs) : MemPremises t :=
    ⟨regs ▸ memory.lse2, regs ▸ memory.noMTE2,
      (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
  have nf : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  let stop := fun z => EventsPrefix s z ∧ (dataVATraceV2 (eventDelta s z) = [] ∨
      dataVATraceV2 (eventDelta s z) = [(some va.toNat, readHalf n, false)]) ∧
      ∀ q b, el0ReadByte? z q = some b → el0ReadByte? s q = some b
  have raw := read2_alignedPairCross_with_terminal (terminal := stop) scope data memory width aligned crosses gpr little
    (fun t => EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [(some va.toNat, readHalf n, false)] ∧
      ∃ low, ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t) ?_ ?_
  case refine_1 =>
    intro t frame
    have translated := inScope_same_regs_mem scope frame.1 frame.2.1
    have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
    have atT := Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 inv
    have runHalf := read_chunk atT translated host halfWidth data firstQuantity
      (premises frame.1) (by
        rw [sameMem]
        intro a ha pa attrs ng gp ok
        obtain ⟨ram, bound, dom⟩ := firstBacking a ha pa attrs ng gp ok
        refine ⟨ram, bound, ?_⟩
        unfold ReadBacked at dom ⊢
        simpa only [frame.2.1] using dom)
    have eq (x : State) : eventDelta s x = eventDelta t x := by unfold eventDelta; rw [frame.2.2.1]
    have st := EventsPrefix.of_eq frame.2.2.1
    rcases runHalf with ⟨v, u, ok, single, post⟩ | ⟨u, bad, cfg, p, tr, a, ha, mem⟩
    · obtain ⟨p, tr⟩ := one t u v frame single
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
    rcases read_chunk atT here host halfWidth data secondQuantity (premises regs) backing with
      ⟨w, u, ok, _, next⟩ | ⟨u, bad, cfg, tu, empty, a, ha, mem⟩
    · obtain ⟨_, _, _, _, _, _, _, r, _⟩ := next
      exact .inl ⟨w, u, ok, r.trans regs⟩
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
