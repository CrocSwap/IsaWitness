/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.Cycle.Proof.S3ReadCross
public import IsaWitness.Std.Cycle.Proof.S3ReadExclSimdStmt
public import IsaWitness.Std.Cycle.Proof.S3ReadExclusive
public import IsaWitness.Std.Cycle.Proof.S3ReadOrdered
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
public import IsaWitness.Std.Cycle.Proof.S3ReadSimd
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFreeStmt
public import IsaWitness.Std.Cycle.Proof.S3StoreOrdered
public import IsaWitness.Std.Cycle.Proof.S3StoreSimd
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.WriteReceipt
public import IsaWitness.Std.Cycle.Proof.S6Exception
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferTerminal
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
public import IsaWitness.Std.UserView.Fetch.Internal.FetchBacking
public import IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Cycle.Proof.S3ReadCross
import all IsaWitness.Std.Cycle.Proof.S3ReadExclSimdStmt
import all IsaWitness.Std.Cycle.Proof.S3ReadExclusive
import all IsaWitness.Std.Cycle.Proof.S3ReadOrdered
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
import all IsaWitness.Std.Cycle.Proof.S3ReadSimd
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeStmt
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicMemoryNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusivePayloadNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedChunk
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Fetch.Internal.Fetch
import all IsaWitness.Std.UserView.Fetch.Internal.FetchEntryLiveness
import all IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import IsaWitness.Std.Cycle.Proof.EntrySyncEnd
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import IsaWitness.Std.Arch.Exception.Internal.DataAbortRecord
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes
import IsaWitness.Std.Arch.Exception.Internal.TranslateFault
import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Model.Run
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import IsaWitness.Std.UserView.Cycle.Internal.CycleEntryEpilogue
import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import IsaWitness.Std.Arch.Fetch.FetchTransport

/-!
# Tag-free read call obligations (decision 12, option A)

AMENDMENT (signed by Doug 2026-12-10): read-side tags. `ReadPost` and `DataReadFrame` now record `s'.tags = s.tags`,
so the tags premises of the S3 read call obligations (`htags`, the per-byte `laneTags`, the per-half `halfTags`) are
no longer needed. This module restates each read obligation without them (suffix `NT`, "no tags premise"); the
proofs are the originals with the tags argument of `execInvW_readPost` replaced by the post's own tags conjunct
(`execInvW_readPostNT`). The originals stay until every consumer has moved to these (boss decision 12, option A).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The tags conjunct of `ReadPost` (decision 12). -/
theorem readPost_tags {s : State} {r : Translate.Result} {ee : Bool} {n : Nat} {v : BitVec (n * 8)} {s' : State}
    (h : Mem.Store.ReadPost s r ee n v s') : s'.tags = s.tags := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ht⟩ := h
  exact ht

/-- **A successful read keeps `ExecInvW`**, tags taken from the read post. -/
theorem execInvW_readPostNT {W : Footprint} {sX u u' : State} (h : ExecInvW W sX u) {va : BitVec 64}
    {c : Translate.Cfg} (hcfg : Translate.cfgAt u va = some c) {acc : Translate.Access} {n : Nat}
    {v : BitVec (n * 8)} (hpost : Mem.Store.ReadPost u (Translate.translate c (Translate.memOf u) acc va) c.ee n v u') :
    ExecInvW W sX u' :=
  execInvW_readPost h hcfg hpost (readPost_tags hpost)

end

end IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

/-- **The crossing byte-by-byte load, as `NormalOrTakenWith`.** -/
private theorem memRead2DataByteCross_memNT {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (data : DataLoadAcc acc)
    (memory : MemPremises s) (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ inQuantity16 va n)
    (backing : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc pair false) s
      (fun _ t => t.regs = s.regs ∧ Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem) := by
  have raw := memRead2_byteCross_of_guard_state (terminal := Cycle.Proof.ReadAbortDone W sX) scope data memory
    (fun t frame => unalignedFaultsL_run scope data notOrdered memory frame.1) width pair misaligned crosses noHalves
    (fun t => Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem) ⟨h, fun _ _ => rfl, fun _ => id⟩
    (fun a b fr st => ⟨Cycle.Proof.execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 st.1, by rw [fr.2.1]; exact st.2⟩)
    (fun k a st => ⟨Cycle.Proof.execInvW_same (s := a) (t := bumpState k a) rfl rfl rfl st.1, st.2⟩) ?_
  case refine_1 =>
    intro i hi flag t regs ⟨hT, stable⟩
    have current := inScope_transport (scopes i hi) regs (stable.1 i hi) stable.2
    have currentMem : MemPremises t :=
      ⟨by rw [regs]; exact memory.lse2, by rw [regs]; exact memory.noMTE2,
        (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
    rcases readChunk_mem hW ha64 current data flag currentMem (fun on => by rw [notOrdered] at on; cases on)
      (backing i hi flag t regs stable) hT with ⟨value, after, completed, post⟩ | fault
    · have hF : Cycle.Proof.ExecInvW W sX after :=
        Cycle.Proof.execInvW_readPostNT hT current.cfg post
      obtain ⟨sameRegs, sameReads, preserves⟩ := readDataPost_scopeFrame data.data post
      refine Or.inl ⟨value, after, completed, sameRegs.trans regs, hF, ?_, ?_⟩
      · intro j hj
        exact (sameReads _ _).trans (stable.1 j hj)
      · intro address present
        exact preserves address (stable.2 address present)
    · exact Or.inr fault
  exact raw

/-- The quantity-crossing ordered read under `SCTLR.nAA = 1`: byte by byte, each byte an ordered chunk. -/
private theorem ordRead_cross_memNT {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (gpr : acc.acctype = .AccessType_GPR) (data : DataLoadAcc acc)
    (memory : MemPremises s) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (misaligned : IsAligned__1 va (n : Int) = false) (crosses : ¬ inQuantity16 va n)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc false false) s
      (fun _ t => t.regs = s.regs ∧ Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem) := by
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by rw [gpr]; rfl
  have raw := memRead2_byteCross_of_guard_state (terminal := Cycle.Proof.ReadAbortDone W sX) scope data memory
    guard width false (by simpa only [Bool.false_eq_true, ite_false] using misaligned) crosses noHalves
    (fun t => Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem) ⟨h, fun _ _ => rfl, fun _ => id⟩
    (fun a b fr st => ⟨Cycle.Proof.execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 st.1, by rw [fr.2.1]; exact st.2⟩)
    (fun k a st => ⟨Cycle.Proof.execInvW_same (s := a) (t := bumpState k a) rfl rfl rfl st.1, st.2⟩) ?_
  case refine_1 =>
    intro i hi flag t regs ⟨hT, stable⟩
    have current := inScope_transport (scopes i hi) regs (stable.1 i hi) stable.2
    have currentMem : MemPremises t :=
      ⟨by rw [regs]; exact memory.lse2, by rw [regs]; exact memory.noMTE2,
        (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
    have quantity : inQuantity16 (va + BitVec.ofNat 64 i) 1 :=
      inQuantity16_of_aligned (.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)
    rcases ordReadChunk_mem hW ha64 hT current data currentMem flag quantity (.inl rfl) ordered
      (backing i hi flag t regs stable) with ⟨value, after, completed, post⟩ | ⟨after, fault, ended⟩
    · have hrun : AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc flag t = .ok value after := by
        unfold AArch64_MemSingle_read
        simp only [Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
      have hF : Cycle.Proof.ExecInvW W sX after :=
        Cycle.Proof.execInvW_readPostNT hT current.cfg post
      obtain ⟨sameRegs, sameReads, preserves⟩ := readDataPost_scopeFrame data.data post
      refine Or.inl ⟨value, after, hrun, sameRegs.trans regs, hF, ?_, ?_⟩
      · intro j hj
        exact (sameReads _ _).trans (stable.1 j hj)
      · intro address present
        exact preserves address (stable.2 address present)
    · exact Or.inr ⟨after, by unfold AArch64_MemSingle_read; simp only [Functor.map, EStateM.map, fault], ended⟩
  exact raw

/-- **The two-half AdvSIMD read, as `NormalOrTakenWith`**, ending in `ExecInvW W sX` up to a frame. -/
private theorem memRead2SimdHalves_memNT {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (data : DataLoadAcc acc) (memory : MemPremises s)
    (pair : Bool) (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (orderedAligned : (acc.acqsc || acc.acqpc || acc.relsc) = true →
      IsAligned__1 va (if pair then 8 else 16) = true)
    (firstBacking : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
          ReadBacked 8 pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (secondBacking : ∀ low t,
      ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee 8 low t →
      InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
          (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
              ReadBacked 8 pa {t with mem := applyUpdate c.ee t.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va 16 acc pair false) s
      (fun _ t => Cycle.Proof.ExecInvW W sX t) := by
  let aligned := IsAligned__1 va (if pair then 8 else 16)
  obtain ⟨firstQuantity, secondQuantity⟩ := simdHalf_quantities eightAligned
  have raw := read2_simdHalves_post (terminal := Cycle.Proof.ReadAbortDone W sX) scope data memory pair
    eightAligned simd little orderedAligned
    (fun t => Cycle.Proof.ExecInvW W sX t ∧
      ∃ low, ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 low t)
    (fun t => Cycle.Proof.ExecInvW W sX t)
    (by
      intro t frame
      have here := inScope_same_regs_mem scope frame.1 frame.2.1
      have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
      have hT : Cycle.Proof.ExecInvW W sX t :=
        Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 h
      rcases simdHalfRead_mem hW ha64 hT here data (simdHalf_memPremises scope memory frame.1)
        simd aligned pair firstQuantity orderedAligned
        (by rw [sameMem]; intro alt member pa attrs ng gp outcome
            obtain ⟨ordinary, wrap, bytes⟩ := firstBacking alt member pa attrs ng gp outcome
            exact ⟨ordinary, wrap, by unfold ReadBacked at bytes ⊢; simpa only [frame.2.1] using bytes⟩) with
        ⟨val, u, completed, post⟩ | fault
      · have hU : Cycle.Proof.ExecInvW W sX u :=
          Cycle.Proof.execInvW_readPostNT hT here.cfg post
        rw [sameMem] at post
        have same : u.regs = t.regs := by obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post; exact regs
        exact Or.inl ⟨val, u, completed, same.trans frame.1, hU, val, ReadPost.before frame post⟩
      · exact Or.inr fault)
    (by
      intro t regs ⟨hT, low, post⟩
      have post1 := post
      obtain ⟨here, backing⟩ := secondBacking low t post
      rcases simdHalfRead_mem hW ha64 hT here data (simdHalf_memPremises scope memory regs)
        simd aligned pair secondQuantity orderedAligned backing with ⟨val, u, completed, post2⟩ | fault
      · have same : u.regs = t.regs := by obtain ⟨_, _, _, _, _, _, _, r, _⟩ := post2; exact r
        exact Or.inl ⟨val, u, completed, same.trans regs,
          Cycle.Proof.execInvW_readPostNT hT here.cfg post2⟩
      · exact Or.inr fault)
  rcases raw with ⟨val, t, completed, mid, hMid, frame⟩ | fault
  · exact Or.inl ⟨val, t, completed, Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 hMid⟩
  · exact Or.inr fault

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode
set_option autoImplicit false

public section

/-- **The read call obligation.** At a call state `u` (`ExecInvW W sX u`), a single-quantity data load
(`Mem_read`) with backed, non-MMIO success alternatives either completes keeping `ExecInvW W sX`, or takes a data
abort into `ReadAbortDone W sX`. Tags come from `ReadPost` (decision 12). -/
theorem memRead_runOK2NT {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : Translate.InScope u va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (dataAcc : Mem.Store.DataLoadAcc acc)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (quantity : Mem.Store.inQuantity16 va n) (memory : Mem.Store.MemPremises u)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (backed : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ∀ i < n, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va n acc u) := by
  have data : (Translate.accessOf acc (IsAligned__1 va n)).fetch = false := by
    unfold Translate.accessOf
    rcases dataAcc.data with kind | kind <;> rw [kind] <;> rfl
  rcases Translate.Proof.dataTranslation_cases c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va
    data with ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have readyChunks : ∀ selected ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((Translate.applyUpdate c.ee u.mem selected.update).get? (pa + i)).isSome := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    obtain ⟨value, final, completed, post⟩ :=
      Mem.Store.memRead2_quantitySingle_run false scope dataAcc memory width quantity noHalves little
        (by intro ordered; rw [notOrdered] at ordered; cases ordered) readyChunks
    have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
      rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hrun : Mem_read va n acc u = .ok value final := by
      unfold Mem_read
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
    rw [hrun]
    exact (runOK2_ok _ _).2 (execInvW_readPostNT h scope.cfg post)
  · obtain ⟨tE, hrun, hdone⟩ := memRead_fault_entry hW ha64 h scope noHalves width dataAcc notOrdered quantity
      memory faults
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide, by rw [if_pos (by decide)]; exact hdone⟩

/-- **The pair-capable read call obligation.** At a call state `u` (`ExecInvW W sX u`), a single-quantity data load
`Mem_read__1 va n acc pair` (`readP`; `pair` halves the alignment size) either completes keeping `ExecInvW W sX`, or
takes a data abort into `ReadAbortDone W sX`. Tags come from `ReadPost` (decision 12). -/
theorem memReadP_runOK2NT {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg} (pair : Bool)
    (scope : Translate.InScope u va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pairWidth : pair = true → n = 8 ∨ n = 16)
    (dataAcc : Mem.Store.DataLoadAcc acc)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (quantity : Mem.Store.inQuantity16 va n) (memory : Mem.Store.MemPremises u)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (backed : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (Mem.Store.isAligned va (if pair then n / 2 else n))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ∀ i < n, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va n acc pair u) := by
  let aligned := Mem.Store.isAligned va (if pair then n / 2 else n)
  have hAl : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = aligned :=
    Mem.Store.readAlignment width pairWidth rfl
  have ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true := by
    intro o; rw [notOrdered] at o; cases o
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  have data : (Translate.accessOf acc aligned).fetch = false := by
    unfold Translate.accessOf
    rcases dataAcc.data with kind | kind <;> rw [kind] <;> rfl
  rcases Translate.Proof.dataTranslation_cases c (Translate.memOf u) (Translate.accessOf acc aligned) va data with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have hall : ∀ selected ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc aligned) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((Translate.applyUpdate c.ee u.mem selected.update).get? (pa + i)).isSome := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    obtain ⟨value, final, completed, post⟩ :=
      Mem.Store.memRead2_quantity_run (hi := false) (pair := pair) (aligned := aligned) scope dataAcc memory width
        pairWidth quantity rfl noHalves little hall ordered
    have hrun : Mem_read__1 va n acc pair u = .ok (Sail.BitVec.castWidth value) final := by
      unfold Mem_read__1
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, completed, bind, EStateM.bind, pure, EStateM.pure]
    rw [hrun]
    exact (runOK2_ok _ _).2 (execInvW_readPostNT h scope.cfg post)
  · have hdk : (acc.acctype == .AccessType_IFETCH) = false := by
      rcases dataAcc.data with k | k <;> rw [k] <;> rfl
    obtain ⟨tE, hrun2, hdone⟩ := Translate.Proof.memRead2_data_quantity_fault_taken_with_terminal
      (terminal := ReadAbortDone W sX) memory width noHalves pair
      (fun t fr => by rw [hAl]; exact Mem.Store.readAlignGate scope dataAcc memory fr.1 ordered) quantity
      (fun st fr => by
        rw [hAl]
        exact Translate.Proof.translateData_fault_taken_mem scope dataAcc.data aligned faults
          (readAbort_entry hW ha64 h aligned scope hdk) st fr)
    have hrun : Mem_read__1 va n acc pair u = .error (.User (.Error_ExceptionTaken ())) tE := by
      unfold Mem_read__1
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, hrun2, bind, EStateM.bind, pure, EStateM.pure]
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide, by rw [if_pos (by decide)]; exact hdone⟩

/-- **The read call obligation, ordered accesses allowed.** As `memRead_runOK2NT`, with `notOrdered` replaced by
`orderedAligned`: an acquire/release access is aligned. -/
theorem memRead_ordered_runOK2NT {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : Translate.InScope u va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (dataAcc : Mem.Store.DataLoadAcc acc)
    (orderedAligned : (acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va n = true)
    (quantity : Mem.Store.inQuantity16 va n) (memory : Mem.Store.MemPremises u)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (backed : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ∀ i < n, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va n acc u) := by
  have data : (Translate.accessOf acc (IsAligned__1 va n)).fetch = false := by
    unfold Translate.accessOf
    rcases dataAcc.data with kind | kind <;> rw [kind] <;> rfl
  rcases Translate.Proof.dataTranslation_cases c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va
    data with ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have readyChunks : ∀ selected ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((Translate.applyUpdate c.ee u.mem selected.update).get? (pa + i)).isSome := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    obtain ⟨value, final, completed, post⟩ :=
      Mem.Store.memRead2_quantitySingle_run false scope dataAcc memory width quantity noHalves little
        orderedAligned readyChunks
    have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
      rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hrun : Mem_read va n acc u = .ok value final := by
      unfold Mem_read
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
    rw [hrun]
    exact (runOK2_ok _ _).2 (execInvW_readPostNT h scope.cfg post)
  · obtain ⟨tE, hrun, hdone⟩ := memRead_fault_entry_ord hW ha64 h scope noHalves width dataAcc orderedAligned
      quantity memory faults
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide, by rw [if_pos (by decide)]; exact hdone⟩

/-- **The pair-capable read call obligation, ordered accesses allowed.** As `memReadP_runOK2NT`, with `notOrdered`
replaced by `orderedAligned` (at the model's alignment size: half the width for a pair). -/
theorem memReadP_ordered_runOK2NT {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg} (pair : Bool)
    (scope : Translate.InScope u va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pairWidth : pair = true → n = 8 ∨ n = 16)
    (dataAcc : Mem.Store.DataLoadAcc acc)
    (orderedAligned : (acc.acqsc || acc.acqpc || acc.relsc) = true →
      Mem.Store.isAligned va (if pair then n / 2 else n) = true)
    (quantity : Mem.Store.inQuantity16 va n) (memory : Mem.Store.MemPremises u)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (backed : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (Mem.Store.isAligned va (if pair then n / 2 else n))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ∀ i < n, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va n acc pair u) := by
  let aligned := Mem.Store.isAligned va (if pair then n / 2 else n)
  have hAl : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = aligned :=
    Mem.Store.readAlignment width pairWidth rfl
  have ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true := orderedAligned
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  have data : (Translate.accessOf acc aligned).fetch = false := by
    unfold Translate.accessOf
    rcases dataAcc.data with kind | kind <;> rw [kind] <;> rfl
  rcases Translate.Proof.dataTranslation_cases c (Translate.memOf u) (Translate.accessOf acc aligned) va data with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have hall : ∀ selected ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc aligned) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((Translate.applyUpdate c.ee u.mem selected.update).get? (pa + i)).isSome := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    obtain ⟨value, final, completed, post⟩ :=
      Mem.Store.memRead2_quantity_run (hi := false) (pair := pair) (aligned := aligned) scope dataAcc memory width
        pairWidth quantity rfl noHalves little hall ordered
    have hrun : Mem_read__1 va n acc pair u = .ok (Sail.BitVec.castWidth value) final := by
      unfold Mem_read__1
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, completed, bind, EStateM.bind, pure, EStateM.pure]
    rw [hrun]
    exact (runOK2_ok _ _).2 (execInvW_readPostNT h scope.cfg post)
  · have hdk : (acc.acctype == .AccessType_IFETCH) = false := by
      rcases dataAcc.data with k | k <;> rw [k] <;> rfl
    obtain ⟨tE, hrun2, hdone⟩ := Translate.Proof.memRead2_data_quantity_fault_taken_with_terminal
      (terminal := ReadAbortDone W sX) memory width noHalves pair
      (fun t fr => by rw [hAl]; exact Mem.Store.readAlignGate scope dataAcc memory fr.1 ordered) quantity
      (fun st fr => by
        rw [hAl]
        exact Translate.Proof.translateData_fault_taken_mem scope dataAcc.data aligned faults
          (readAbort_entry hW ha64 h aligned scope hdk) st fr)
    have hrun : Mem_read__1 va n acc pair u = .error (.User (.Error_ExceptionTaken ())) tE := by
      unfold Mem_read__1
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, hrun2, bind, EStateM.bind, pure, EStateM.pure]
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide, by rw [if_pos (by decide)]; exact hdone⟩

/-- **The 16-byte AdvSIMD two-half read call obligation, pair-capable form** (`Mem_read__1 va 16 acc pair`: LDP/LDNP
Q). At a call state `u` (`ExecInvW W sX u`), a 16-byte AdvSIMD read at an 8-byte boundary either completes keeping
`ExecInvW W sX` or takes a data abort into `ReadAbortDone W sX`. -/
theorem memReadPSimdHalves_runOK2NT {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (data : Mem.Store.DataLoadAcc acc) (simd : acc.acctype = .AccessType_ASIMD) (memory : Mem.Store.MemPremises u)
    (pair : Bool) (eightAligned : va.toNat % 8 = 0)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (orderedAligned : (acc.acqsc || acc.acqpc || acc.relsc) = true →
      IsAligned__1 va (if pair then 8 else 16) = true)
    (firstBacking : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
          ReadBacked 8 pa {u with mem := Translate.applyUpdate c.ee u.mem alt.update})
    (secondBacking : ∀ low t,
      Mem.Store.ReadPost u (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee 8 low t →
      Translate.InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (Translate.translate c (Translate.memOf t)
          (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) (BitVec.addInt va 8)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
              ReadBacked 8 pa {t with mem := Translate.applyUpdate c.ee t.mem alt.update}) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va 16 acc pair u) := by
  have sizeOK : ((16 : Nat) == 1 || (16 : Nat) == 2 || (16 : Nat) == 4 || (16 : Nat) == 8 || (16 : Nat) == 16) = true :=
    rfl
  rcases Translate.Proof.memRead2SimdHalves_memNT hW ha64 h scope data memory pair eightAligned simd little
    orderedAligned firstBacking secondBacking with ⟨value, final, completed, hfin⟩ | ⟨tE, taken, hdone⟩
  · have hrun : Mem_read__1 va 16 acc pair u = .ok (Sail.BitVec.castWidth value) final := by
      unfold Mem_read__1
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, completed, bind, EStateM.bind, pure, EStateM.pure]
    rw [hrun]
    exact (runOK2_ok _ _).2 hfin
  · have hrun : Mem_read__1 va 16 acc pair u = .error (.User (.Error_ExceptionTaken ())) tE := by
      unfold Mem_read__1
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, taken, bind, EStateM.bind, pure, EStateM.pure]
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

/-- **The 16-byte AdvSIMD two-half read call obligation, single form** (`Mem_read va 16 acc`: LDR/LDUR/LDAPUR Q). -/
theorem memReadSimdHalves_runOK2NT {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (data : Mem.Store.DataLoadAcc acc) (simd : acc.acctype = .AccessType_ASIMD) (memory : Mem.Store.MemPremises u)
    (eightAligned : va.toNat % 8 = 0)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (orderedAligned : (acc.acqsc || acc.acqpc || acc.relsc) = true →
      IsAligned__1 va (if false then 8 else 16) = true)
    (firstBacking : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (IsAligned__1 va (if false then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
          ReadBacked 8 pa {u with mem := Translate.applyUpdate c.ee u.mem alt.update})
    (secondBacking : ∀ low t,
      Mem.Store.ReadPost u (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va (if false then 8 else 16))) va) c.ee 8 low t →
      Translate.InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (Translate.translate c (Translate.memOf t)
          (Translate.accessOf acc (IsAligned__1 va (if false then 8 else 16))) (BitVec.addInt va 8)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
              ReadBacked 8 pa {t with mem := Translate.applyUpdate c.ee t.mem alt.update}) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va 16 acc u) := by
  have sizeOK : ((16 : Nat) == 1 || (16 : Nat) == 2 || (16 : Nat) == 4 || (16 : Nat) == 8 || (16 : Nat) == 16) = true :=
    rfl
  rcases Translate.Proof.memRead2SimdHalves_memNT hW ha64 h scope data memory false eightAligned simd little
    orderedAligned firstBacking secondBacking with ⟨value, final, completed, hfin⟩ | ⟨tE, taken, hdone⟩
  · have hrun : Mem_read va 16 acc u = .ok (Sail.BitVec.castWidth value) final := by
      simp only [Mem_read, sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, completed]
    rw [hrun]
    exact (runOK2_ok _ _).2 hfin
  · have hrun : Mem_read va 16 acc u = .error (.User (.Error_ExceptionTaken ())) tE := by
      simp only [Mem_read, sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, taken]
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

/-- **The exclusive read call obligation.** At a call state `u` (`ExecInvW W sX u`), an exclusive GPR read
(`Mem_read va n acc`, `acc.exclusive = true`) either completes keeping `ExecInvW W sX` or takes a data abort
(translation fault, or alignment abort outside one 16-byte quantity) into `ReadAbortDone W sX`. -/
theorem memRead_exclusive_runOK2NT {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (gpr : acc.acctype = .AccessType_GPR)
    (exclusive : acc.exclusive = true) (noRcw : acc.rcw = false) (memory : Mem.Store.MemPremises u)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (backed : Mem.Store.inQuantity16 va n →
      ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
            ReadBacked n pa {u with mem := Translate.applyUpdate c.ee u.mem alt.update}) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va n acc u) := by
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hread : Mem_read va n acc u = (Sail.BitVec.castWidth <$> Mem_read__2 va n acc false false) u := by
    simp only [Mem_read, sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind]
  have guard t (frame : Translate.Proof.Frame u t) := Mem.Store.Atomic.exclusiveAtomicAlignment_run (va := va) (n := n)
    scope.execEL0 scope.noA32 scope.aa64el0 memory gpr noRcw scope.plain.2.2.2.1
    (by rw [exclusive]; rfl) (by omega) frame
  by_cases qty : Mem.Store.inQuantity16 va n
  · have good t (frame : Translate.Proof.Frame u t) := by
      simpa only [Translate.Proof.exclusiveAlignmentDecision width, (Translate.Proof.inQuantity16Flag_iff va n).2 qty,
        Bool.not_true, Bool.and_false] using guard t frame
    rcases Translate.Proof.exclRead_quantity_mem hW ha64 h scope gpr exclusive memory width qty little good
        (backed qty) with ⟨v, t, run2, w, post⟩ | ⟨tE, taken, hdone⟩
    · have hrun : Mem_read va n acc u = .ok v t := by
        rw [hread]; simp only [Functor.map, EStateM.map, run2, Sail.BitVec.castWidth_eq]
      rw [hrun]
      exact (runOK2_ok _ _).2 (execInvW_readPostNT h scope.cfg post)
    · have hrun : Mem_read va n acc u = .error (.User (.Error_ExceptionTaken ())) tE := by
        rw [hread]; simp only [Functor.map, EStateM.map, taken]
      rw [hrun]
      exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
        by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩
  · have flag : Translate.Proof.inQuantity16Flag va n = false := Bool.eq_false_iff.mpr fun yes =>
      qty ((Translate.Proof.inQuantity16Flag_iff va n).1 yes)
    obtain ⟨tE, taken, hdone⟩ := Translate.Proof.ordMemRead2_alignmentFault_mem (va := va) (n := n) hW ha64 false false
      (fun t frame => by simpa only [Bool.false_eq_true, ite_false, Translate.Proof.exclusiveAlignmentDecision width,
        flag, (Translate.Proof.orderedCross_width width qty).2, Bool.not_false, Bool.true_and] using guard t frame)
      scope.plain.2.2.2.1 notIfetch h
    have hrun : Mem_read va n acc u = .error (.User (.Error_ExceptionTaken ())) tE := by
      rw [hread]; simp only [Functor.map, EStateM.map, taken]
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

/-- Statement E without the tags premise, discharged. -/
theorem exclReadObligationNT : ExclReadObligationNT := by
  intro W sX u va n acc c ⟨hW, ha, hI, hs, hg, hx, hr, hm, hl, hw, hb⟩
  exact memRead_exclusive_runOK2NT hW ha hI hs hg hx hr hm hl hw hb

/-- Statement S (pair-capable form) without the tags premises, discharged. -/
theorem simdHalvesReadPObligationNT : SimdHalvesReadPObligationNT := by
  intro W sX u va acc c pair ⟨hW, ha, hI, hs, hd, hv, hm, h8, hl, ho, hf, hsb⟩
  exact memReadPSimdHalves_runOK2NT hW ha hI hs hd hv hm pair h8 hl ho hf hsb

/-- Statement S (single form) without the tags premises, discharged. -/
theorem simdHalvesReadObligationNT : SimdHalvesReadObligationNT := by
  intro W sX u va acc c ⟨hW, ha, hI, hs, hd, hv, hm, h8, hl, ho, hf, hsb⟩
  exact memReadSimdHalves_runOK2NT hW ha hI hs hd hv hm h8 hl ho hf hsb

end


end IsaWitness.Std.Cycle.Proof
