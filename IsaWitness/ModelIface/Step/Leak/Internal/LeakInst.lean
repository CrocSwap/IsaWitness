/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.ModelIface.Step.Leak.Defs.LeakVocab
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.ModelIface.Step.Leak.Defs.LeakFacts
public import IsaWitness.ModelIface.Step.Leak.Internal.LeakFetchND

/-! The `LeakFacts.Facts` instance (D809/D827). The 9 FetchND fields are proved in `LeakFetchND`
(v10 ports). The other 8 are named OPEN fields of `OpenFacts` (D664, D840): the 3 Fault fields,
`pcAlignmentFault_noOk` (needs the v10 `ev_head` closure tactic), and 4 translate/fault-fetch fields
that need the v10 Leak walk analysis (`translateAddress_walkEventV3`, being ported in Step). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Kit.Closure.WKeep
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Leak IsaWitness.Std.Leak.FetchND IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Translate.Proof
set_option autoImplicit false
namespace IsaWitness.Std.UserView

/-- OPEN (D664): the `LeakFacts.Facts` fields not yet proved, stated verbatim. -/
class _root_.IsaWitness.ModelIface.Step.LeakFacts.OpenFacts : Prop where
  byte_store_frame : ∀ {sX s z : State} {W : Footprint} {c : Cfg} {va : BitVec 64}
    {acc : AccessDescriptor} {n : Nat} (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (v : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
        = false)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (sep : DescDisjoint s) (low : va.toNat + n ≤ 2^55)
    (inj : El0PAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n))
    (R : State → Prop) (init : R s)
    (same : ∀ t u : State, u.regs = t.regs → u.mem = t.mem → u.events = t.events → R t → R u)
    (one : ∀ (x : BitVec 64) (flag : Bool) (val : BitVec 8) (t u : State), R t →
      AArch64_MemSingle_set__1 x 1 acc flag false val t = .ok () u →
      R u ∧ EventsPrefix t u ∧ dataVATraceV2 (eventDelta t u) = [(some x.toNat, 1, true)])
    (ab : Mem_set__2 va n acc pair false v s = .error (.User (.Error_ExceptionTaken ())) z),
    EventsPrefix s z ∧ ∃ k < n, (∀ b, b ∈ runBytes s z ↔ b ∈ accBytes [(true, va, k)]) ∧
      ∀ q : BitVec 64, q.toNat < 2^55 → ∀ b, el0ReadByte? z q = some b →
        if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + k then
          v.extractLsb' (8 * (q.toNat - va.toNat)) 8 = b else el0ReadByte? s q = some b
  store_quantity_abortV3 : ∀ {W : Footprint} {sX s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (hW : WriteFpOK W) (a64 : sX.regs.PSTATE.nRW = 0#1)
    (inv : ExecInvW W sX s) (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (store : StoreAcc acc) (memory : MemPremises s)
    (whole : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false) (v : BitVec (n * 8))
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ k l, alt.outcome = .fault k l),
    ∃ t, (Mem.Call.write va n acc v).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ∃ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        t.mem = applyUpdate c.ee s.mem alt.update
  memSet2_byteCross_indexed : ∀ {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
      {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c) (dataEndian : BigEndian acc.acctype = BigEndian
        .AccessType_GPR)
    (memory : MemPremises s)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t
      (fun b u => b = false ∧ Frame t u))
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (v :
        BitVec (n * 8))
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (unaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) =
        false) (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (Stable : Nat → State → Prop) (initial : Stable 0 s)
    (stableFrame : ∀ a b i, Frame a b → Stable i a → Stable i b)
    (stableBump : ∀ (k : Nat) a i, Stable i a → Stable i (bumpState k a))
    (lane : ∀ i < n, ∀ (aligned : Bool) (value : BitVec 8) (t : State), t.regs = s.regs →
      Stable i t → value.extractLsb' 0 8 = v.extractLsb' (8 * i) 8 →
      NormalOrTakenWith terminal (AArch64_MemSingle_set (va + BitVec.ofNat 64 i) 1 acc aligned
          value) t
        (fun _ u => u.regs = s.regs ∧ Stable (i+1) u)),
    NormalOrTakenWith terminal (Mem_set__2 va n acc pair false v) s (fun _ t =>
        t.regs = s.regs ∧ Stable (1+(n-1)) t)
  pcAlignmentFault_noOk : NoOk (AArch64_PCAlignmentFault ())
  translate_noData_cutV2 : ∀ {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (regs : t.regs =
      Register.__InstructionStep.set false (Register.BTypeCompatible.set false s.regs)) (mem : t.mem
          = s.mem)
    (hreg : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1),
    ∃ d u, AArch64_TranslateAddress va acc true 4 t = .ok d u ∧
      ∃ δ, u.events.toList = t.events.toList ++ δ ∧ dataVATraceV2 δ = []
  fetch_fault_noData : ∀ (s : State) (scope : FetchScope s) (c : Cfg)
    (config : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (hreg : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1),
    ∃ δ, (resultState ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s)).events.toList
        =
      s.events.toList ++ δ ∧ dataVATraceV2 δ = []
  translateAddress_noData : ∀ {st : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (size : Int) (scope : InScope st va acc c)
    (hreg : runVal (TranslationRegime EL0) st = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get st.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get st.regs) = 0#1),
    ∃ d u, AArch64_TranslateAddress va acc true size st = .ok d u ∧
      ∃ δ, u.events.toList = st.events.toList ++ δ ∧ dataVATraceV3 δ = []
  translate_noData_cutV3 : ∀ {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (regs : t.regs =
      Register.__InstructionStep.set false (Register.BTypeCompatible.set false s.regs)) (mem : t.mem
          = s.mem)
    (hreg : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1),
    ∃ d u, AArch64_TranslateAddress va acc true 4 t = .ok d u ∧
      ∃ δ, u.events.toList = t.events.toList ++ δ ∧ dataVATraceV3 δ = []

variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.Step.LeakFacts.OpenFacts]

instance : IsaWitness.ModelIface.Step.LeakFacts.Facts where
  byte_store_frame := IsaWitness.ModelIface.Step.LeakFacts.OpenFacts.byte_store_frame
  store_quantity_abortV3 := IsaWitness.ModelIface.Step.LeakFacts.OpenFacts.store_quantity_abortV3
  memSet2_byteCross_indexed :=
      IsaWitness.ModelIface.Step.LeakFacts.OpenFacts.memSet2_byteCross_indexed
  pcAlignmentFault_noOk := IsaWitness.ModelIface.Step.LeakFacts.OpenFacts.pcAlignmentFault_noOk
  translate_noData_cutV2 := IsaWitness.ModelIface.Step.LeakFacts.OpenFacts.translate_noData_cutV2
  fetch_fault_noData := IsaWitness.ModelIface.Step.LeakFacts.OpenFacts.fetch_fault_noData
  physMemReadNV2 := IsaWitness.Std.Leak.LeakInst.V2.physMemReadN
  ifetch_kind_nonExplicitV2 := IsaWitness.Std.Leak.LeakInst.ifetch_kind_nonExplicitV2
  fetchMemory_evV2 := IsaWitness.Std.Leak.LeakInst.V2.fetchMemory_ev
  fetchInstr_evV2 := IsaWitness.Std.Leak.LeakInst.V2.fetchInstr_ev
  translateAddress_noData := IsaWitness.ModelIface.Step.LeakFacts.OpenFacts.translateAddress_noData
  translate_noData_cutV3 := IsaWitness.ModelIface.Step.LeakFacts.OpenFacts.translate_noData_cutV3
  memReadN := IsaWitness.Std.Leak.LeakInst.V3.memReadN
  physMemReadNV3 := IsaWitness.Std.Leak.LeakInst.V3.physMemReadN
  ifetch_kind_nonExplicitV3 := IsaWitness.Std.Leak.LeakInst.ifetch_kind_nonExplicitV3
  fetchMemory_evV3 := IsaWitness.Std.Leak.LeakInst.V3.fetchMemory_ev
  fetchInstr_evV3 := IsaWitness.Std.Leak.LeakInst.V3.fetchInstr_ev

end IsaWitness.Std.UserView

end
