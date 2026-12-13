/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Defs.LeakVocab
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.Cycle.Interface.Vocab

@[expose] public section
/-! # IsaWitness.ModelIface.Step.Leak.Defs.LeakFacts

[F], NEW (SPRINT-90, D809/D698, cycle-design): the 17 model-stepping lemmas of the v10 Leak modules
split by D696 (Fault.ByteStore, Fault.QuantityV3, Fault.StoreLoop, FetchND.Fetch, FetchND.MappedV3),
statements
verbatim; the V2 and V3 copies of a lemma carry a V2/V3 suffix; the V3 copies use the V3
`NoData`/`EvOK`
(`FetchND.V3`, over `dataVATraceV3`) as in v10 MappedV3. `cutRegs s` is
inlined (D821). Cycle consumes the class; Step
supplies the instance. -/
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
namespace IsaWitness.Std.UserView
set_option autoImplicit false
class _root_.IsaWitness.ModelIface.Step.LeakFacts.Facts : Prop where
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
  physMemReadNV2 : ∀ (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor)
    (ti : Option TranslationInfo) (hk : isExplicitV2 (AccessDescriptor_to_Access_kind accdesc) =
        false)
    (hmm : isMMIO desc.paddress.address.toNat = false),
    NoData (PhysMemRead desc size accdesc ti)
  ifetch_kind_nonExplicitV2 : ∀ {acc : AccessDescriptor} (access : accessOf acc true = fetchAccess),
    isExplicitV2 (AccessDescriptor_to_Access_kind acc) = false
  fetchMemory_evV2 : ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : va.toNat % 4 = 0) (tag : acc.tagchecked = false) (transaction : acc.transactional =
        false)
    (word : BitVec 32) (regs : Regs) (mem : Std.ExtHashMap Nat (BitVec 8))
    (translateRead : ∀ st, Frame s st →
      ∃ d u, AArch64_TranslateAddress va acc true 4 st = .ok d u ∧
        d.fault.statuscode = Fault.Fault_None ∧ Register.SPESampleInFlight.get u.regs = false ∧
        EvOK st u ∧
        ∀ v, Frame u v →
          Runs (PhysMemRead d 4 acc none) v (fun p t =>
            p = (CreatePhysMemRetStatus Fault.Fault_None, word) ∧ t.regs = regs ∧ t.mem = mem ∧ EvOK
                v t)),
    Runs (AArch64_MemSingle_read va 4 acc true) s
      (fun w t => w = word ∧ t.regs = regs ∧ t.mem = mem ∧ EvOK s t)
  fetchInstr_evV2 : ∀ (s : State) (aligned : s.regs._PC.toNat % 4 = 0)
    (acc : AccessDescriptor) (created : State) (create : CreateAccDescIFetch () s = .ok acc created)
    (word : BitVec 32) (regs : Regs) (mem : Std.ExtHashMap Nat (BitVec 8))
    (read : Runs (CheckSoftwareStep ())
      { created with regs := Register.BTypeCompatible.set false created.regs }
      (fun _ u => u.regs.PSTATE.nRW = 0#1 ∧ u.regs._PC = s.regs._PC ∧
        Runs (AArch64_MemSingle_read s.regs._PC 4 acc true) u
          (fun w t => w = word ∧ t.regs = regs ∧ t.mem = mem ∧ t.regs.PSTATE.IL = 0#1 ∧ EvOK s t))),
    Runs (__FetchInstr s.regs._PC) s
      (fun a t => a = (.__A64, word) ∧ t.regs = regs ∧ t.mem = mem ∧ EvOK s t)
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
  memReadN : ∀ {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) (h : isExplicitV3
        req.access_kind = false),
    FetchND.V3.NoData (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _)
  physMemReadNV3 : ∀ (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor)
    (ti : Option TranslationInfo) (hk : isExplicitV3 (AccessDescriptor_to_Access_kind accdesc) =
        false)
    (hmm : isMMIO desc.paddress.address.toNat = false),
    FetchND.V3.NoData (PhysMemRead desc size accdesc ti)
  ifetch_kind_nonExplicitV3 : ∀ {acc : AccessDescriptor} (access : accessOf acc true = fetchAccess),
    isExplicitV3 (AccessDescriptor_to_Access_kind acc) = false
  fetchMemory_evV3 : ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : va.toNat % 4 = 0) (tag : acc.tagchecked = false) (transaction : acc.transactional =
        false)
    (word : BitVec 32) (regs : Regs) (mem : Std.ExtHashMap Nat (BitVec 8))
    (translateRead : ∀ st, Frame s st →
      ∃ d u, AArch64_TranslateAddress va acc true 4 st = .ok d u ∧
        d.fault.statuscode = Fault.Fault_None ∧ Register.SPESampleInFlight.get u.regs = false ∧
        FetchND.V3.EvOK st u ∧
        ∀ v, Frame u v →
          Runs (PhysMemRead d 4 acc none) v (fun p t =>
            p = (CreatePhysMemRetStatus Fault.Fault_None, word) ∧ t.regs = regs ∧ t.mem = mem ∧
                FetchND.V3.EvOK
                v t)),
    Runs (AArch64_MemSingle_read va 4 acc true) s
      (fun w t => w = word ∧ t.regs = regs ∧ t.mem = mem ∧ FetchND.V3.EvOK s t)
  fetchInstr_evV3 : ∀ (s : State) (aligned : s.regs._PC.toNat % 4 = 0)
    (acc : AccessDescriptor) (created : State) (create : CreateAccDescIFetch () s = .ok acc created)
    (word : BitVec 32) (regs : Regs) (mem : Std.ExtHashMap Nat (BitVec 8))
    (read : Runs (CheckSoftwareStep ())
      { created with regs := Register.BTypeCompatible.set false created.regs }
      (fun _ u => u.regs.PSTATE.nRW = 0#1 ∧ u.regs._PC = s.regs._PC ∧
        Runs (AArch64_MemSingle_read s.regs._PC 4 acc true) u
          (fun w t => w = word ∧ t.regs = regs ∧ t.mem = mem ∧ t.regs.PSTATE.IL = 0#1 ∧
                        FetchND.V3.EvOK s t))),
    Runs (__FetchInstr s.regs._PC) s
      (fun a t => a = (.__A64, word) ∧ t.regs = regs ∧ t.mem = mem ∧ FetchND.V3.EvOK s t)
end IsaWitness.Std.UserView
