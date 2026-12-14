/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.Cycle.Interface.S3.Calls
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.ExclusiveMonitor
public import IsaWitness.ModelIface.Step.Interface.S3WriteP
public import IsaWitness.ModelIface.Step.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Step.Interface.S3DcVa

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Regime IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor
open IsaWitness.Std.Translate IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.UserView IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3SyncEnd

namespace IsaWitness.ModelIface.Step.S3CallSub
set_option autoImplicit false

/-- State with `__ExclusiveMonitorSet` set to `true`. -/
abbrev monSetState (s : State) : State :=
  { s with regs := Register.__ExclusiveMonitorSet.set true s.regs }

/-- Access descriptor constructed by exclusive monitor helpers. -/
abbrev monAccess (op : MemOp) (s : State) : AccessDescriptor :=
  accExLDST0 op false false (adDraw s) s.regs

/-- Unified EL1/EL2 exception-taken outcome for `Call.exc e`. -/
def ExcReceipt (s tE : State) : Prop :=
  ∃ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (mid : State),
    (el = 1#2 ∨ el = 2#2) ∧
    mid.regs = s.regs ∧ mid.mem = s.mem ∧ mid.tags = s.tags ∧
    tE.regs.PSTATE.EL = el ∧
    (el = EL2 → el2At s.regs = true) ∧
    Receipt entrySub el rec ret off mid tE ∧
    reportsFar rec.exceptype = false ∧
    tE.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR

/-- Which chunk of `Mem_read__2` is being executed by `memRead2_normal_or_taken`. -/
inductive ReadChunkCase (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (pair : Bool) (addr : BitVec 64) (k : Nat) (aligned : Bool) (t : State) : Prop where
  | single
      (hInQ : inQuantity16 va n)
      (hNotSimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
      (hAddr : addr = va) (hK : k = n) (hMem : t.mem = s.mem)
      (hAl : aligned = IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else n))
  | simdLo
      (hAs : acc.acctype = .AccessType_ASIMD) (hN : n = 16) (h8 : va.toNat % 8 = 0)
      (hAddr : addr = va) (hK : k = 8) (hMem : t.mem = s.mem)
      (hAl : aligned = IsAligned__1 va (if pair then 8 else 16))
  | simdHi
      (hAs : acc.acctype = .AccessType_ASIMD) (hN : n = 16) (h8 : va.toNat % 8 = 0)
      (hAddr : addr = BitVec.addInt va 8) (hK : k = 8)
      (hAl : aligned = IsAligned__1 va (if pair then 8 else 16))
      (c1 : Cfg) (hSc1 : InScope s va acc c1)
      (alt1 : Alt) (hAlt1 : alt1 ∈ (translate c1 (memOf s) (accessOf acc aligned) va).alts)
      (pa1 : Nat) (a1 : Attrs) (g1 p1 : Bool) (hOk1 : alt1.outcome = .ok pa1 a1 g1 p1)
      (hMem : t.mem = applyUpdate c1.ee s.mem alt1.update)
      (hBk1 : ∀ i < 8, (t.mem.get? (pa1 + i)).isSome)
  | pairLo
      (hPair : pair = true) (hNotQ : ¬ inQuantity16 va n)
      (hNotSimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
      (hAl : aligned = true)
      (hAlHalf : IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true)
      (hAddr : addr = va) (hK : k = Int.toNatChecked ((n : Int).ediv 2)) (hMem : t.mem = s.mem)
  | pairHi
      (hPair : pair = true) (hNotQ : ¬ inQuantity16 va n)
      (hNotSimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
      (hAl : aligned = true)
      (hAlHalf : IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true)
      (hAddr : addr = BitVec.addInt va (Int.toNatChecked ((n : Int).ediv 2)))
      (hK : k = Int.toNatChecked ((n : Int).ediv 2))
      (c1 : Cfg) (hSc1 : InScope s va acc c1)
      (alt1 : Alt) (hAlt1 : alt1 ∈ (translate c1 (memOf s) (accessOf acc true) va).alts)
      (pa1 : Nat) (a1 : Attrs) (g1 p1 : Bool) (hOk1 : alt1.outcome = .ok pa1 a1 g1 p1)
      (hMem : t.mem = applyUpdate c1.ee s.mem alt1.update)
      (hBk1 : ∀ i < k, (t.mem.get? (pa1 + i)).isSome)
  | straddle0
      (hNotQ : ¬ inQuantity16 va n)
      (hNotSimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
      (hNotExcl : acc.exclusive = false)
      (hNotAl : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else n) = false)
      (hAl : aligned = false) (hAddr : addr = va) (hK : k = 1) (hMem : t.mem = s.mem)
  | straddleI
      (hNotQ : ¬ inQuantity16 va n)
      (hNotSimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
      (hNotExcl : acc.exclusive = false)
      (hNotAl : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else n) = false)
      (hK : k = 1) (j : Nat) (hj0 : 1 ≤ j) (hj : j < n)
      (hAddr : addr = BitVec.addInt va (j : Int))
      (c0 : Cfg) (hSc0 : InScope s va acc c0)
      (alt0 : Alt) (hAlt0 : alt0 ∈ (translate c0 (memOf s) (accessOf acc false) va).alts)
      (pa0 : Nat) (a0 : Attrs) (g0 p0 : Bool) (hOk0 : alt0.outcome = .ok pa0 a0 g0 p0)

/-- D1029: Step-layer interface for `CallSubDispatchers`. -/
class Facts : Prop where
  exclusivePass_step : ∀ {Inv Done : State → Prop} {u : State}
    {va : BitVec 64} {n : Nat} {c : Cfg},
    InScope u va (monAccess .MemOp_STORE u) c →
    MemPremises u → SecurityEncodingValid u.regs → n ≤ 16 →
    (∀ (u' : State) (alt : Alt),
      alt ∈ (translate c (memOf u)
        (accessOf (monAccess .MemOp_STORE u) (IsAligned__1 va n)) va).alts →
      u'.regs = u.regs → u'.mem = applyUpdate c.ee u.mem alt.update →
      u'.tags = u.tags → Inv u') →
    (∀ (before : State),
      before.regs = u.regs → before.mem = u.mem → before.tags = u.tags →
      ∃ final, (AlignmentFault (monAccess .MemOp_STORE u) >>= AArch64_Abort va) before =
        .error (.User (.Error_ExceptionTaken ())) final ∧ Done final) →
    (∀ (u' : State) (alt : Alt) (fault : FaultRecord),
      alt ∈ (translate c (memOf u)
        (accessOf (monAccess .MemOp_STORE u) (IsAligned__1 va n)) va).alts →
      u'.regs = u.regs → u'.mem = applyUpdate c.ee u.mem alt.update →
      u'.tags = u.tags →
      TranslationFaultShape fault → fault.access = monAccess .MemOp_STORE u →
      ∃ final, AArch64_Abort va fault u' =
        .error (.User (.Error_ExceptionTaken ())) final ∧ Done final) →
    (∃ v t, AArch64_ExclusiveMonitorsPass va n u = .ok v t ∧ Inv t) ∨
    (∃ final, AArch64_ExclusiveMonitorsPass va n u =
      .error (.User (.Error_ExceptionTaken ())) final ∧ Done final)

  setExclusive_step : ∀ {Inv Done : State → Prop} {u : State}
    {va : BitVec 64} {n : Nat} {c : Cfg},
    InScope (monSetState u) va (monAccess .MemOp_LOAD (monSetState u)) c →
    MemPremises (monSetState u) →
    SecurityEncodingValid (monSetState u).regs → n ≤ 16 →
    (∀ (u' : State) (alt : Alt),
      alt ∈ (translate c (memOf (monSetState u))
        (accessOf (monAccess .MemOp_LOAD (monSetState u))
          (IsAligned__1 va n)) va).alts →
      u'.regs = (monSetState u).regs →
      u'.mem = applyUpdate c.ee (monSetState u).mem alt.update →
      u'.tags = (monSetState u).tags → Inv u') →
    (∀ (before : State),
      before.regs = (monSetState u).regs → before.mem = (monSetState u).mem →
      before.tags = (monSetState u).tags →
      ∃ final, (AlignmentFault (monAccess .MemOp_LOAD (monSetState u)) >>=
        AArch64_Abort va) before =
        .error (.User (.Error_ExceptionTaken ())) final ∧ Done final) →
    (∃ v t, AArch64_SetExclusiveMonitors va n u = .ok v t ∧ Inv t) ∨
    (∃ final, AArch64_SetExclusiveMonitors va n u =
      .error (.User (.Error_ExceptionTaken ())) final ∧ Done final)

  memAtomic_step : ∀ {Done : State → Prop} {u : State}
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (compare operand : BitVec (8 * n)),
    InScope u va acc c → AtomicAcc acc →
    MemPremises u → featureAt u.regs .FEAT_MTE_STORE_ONLY = false →
    LdstKit.bigEnd u.regs = false →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) →
    (inQuantity16 va n →
      ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        DataChunk (applyUpdate c.ee u.mem alt.update) pa n) →
    (∀ before, before.regs = u.regs → before.mem = u.mem → before.tags = u.tags →
      ∃ final, (AlignmentFault acc >>= AArch64_Abort va) before =
        .error (.User (.Error_ExceptionTaken ())) final ∧ Done final) →
    (∀ (before : State) (alt : Alt) (fault : FaultRecord),
      alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts →
      before.regs = u.regs → before.mem = applyUpdate c.ee u.mem alt.update →
      before.tags = u.tags →
      TranslationFaultShape fault → fault.access = acc →
      ∃ final, AArch64_Abort va fault before =
        .error (.User (.Error_ExceptionTaken ())) final ∧ Done final) →
    (∃ old final, MemAtomic va compare operand acc u = .ok old final ∧
      final.regs = u.regs ∧ inQuantity16 va n ∧
      ∃ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp ∧
          (final.mem = applyUpdate c.ee u.mem alt.update ∨
            ∃ v : BitVec (8 * n),
              final.mem = storeBytes (applyUpdate c.ee u.mem alt.update) pa v)) ∨
    (∃ final, MemAtomic va compare operand acc u =
      .error (.User (.Error_ExceptionTaken ())) final ∧ Done final)

  exc_step : IsaWitness.ModelIface.Step.S3DcVa.EdscrPreserved12 → ∀ {s : State},
    CycleExecReady s → EntryLivenessConfig s.regs →
    featureAt s.regs .FEAT_TME = false →
    featureAt s.regs .FEAT_RME = false →
    featureAt s.regs .FEAT_NV2 = false →
    featureAt s.regs .FEAT_BRBE = false →
    s.regs.«__ThisInstrEnc» = .__A64 →
    ∀ (e : Exc), (∀ va acc, e ≠ .alignmentAbort va acc) → ExcCallPremise s e →
    (∃ t, (Call.exc e).run s = .ok () t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags) ∨
    (∃ tE, (Call.exc e).run s = .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExcReceipt s tE)

  memSet2_normal_or_taken : ∀ {Inv Done : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (pair : Bool) (v : BitVec (n * 8)),
    Inv s →
    (∀ t u, Inv t → t.regs = u.regs → t.mem = u.mem → t.tags = u.tags → Inv u) →
    (∀ t, Inv t → t.regs = s.regs) →
    InScope s va acc c →
    (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) →
    acc.write = true → acc.rcw = false → acc.ls64 = false →
    acc.transactional = false → MemPremises s →
    featureAt s.regs .FEAT_TME = false →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) →
    (pair = true → inQuantity16 va n →
      IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true → n = 8 ∨ n = 16) →
    (∀ (t : State) (addr : BitVec 64) (k : Nat) (aligned : Bool),
      Inv t → (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) → inQuantity16 addr k →
      ∃ c' : Cfg, InScope t addr acc c' ∧
        (∀ alt ∈ (translate c' (memOf t) (accessOf acc aligned) addr).alts,
          Inv { t with mem := applyUpdate c'.ee t.mem alt.update } ∧
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < k, isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56 ∧
            (∀ i < k, (pa + i) / 4096 = pa / 4096) ∧
            ∀ (m' : Std.ExtHashMap Nat (BitVec 8)),
              (∀ a, m'.get? a ≠ (applyUpdate c'.ee t.mem alt.update).get? a →
                a / 4096 = pa / 4096) →
              (∀ a, ((applyUpdate c'.ee t.mem alt.update).get? a).isSome →
                (m'.get? a).isSome) →
              Inv { t with mem := m' })) →
    (∀ (addr : BitVec 64) (fault : FaultRecord) (before : State),
      Inv before → TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      ∃ tE, AArch64_Abort addr fault before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) →
    (∀ (addr : BitVec 64) (before : State),
      Inv before →
      ∃ tE, (do let f ← AlignmentFault acc; AArch64_Abort addr f) before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) →
    (∃ t, Mem_set__2 va n acc pair false v s = .ok () t ∧ Inv t) ∨
      (∃ tE, Mem_set__2 va n acc pair false v s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)

  memSet1_normal_or_taken : ∀ {Inv Done : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (pair : Bool) (v : BitVec (n * 8)),
    Inv s →
    (∀ t u, Inv t → t.regs = u.regs → t.mem = u.mem → t.tags = u.tags → Inv u) →
    (∀ t, Inv t → t.regs = s.regs) →
    InScope s va acc c →
    (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) →
    acc.write = true → acc.rcw = false → acc.ls64 = false →
    acc.transactional = false → MemPremises s →
    featureAt s.regs .FEAT_TME = false →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) →
    (pair = true → inQuantity16 va n →
      IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true → n = 8 ∨ n = 16) →
    (∀ (t : State) (addr : BitVec 64) (k : Nat) (aligned : Bool),
      Inv t → (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) → inQuantity16 addr k →
      ∃ c' : Cfg, InScope t addr acc c' ∧
        (∀ alt ∈ (translate c' (memOf t) (accessOf acc aligned) addr).alts,
          Inv { t with mem := applyUpdate c'.ee t.mem alt.update } ∧
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < k, isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56 ∧
            (∀ i < k, (pa + i) / 4096 = pa / 4096) ∧
            ∀ (m' : Std.ExtHashMap Nat (BitVec 8)),
              (∀ a, m'.get? a ≠ (applyUpdate c'.ee t.mem alt.update).get? a →
                a / 4096 = pa / 4096) →
              (∀ a, ((applyUpdate c'.ee t.mem alt.update).get? a).isSome →
                (m'.get? a).isSome) →
              Inv { t with mem := m' })) →
    (∀ (addr : BitVec 64) (fault : FaultRecord) (before : State),
      Inv before → TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      ∃ tE, AArch64_Abort addr fault before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) →
    (∀ (addr : BitVec 64) (before : State),
      Inv before →
      ∃ tE, (do let f ← AlignmentFault acc; AArch64_Abort addr f) before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) →
    (∃ t, Mem_set__1 va n acc pair v s = .ok () t ∧ Inv t) ∨
      (∃ tE, Mem_set__1 va n acc pair v s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)

  memRead1_normal_or_taken : ∀ {Inv Done : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (pair : Bool),
    Inv s →
    (∀ t u, Inv t → t.regs = u.regs → t.mem = u.mem → t.tags = u.tags → Inv u) →
    (∀ t, Inv t → t.regs = s.regs) →
    InScope s va acc c →
    (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) →
    acc.rcw = false → acc.ls64 = false → MemPremises s →
    featureAt s.regs .FEAT_TME = false →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) →
    (pair = true → inQuantity16 va n →
      IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true →
      (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = false →
      n = 8 ∨ n = 16) →
    (∀ (t : State) (addr : BitVec 64) (k : Nat) (aligned : Bool),
      Inv t → (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) → inQuantity16 addr k →
      ReadChunkCase s va n acc pair addr k aligned t →
      ∃ c' : Cfg, InScope t addr acc c' ∧
        (∀ alt ∈ (translate c' (memOf t) (accessOf acc aligned) addr).alts,
          Inv { t with mem := applyUpdate c'.ee t.mem alt.update } ∧
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < k, isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56 ∧
            ∀ i < k, ((applyUpdate c'.ee t.mem alt.update).get? (pa + i)).isSome)) →
    (∀ (addr : BitVec 64) (fault : FaultRecord) (before : State),
      Inv before → TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      ∃ tE, AArch64_Abort addr fault before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) →
    (∀ (addr : BitVec 64) (before : State),
      Inv before →
      ∃ tE, (do let f ← AlignmentFault acc; AArch64_Abort addr f) before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) →
    (∃ v t, Mem_read__1 va n acc pair s = .ok v t ∧ Inv t) ∨
      (∃ tE, Mem_read__1 va n acc pair s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)

  memRead_normal_or_taken : ∀ {Inv Done : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg},
    Inv s →
    (∀ t u, Inv t → t.regs = u.regs → t.mem = u.mem → t.tags = u.tags → Inv u) →
    (∀ t, Inv t → t.regs = s.regs) →
    InScope s va acc c →
    (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) →
    acc.rcw = false → acc.ls64 = false → MemPremises s →
    featureAt s.regs .FEAT_TME = false →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) →
    (∀ (t : State) (addr : BitVec 64) (k : Nat) (aligned : Bool),
      Inv t → (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) → inQuantity16 addr k →
      ReadChunkCase s va n acc false addr k aligned t →
      ∃ c' : Cfg, InScope t addr acc c' ∧
        (∀ alt ∈ (translate c' (memOf t) (accessOf acc aligned) addr).alts,
          Inv { t with mem := applyUpdate c'.ee t.mem alt.update } ∧
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < k, isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56 ∧
            ∀ i < k, ((applyUpdate c'.ee t.mem alt.update).get? (pa + i)).isSome)) →
    (∀ (addr : BitVec 64) (fault : FaultRecord) (before : State),
      Inv before → TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      ∃ tE, AArch64_Abort addr fault before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) →
    (∀ (addr : BitVec 64) (before : State),
      Inv before →
      ∃ tE, (do let f ← AlignmentFault acc; AArch64_Abort addr f) before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) →
    (∃ v t, Mem_read va n acc s = .ok v t ∧ Inv t) ∨
      (∃ tE, Mem_read va n acc s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)

end IsaWitness.ModelIface.Step.S3CallSub
