/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunMachineTop

/-! The scalar memory calls of a form's program, as nodes of a replay: from the actual state
alone, a store either completes with its exact effect or takes a data abort before any user data
is written; a load either completes with the bytes of its translation or takes a data abort. The
abort carries the saved user view and the readiness to finish the cycle. -/

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception
open IsaWitness.ModelIface.Step.Export.PairRetrySupply
open IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
open IsaWitness.Release.Export.TwoRunPairRetry
open IsaWitness.Release.TwoRun.Store
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Release.Export.TwoRunCallNodes
set_option autoImplicit false

/-- What a scalar data access needs of the actual state. -/
structure Profile (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (c : Cfg) :
    Prop where
  scope : InScope s va acc c
  gpr : acc.acctype = .AccessType_GPR
  memory : MemPremises s
  width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16
  quantity : inQuantity16 va n
  little : runVal (BigEndian acc.acctype) s = some false
  ready : CycleExecReady s
  frame : ExecFrame s.regs

/-! The memory calls of a program are the model's flagged accesses, so every scalar, in-quantity
pair and crossing pair dichotomy applies at a call node. -/

theorem run_write (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (v : BitVec (n * 8))
    (s : State) : (IsaWitness.Std.Mem.Call.write va n acc v).run s =
      Mem_set__2 va n acc false false (Sail.BitVec.castWidth v) s := by
  unfold IsaWitness.Std.Mem.Call.run
  unfold Mem_set
  rfl

theorem run_writeP (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (pair : Bool)
    (v : BitVec (n * 8)) (s : State) : (IsaWitness.Std.Mem.Call.writeP va n acc pair v).run s =
      Mem_set__2 va n acc pair false (Sail.BitVec.castWidth v) s := by
  unfold IsaWitness.Std.Mem.Call.run
  unfold Mem_set__1
  rfl

theorem run_writePO (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (pair hi : Bool)
    (v : BitVec (n * 8)) (s : State) : (IsaWitness.Std.Mem.Call.writePO va n acc pair hi v).run s =
      Mem_set__2 va n acc pair hi v s := rfl

theorem run_read (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (s : State)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    (IsaWitness.Std.Mem.Call.read va n acc).run s =
      (Sail.BitVec.castWidth <$> Mem_read__2 va n acc false false) s := by
  rcases width with h | h | h | h | h <;> subst h <;> rfl

theorem run_readP (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (pair : Bool) (s : State)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    (IsaWitness.Std.Mem.Call.readP va n acc pair).run s =
      (Sail.BitVec.castWidth <$> Mem_read__2 va n acc pair false) s := by
  rcases width with h | h | h | h | h <;> subst h <;> rfl

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]

/-- A scalar store node. -/
theorem write_node {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (p : Profile s va n acc c) (store : StoreAcc acc) (value : BitVec (n * 8))
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    (∃ fin, (IsaWitness.Std.Mem.Call.write va n acc value).run s = .ok () fin ∧
      StorePost s (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va)
        c.ee n (Sail.BitVec.castWidth (Sail.BitVec.castWidth value : BitVec (n * 8))) fin) ∨
    (∃ tE, (IsaWitness.Std.Mem.Call.write va n acc value).run s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      DataAbortWitness s c acc (IsAligned__1 va n) va tE ∧
      AbortUserProjectionReady s c acc (IsAligned__1 va n) va tE) := by
  have hdata : (acc.acctype == .AccessType_IFETCH) = false := by rw [p.gpr]; rfl
  have entry := dataAbort_entry_projection (c := c) (acc := acc)
    (aligned := IsAligned__1 va n) (va := va) p.ready p.frame p.scope.aarch64 hdata
    (fun _ _ => rfl)
  have run : (IsaWitness.Std.Mem.Call.write va n acc value).run s =
      Mem_set__2 va n acc false false (Sail.BitVec.castWidth value) s := by
    unfold IsaWitness.Std.Mem.Call.run
    unfold Mem_set
    rfl
  rw [run]
  exact memSet2_scalar_dichotomy p.scope store p.gpr p.memory _ p.width p.quantity p.little ram
    entry

/-- A scalar load node. -/
theorem read_node {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (p : Profile s va n acc c) (data : DataLoadAcc acc)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update}) :
    (∃ value fin, (IsaWitness.Std.Mem.Call.read va n acc).run s =
        .ok (Sail.BitVec.castWidth value) fin ∧
      ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va) c.ee n value fin) ∨
    (∃ tE, (IsaWitness.Std.Mem.Call.read va n acc).run s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      DataAbortWitness s c acc (IsAligned__1 va n) va tE ∧
      AbortUserProjectionReady s c acc (IsAligned__1 va n) va tE) := by
  have hdata : (acc.acctype == .AccessType_IFETCH) = false := by rw [p.gpr]; rfl
  have entry := dataAbort_entry_projection (c := c) (acc := acc)
    (aligned := IsAligned__1 va n) (va := va) p.ready p.frame p.scope.aarch64 hdata
    (fun _ _ => rfl)
  rw [run_read va n acc s p.width]
  rcases memRead2_scalar_dichotomy p.scope data p.gpr unordered p.memory p.width p.quantity
      p.little ram entry with ⟨value, fin, ok, post⟩ | ⟨tE, err, w, t⟩
  · refine .inl ⟨value, fin, ?_, post⟩
    show EStateM.map _ _ s = _
    unfold EStateM.map
    rw [ok]
  · refine .inr ⟨tE, ?_, w, t⟩
    show EStateM.map _ _ s = _
    unfold EStateM.map
    rw [err]

/-- A scalar load node against a successful reference load of the same address and width. The
two descriptors and configurations may differ. If the bytes the two translations reach are equal,
the actual load returns the reference value or takes a data abort. -/
theorem read_pair {r r' s : State} {va : BitVec 64} {n : Nat} {accR accA : AccessDescriptor}
    {cR cA : Cfg} (pr : Profile r va n accR cR) (ps : Profile s va n accA cA)
    (dataR : DataLoadAcc accR) (dataA : DataLoadAcc accA)
    (unorderedR : (accR.acqsc || accR.acqpc || accR.relsc) = false)
    (unorderedA : (accA.acqsc || accA.acqpc || accA.relsc) = false)
    (ramR : ∀ alt ∈ (translate cR (memOf r) (accessOf accR (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {r with mem := applyUpdate cR.ee r.mem alt.update})
    (ramA : ∀ alt ∈ (translate cA (memOf s) (accessOf accA (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate cA.ee s.mem alt.update})
    {vR : BitVec (n * 8)}
    (ref : (IsaWitness.Std.Mem.Call.read va n accR).run r = .ok vR r')
    (same : ∀ value fin valueR,
      ReadPost s (translate cA (memOf s) (accessOf accA (IsAligned__1 va n)) va) cA.ee n value
        fin →
      ReadPost r (translate cR (memOf r) (accessOf accR (IsAligned__1 va n)) va) cR.ee n valueR
        r' → value = valueR) :
    (∃ value fin, (IsaWitness.Std.Mem.Call.read va n accA).run s = .ok vR fin ∧
      ReadPost s (translate cA (memOf s) (accessOf accA (IsAligned__1 va n)) va) cA.ee n value
        fin ∧
      ReadPost r (translate cR (memOf r) (accessOf accR (IsAligned__1 va n)) va) cR.ee n value
        r') ∨
    (∃ tE, (IsaWitness.Std.Mem.Call.read va n accA).run s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      DataAbortWitness s cA accA (IsAligned__1 va n) va tE ∧
      AbortUserProjectionReady s cA accA (IsAligned__1 va n) va tE) := by
  rcases read_node pr dataR unorderedR ramR with ⟨valueR, finR, okR, postR⟩ | ⟨tE, errR, _, _⟩
  · rw [ref] at okR
    injection okR with ev es
    subst es
    rcases read_node ps dataA unorderedA ramA with ⟨value, fin, ok, post⟩ | abort
    · have e := same value fin valueR post postR
      subst e
      exact .inl ⟨value, fin, by rw [ok, ev], post, postR⟩
    · exact .inr abort
  · rw [ref] at errR
    cases errR

/-! Pair calls that stay inside one 16-byte quantity: one translation, one access. -/

/-- A store-pair node inside one quantity. -/
theorem writeP_node {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (p : Profile s va n acc c) (store : StoreAcc acc) (value : BitVec (n * 8))
    (width : n = 8 ∨ n = 16)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    (∃ fin, (IsaWitness.Std.Mem.Call.writeP va n acc true value).run s = .ok () fin ∧
      PairPost s (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va)
        c.ee n (Sail.BitVec.castWidth (Sail.BitVec.castWidth value : BitVec (n * 8))) fin) ∨
    (∃ tE, (IsaWitness.Std.Mem.Call.writeP va n acc true value).run s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      DataAbortWitness s c acc (isAligned va (n / 2)) va tE ∧
      AbortUserProjectionReady s c acc (isAligned va (n / 2)) va tE) := by
  have hdata : (acc.acctype == .AccessType_IFETCH) = false := by rw [p.gpr]; rfl
  have entry := dataAbort_entry_projection (c := c) (acc := acc)
    (aligned := isAligned va (n / 2)) (va := va) p.ready p.frame p.scope.aarch64 hdata
    (fun _ _ => rfl)
  rw [run_writeP]
  exact memSet2_pairQuantity_dichotomy p.scope store p.gpr p.memory _ width p.quantity p.little
    ram entry

/-- A load-pair node inside one quantity. -/
theorem readP_node {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (p : Profile s va n acc c) (data : DataLoadAcc acc)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false) (width : n = 8 ∨ n = 16)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update}) :
    (∃ value fin, (IsaWitness.Std.Mem.Call.readP va n acc true).run s =
        .ok (Sail.BitVec.castWidth value) fin ∧
      ReadPost s (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va) c.ee n value
        fin) ∨
    (∃ tE, (IsaWitness.Std.Mem.Call.readP va n acc true).run s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      DataAbortWitness s c acc (isAligned va (n / 2)) va tE ∧
      AbortUserProjectionReady s c acc (isAligned va (n / 2)) va tE) := by
  have hdata : (acc.acctype == .AccessType_IFETCH) = false := by rw [p.gpr]; rfl
  have entry := dataAbort_entry_projection (c := c) (acc := acc)
    (aligned := isAligned va (n / 2)) (va := va) p.ready p.frame p.scope.aarch64 hdata
    (fun _ _ => rfl)
  rw [run_readP va n acc true s p.width]
  rcases memRead2_pairQuantity_dichotomy p.scope data p.gpr unordered p.memory width p.quantity
      p.little ram entry with ⟨value, fin, ok, post⟩ | ⟨tE, err, w, t⟩
  · refine .inl ⟨value, fin, ?_, post⟩
    show EStateM.map _ _ s = _
    unfold EStateM.map
    rw [ok]
  · refine .inr ⟨tE, ?_, w, t⟩
    show EStateM.map _ _ s = _
    unfold EStateM.map
    rw [err]

/-- A load-pair node inside one quantity against a successful reference load pair. -/
theorem readP_pair {r r' s : State} {va : BitVec 64} {n : Nat} {accR accA : AccessDescriptor}
    {cR cA : Cfg} (pr : Profile r va n accR cR) (ps : Profile s va n accA cA)
    (dataR : DataLoadAcc accR) (dataA : DataLoadAcc accA)
    (unorderedR : (accR.acqsc || accR.acqpc || accR.relsc) = false)
    (unorderedA : (accA.acqsc || accA.acqpc || accA.relsc) = false) (width : n = 8 ∨ n = 16)
    (ramR : ∀ alt ∈ (translate cR (memOf r) (accessOf accR (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {r with mem := applyUpdate cR.ee r.mem alt.update})
    (ramA : ∀ alt ∈ (translate cA (memOf s) (accessOf accA (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate cA.ee s.mem alt.update})
    {vR : BitVec (n * 8)}
    (ref : (IsaWitness.Std.Mem.Call.readP va n accR true).run r = .ok vR r')
    (same : ∀ value fin valueR,
      ReadPost s (translate cA (memOf s) (accessOf accA (isAligned va (n / 2))) va) cA.ee n value
        fin →
      ReadPost r (translate cR (memOf r) (accessOf accR (isAligned va (n / 2))) va) cR.ee n valueR
        r' → value = valueR) :
    (∃ value fin, (IsaWitness.Std.Mem.Call.readP va n accA true).run s = .ok vR fin ∧
      ReadPost s (translate cA (memOf s) (accessOf accA (isAligned va (n / 2))) va) cA.ee n value
        fin ∧
      ReadPost r (translate cR (memOf r) (accessOf accR (isAligned va (n / 2))) va) cR.ee n value
        r') ∨
    (∃ tE, (IsaWitness.Std.Mem.Call.readP va n accA true).run s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      DataAbortWitness s cA accA (isAligned va (n / 2)) va tE ∧
      AbortUserProjectionReady s cA accA (isAligned va (n / 2)) va tE) := by
  rcases readP_node pr dataR unorderedR width ramR with
    ⟨valueR, finR, okR, postR⟩ | ⟨tE, errR, _, _⟩
  · rw [ref] at okR
    injection okR with ev es
    subst es
    rcases readP_node ps dataA unorderedA width ramA with ⟨value, fin, ok, post⟩ | abort
    · have e := same value fin valueR post postR
      subst e
      exact .inl ⟨value, fin, by rw [ok, ev], post, postR⟩
    · exact .inr abort
  · rw [ref] at errR
    cases errR

/-! The descriptor of an EL0 general-purpose access keeps six fields of its drawn value. None of
them is read by the access premises, so two runs with different draws meet the same nodes. -/

section Descriptor
open IsaWitness.Std.Mem (accGPR0)

theorem accGPR0_gpr (op : MemOp) (nt tc : Bool) (D : AccessDescriptor) (r : Regs) :
    (accGPR0 op nt false tc D r).acctype = .AccessType_GPR := rfl

theorem accGPR0_store (nt tc : Bool) (D : AccessDescriptor) (r : Regs) :
    StoreAcc (accGPR0 .MemOp_STORE nt false tc D r) :=
  ⟨.inl rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem accGPR0_load (nt tc : Bool) (D : AccessDescriptor) (r : Regs) :
    DataLoadAcc (accGPR0 .MemOp_LOAD nt false tc D r) :=
  ⟨.inl rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

theorem accGPR0_unordered (op : MemOp) (nt tc : Bool) (D : AccessDescriptor) (r : Regs) :
    ((accGPR0 op nt false tc D r).acqsc || (accGPR0 op nt false tc D r).acqpc ||
      (accGPR0 op nt false tc D r).relsc) = false := rfl

/-- The translation request does not depend on the draw. -/
theorem accGPR0_access (op : MemOp) (nt tc : Bool) (D D' : AccessDescriptor) (r : Regs)
    (al : Bool) :
    accessOf (accGPR0 op nt false tc D r) al = accessOf (accGPR0 op nt false tc D' r) al := rfl

/-- The scope of an access does not depend on the draw. -/
theorem accGPR0_scope {s : State} {va : BitVec 64} {c : Cfg} (op : MemOp) (nt tc : Bool)
    (D D' : AccessDescriptor) (r : Regs)
    (h : InScope s va (accGPR0 op nt false tc D r) c) :
    InScope s va (accGPR0 op nt false tc D' r) c := by
  cases h
  constructor <;> assumption

end Descriptor

end IsaWitness.Release.Export.TwoRunCallNodes
