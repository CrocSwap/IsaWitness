module
public import IsaWitness.Forms.Kit.CallArgs.Heads
public import IsaWitness.Forms.Common.Data0
public import IsaWitness.Forms.Common.Data1
public import IsaWitness.Forms.Common.Data2
public import IsaWitness.Forms.Common.Data3
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.MemCallAcc
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.AccDescAtomicEL0

/-!
# Call-argument rules for memory access descriptors and shared `LdstKit` helpers
(cycle-design S3 V2, per-form `callArgs_ok`).
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Forms
open IsaWitness.Forms.Kit.CallArgs.Rules
open IsaWitness.ModelIface.ModelFacts.MemCallAcc (Facts)
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align (Facts)

namespace IsaWitness.Forms.Kit.CallArgs.Mem
public section

/-! ### Generic `CA` helpers -/

theorem ca_false {p : Prog} : CA (fun _ => False) p := by
  induction p with
  | done => exact ca_done
  | setRegs _ _ _ ih => exact ca_setRegs (ca_mono (fun _ ⟨_, h, _⟩ => h) ih)
  | bump _ _ ih => exact ca_bump ih
  | skip _ _ ih => exact ca_skip ih
  | peek _ _ ih => exact ca_peek fun v => ih v
  | choose _ _ _ ih => exact ca_choose fun v => ih v
  | test _ _ _ iht ihe =>
    exact ca_test (ca_mono (fun _ h => h.1) iht) (ca_mono (fun _ h => h.1) ihe)
  | call _ _ ih =>
    exact ca_call (fun _ h => False.elim h) (fun v => ca_mono (fun _ ⟨_, _, h, _, _⟩ => h) (ih v))
  | raise _ => exact ca_raise

theorem ca_spCheckProg [hA : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    {G : Model.Regs → Prop} {k : Prog} (hk : CA G k) :
    CA G (Impl.LdstKit.spCheckProg k) := by
  unfold Impl.LdstKit.spCheckProg
  refine ca_bump (ca_skip (ca_test_regs ?_ (ca_mono (fun _ h => h.1) hk)))
  refine ca_call (fun s _ => cq_spAlign s) fun _ => ?_
  refine ca_mono (fun _ ⟨s, t, _, hrun, _⟩ => ?_) ca_false
  have ⟨e, s', he⟩ := hA.ae_spAlign.err s
  change ArmFull.Functions.AArch64_SPAlignmentFault () s = .ok () t at hrun
  rw [he] at hrun
  cases hrun

theorem ca_baseProg [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    {G : Model.Regs → Prop} (rn : BitVec 5) (k : BitVec 64 → Prog)
    (hk : ∀ a, CA G (k a)) : CA G (Impl.LdstKit.baseProg rn k) := by
  unfold Impl.LdstKit.baseProg
  split
  · exact ca_spCheckProg (ca_peek fun a => hk a)
  · exact ca_peek fun a => hk a

theorem ca_rangeTransfer {G : Model.Regs → Prop} {α : Type}
    (count : Nat) (step : Nat → α → (α → Prog) → Prog) (accum : α) (next : α → Prog)
    (each : ∀ i a k, (∀ v, CA G (k v)) → CA G (step i a k))
    (finish : ∀ a, CA G (next a)) :
    CA G (Impl.RangeTransfer.program count step accum next) :=
  Impl.RangeTransfer.program_property (CA G) count step accum next each finish

/-! ### Access-descriptor and transfer-size predicates -/

@[expose] def BytesOK (n : Nat) : Prop := n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16
@[expose] def PairBytesOK (n : Nat) : Prop := n = 8 ∨ n = 16

theorem bytesOK_1 : BytesOK 1 := Or.inl rfl
theorem bytesOK_2 : BytesOK 2 := Or.inr (Or.inl rfl)
theorem bytesOK_4 : BytesOK 4 := Or.inr (Or.inr (Or.inl rfl))
theorem bytesOK_8 : BytesOK 8 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
theorem bytesOK_16 : BytesOK 16 := Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem pairBytesOK_8 : PairBytesOK 8 := Or.inl rfl
theorem pairBytesOK_16 : PairBytesOK 16 := Or.inr rfl

theorem intBytesOK_1 :
    (1 : Int) = 1 ∨ (1 : Int) = 2 ∨ (1 : Int) = 4 ∨ (1 : Int) = 8 ∨ (1 : Int) = 16 :=
  Or.inl rfl
theorem intBytesOK_2 :
    (2 : Int) = 1 ∨ (2 : Int) = 2 ∨ (2 : Int) = 4 ∨ (2 : Int) = 8 ∨ (2 : Int) = 16 :=
  Or.inr (Or.inl rfl)
theorem intBytesOK_4 :
    (4 : Int) = 1 ∨ (4 : Int) = 2 ∨ (4 : Int) = 4 ∨ (4 : Int) = 8 ∨ (4 : Int) = 16 :=
  Or.inr (Or.inr (Or.inl rfl))
theorem intBytesOK_8 :
    (8 : Int) = 1 ∨ (8 : Int) = 2 ∨ (8 : Int) = 4 ∨ (8 : Int) = 8 ∨ (8 : Int) = 16 :=
  Or.inr (Or.inr (Or.inr (Or.inl rfl)))
theorem intBytesOK_16 :
    (16 : Int) = 1 ∨ (16 : Int) = 2 ∨ (16 : Int) = 4 ∨ (16 : Int) = 8 ∨ (16 : Int) = 16 :=
  Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem atomicBitsOK_8 : ∃ n, 8 = 8 * n ∧ BytesOK n := ⟨1, rfl, bytesOK_1⟩
theorem atomicBitsOK_16 : ∃ n, 16 = 8 * n ∧ BytesOK n := ⟨2, rfl, bytesOK_2⟩
theorem atomicBitsOK_32 : ∃ n, 32 = 8 * n ∧ BytesOK n := ⟨4, rfl, bytesOK_4⟩
theorem atomicBitsOK_64 : ∃ n, 64 = 8 * n ∧ BytesOK n := ⟨8, rfl, bytesOK_8⟩
theorem atomicBitsOK_128 : ∃ n, 128 = 8 * n ∧ BytesOK n := ⟨16, rfl, bytesOK_16⟩
theorem elsz32_ok : (32 : Nat) = 32 ∨ (32 : Nat) = 64 := Or.inl rfl
theorem elsz64_ok : (64 : Nat) = 32 ∨ (64 : Nat) = 64 := Or.inr rfl

theorem vectorTransferSize_bytesOK (sz : Impl.LdstKit.VectorTransferSize) :
    BytesOK sz.bytes := by
  cases sz <;> simp [BytesOK, Impl.LdstKit.VectorTransferSize.bytes,
    Impl.LdstKit.VectorTransferSize.scale]

@[expose] def ReadAccOK (r : Model.Regs) (acc : Model.AccessDescriptor) : Prop :=
  (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) ∧
  acc.write = false ∧ acc.read = true ∧ acc.atomicop = false ∧ acc.rcw = false ∧
  (acc.el = r.PSTATE.EL ∨ acc.el = Model.EL0) ∧
  (acc.ss = Std.Mem.security0 r ∨ acc.ss = .SS_NonSecure) ∧
  (acc.transactional = Std.Mem.tmeFlag r ∨ acc.transactional = false) ∧
  acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧
  acc.tagaccess = false ∧ acc.a32lsmd = false ∧
  (acc.exclusive = true → acc.acctype = .AccessType_GPR)

@[expose] def ReadPAccOK (r : Model.Regs) (acc : Model.AccessDescriptor) : Prop :=
  Std.Mem.Store.DataLoadAcc acc ∧
  (acc.acctype = .AccessType_GPR → (acc.acqsc || acc.acqpc || acc.relsc) = false) ∧
  (acc.el = r.PSTATE.EL ∨ acc.el = Model.EL0) ∧
  (acc.ss = Std.Mem.security0 r ∨ acc.ss = .SS_NonSecure) ∧
  (acc.transactional = Std.Mem.tmeFlag r ∨ acc.transactional = false) ∧
  acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧
  acc.tagaccess = false ∧ acc.a32lsmd = false

@[expose] def WriteAccOK (r : Model.Regs) (acc : Model.AccessDescriptor) : Prop :=
  (acc.el = r.PSTATE.EL ∨ acc.el = Model.EL0) ∧
  (acc.ss = Std.Mem.security0 r ∨ acc.ss = .SS_NonSecure) ∧
  (acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) ∧
  (acc.transactional = Std.Mem.tmeFlag r ∨ acc.transactional = false) ∧
  WriteFlagsV2 acc

@[expose] def WritePAccOK (r : Model.Regs) (acc : Model.AccessDescriptor) : Prop :=
  (acc.el = r.PSTATE.EL ∨ acc.el = Model.EL0) ∧
  (acc.ss = Std.Mem.security0 r ∨ acc.ss = .SS_NonSecure) ∧
  acc.acctype = .AccessType_GPR ∧
  (acc.transactional = Std.Mem.tmeFlag r ∨ acc.transactional = false) ∧
  acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧
  acc.tagaccess = false ∧ acc.a32lsmd = false ∧
  acc.write = true ∧ acc.read = false ∧ acc.atomicop = false ∧ acc.rcw = false ∧
  acc.exclusive = false ∧ acc.acqsc = false ∧ acc.acqpc = false ∧ acc.relsc = false

@[expose] def AtomicAccOK (r : Model.Regs) (acc : Model.AccessDescriptor) : Prop :=
  acc.el = r.PSTATE.EL ∧ acc.ss = Std.Mem.security0 r ∧
  acc.acctype = .AccessType_GPR ∧ acc.transactional = Std.Mem.tmeFlag r ∧
  acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧
  acc.tagaccess = false ∧ acc.a32lsmd = false ∧
  acc.atomicop = true ∧ acc.rcw = false ∧
  acc.read = true ∧ acc.write = true ∧ acc.exclusive = false

/-! ### `accInputs` invariance for all 5 predicates -/

private theorem accInputs_eq {s t : State}
    (h : S3CallsQ.accInputs t = S3CallsQ.accInputs s) :
    t.regs.PSTATE.EL = s.regs.PSTATE.EL ∧
    Std.Mem.security0 t.regs = Std.Mem.security0 s.regs ∧
    Std.Mem.tmeFlag t.regs = Std.Mem.tmeFlag s.regs := by
  unfold S3CallsQ.accInputs at h
  exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩

theorem readAccOK_of_accInputs {r1 r2 : Model.Regs} {acc : Model.AccessDescriptor}
    (h1 : r2.PSTATE.EL = r1.PSTATE.EL) (h2 : Std.Mem.security0 r2 = Std.Mem.security0 r1)
    (h3 : Std.Mem.tmeFlag r2 = Std.Mem.tmeFlag r1) (h : ReadAccOK r1 acc) :
    ReadAccOK r2 acc := by
  rcases h with ⟨a, b, c, d, e, hel, hss, htx, f, g, h_, i, j, k⟩
  exact ⟨a, b, c, d, e, by rw [h1]; exact hel, by rw [h2]; exact hss,
    by rw [h3]; exact htx, f, g, h_, i, j, k⟩

theorem readPAccOK_of_accInputs {r1 r2 : Model.Regs} {acc : Model.AccessDescriptor}
    (h1 : r2.PSTATE.EL = r1.PSTATE.EL) (h2 : Std.Mem.security0 r2 = Std.Mem.security0 r1)
    (h3 : Std.Mem.tmeFlag r2 = Std.Mem.tmeFlag r1) (h : ReadPAccOK r1 acc) :
    ReadPAccOK r2 acc := by
  rcases h with ⟨a, b, hel, hss, htx, f, g, h_, i, j⟩
  exact ⟨a, b, by rw [h1]; exact hel, by rw [h2]; exact hss,
    by rw [h3]; exact htx, f, g, h_, i, j⟩

theorem writeAccOK_of_accInputs {r1 r2 : Model.Regs} {acc : Model.AccessDescriptor}
    (h1 : r2.PSTATE.EL = r1.PSTATE.EL) (h2 : Std.Mem.security0 r2 = Std.Mem.security0 r1)
    (h3 : Std.Mem.tmeFlag r2 = Std.Mem.tmeFlag r1) (h : WriteAccOK r1 acc) :
    WriteAccOK r2 acc := by
  rcases h with ⟨hel, hss, a, htx, b⟩
  exact ⟨by rw [h1]; exact hel, by rw [h2]; exact hss, a, by rw [h3]; exact htx, b⟩

theorem writePAccOK_of_accInputs {r1 r2 : Model.Regs} {acc : Model.AccessDescriptor}
    (h1 : r2.PSTATE.EL = r1.PSTATE.EL) (h2 : Std.Mem.security0 r2 = Std.Mem.security0 r1)
    (h3 : Std.Mem.tmeFlag r2 = Std.Mem.tmeFlag r1) (h : WritePAccOK r1 acc) :
    WritePAccOK r2 acc := by
  rcases h with ⟨hel, hss, a, htx, b⟩
  exact ⟨by rw [h1]; exact hel, by rw [h2]; exact hss, a, by rw [h3]; exact htx, b⟩

theorem atomicAccOK_of_accInputs {r1 r2 : Model.Regs} {acc : Model.AccessDescriptor}
    (h1 : r2.PSTATE.EL = r1.PSTATE.EL) (h2 : Std.Mem.security0 r2 = Std.Mem.security0 r1)
    (h3 : Std.Mem.tmeFlag r2 = Std.Mem.tmeFlag r1) (h : AtomicAccOK r1 acc) :
    AtomicAccOK r2 acc := by
  rcases h with ⟨hel, hss, a, htx, b⟩
  exact ⟨by rw [h1]; exact hel, by rw [h2]; exact hss, a, by rw [h3]; exact htx, b⟩

/-! ### `acc*0` builder lemmas -/

private theorem accEL_ok (priv : Bool) (r : Model.Regs) :
    Std.Mem.accEL priv r = r.PSTATE.EL ∨ Std.Mem.accEL priv r = Model.EL0 := by
  cases priv
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem accGPR0_read (nt priv tc : Bool) (D : Model.AccessDescriptor) (r : Model.Regs) :
    ReadAccOK r (Std.Mem.accGPR0 .MemOp_LOAD nt priv tc D r) := by
  refine ⟨Or.inl rfl, rfl, rfl, rfl, rfl, accEL_ok priv r, Or.inl rfl, Or.inl rfl,
    rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem accGPR0_readP (nt priv tc : Bool) (D : Model.AccessDescriptor) (r : Model.Regs) :
    ReadPAccOK r (Std.Mem.accGPR0 .MemOp_LOAD nt priv tc D r) := by
  refine ⟨⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl,
    accEL_ok priv r, Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem accGPR0_write (nt priv tc : Bool) (D : Model.AccessDescriptor) (r : Model.Regs) :
    WriteAccOK r (Std.Mem.accGPR0 .MemOp_STORE nt priv tc D r) := by
  refine ⟨accEL_ok priv r, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => Or.inl rfl⟩⟩

theorem accGPR0_writeP (nt priv tc : Bool) (D : Model.AccessDescriptor) (r : Model.Regs) :
    WritePAccOK r (Std.Mem.accGPR0 .MemOp_STORE nt priv tc D r) := by
  refine ⟨accEL_ok priv r, Or.inl rfl, rfl, Or.inl rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem accASIMD0_read (nt tc : Bool) (D : Model.AccessDescriptor) (r : Model.Regs) :
    ReadAccOK r (Std.Mem.accASIMD0 .MemOp_LOAD nt tc D r) := by
  refine ⟨Or.inr rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    rfl, rfl, rfl, rfl, rfl, fun h => False.elim (Bool.false_ne_true h)⟩

theorem accASIMD0_write (nt tc : Bool) (D : Model.AccessDescriptor) (r : Model.Regs) :
    WriteAccOK r (Std.Mem.accASIMD0 .MemOp_STORE nt tc D r) := by
  refine ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h)⟩⟩

theorem accAcqRel0_read (tc : Bool) (D : Model.AccessDescriptor) (r : Model.Regs) :
    ReadAccOK r (Std.Mem.accAcqRel0 .MemOp_LOAD tc D r) := by
  refine ⟨Or.inl rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem accAcqRel0_write (tc : Bool) (D : Model.AccessDescriptor) (r : Model.Regs) :
    WriteAccOK r (Std.Mem.accAcqRel0 .MemOp_STORE tc D r) := by
  refine ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => Or.inl rfl⟩⟩

theorem accLOR0_read (tc : Bool) (D : Model.AccessDescriptor) (r : Model.Regs) :
    ReadAccOK r (Std.Mem.accLOR0 .MemOp_LOAD tc D r) := by
  refine ⟨Or.inl rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem accLOR0_write (tc : Bool) (D : Model.AccessDescriptor) (r : Model.Regs) :
    WriteAccOK r (Std.Mem.accLOR0 .MemOp_STORE tc D r) := by
  refine ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => Or.inl rfl⟩⟩

theorem accLDAcqPC0_read (tc : Bool) (D : Model.AccessDescriptor) (r : Model.Regs) :
    ReadAccOK r (Std.Mem.accLDAcqPC0 tc D r) := by
  refine ⟨Or.inl rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem accExLDST0_read (ar tc : Bool) (D : Model.AccessDescriptor) (r : Model.Regs) :
    ReadAccOK r (Std.Mem.accExLDST0 .MemOp_LOAD ar tc D r) := by
  refine ⟨Or.inl rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem accExLDST0_write (ar tc : Bool) (D : Model.AccessDescriptor) (r : Model.Regs) :
    WriteAccOK r (Std.Mem.accExLDST0 .MemOp_STORE ar tc D r) := by
  refine ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => Or.inl rfl⟩⟩

theorem accAtomicOp0_atomic (op : Model.MemAtomicOp) (acq rel tc : Bool)
    (D : Model.AccessDescriptor) (r : Model.Regs) :
    AtomicAccOK r (Std.Mem.accAtomicOp0 op acq rel tc D r) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### `CensusEncQV2` lemmas for memory calls -/

theorem cq_read (s : State) (addr : BitVec 64) (n : Nat) (acc : Model.AccessDescriptor)
    (hn : BytesOK n) (hacc : ReadAccOK s.regs acc) :
    CensusEncQV2 s (.mem (.read addr n acc)) :=
  ⟨fun _ => ⟨hn, hacc⟩, trivial⟩

theorem cq_readP (s : State) (addr : BitVec 64) (n : Nat) (acc : Model.AccessDescriptor)
    (pair : Bool) (hn : BytesOK n) (hp : pair = true → PairBytesOK n)
    (hacc : ReadPAccOK s.regs acc) :
    CensusEncQV2 s (.mem (.readP addr n acc pair)) :=
  ⟨fun _ => ⟨hn, hp, hacc⟩, trivial⟩

theorem cq_write (s : State) (addr : BitVec 64) (n : Nat) (acc : Model.AccessDescriptor)
    (v : BitVec (n * 8)) (hn : BytesOK n) (hacc : WriteAccOK s.regs acc) :
    CensusEncQV2 s (.mem (.write addr n acc v)) :=
  ⟨fun _ => ⟨hn, hacc⟩, trivial⟩

theorem cq_writeP (s : State) (addr : BitVec 64) (n : Nat) (acc : Model.AccessDescriptor)
    (v : BitVec (n * 8)) (hn : BytesOK n) (hp : PairBytesOK n)
    (hacc : WritePAccOK s.regs acc) :
    CensusEncQV2 s (.mem (.writeP addr n acc true v)) := by
  rcases hacc with ⟨hel, hss, hat, htx, hnf, hff, hls, hta, ha32, hw, hr, ha, hrcw,
    hex, hacq, hpc, hrel⟩
  refine ⟨fun _ => ⟨hn, hel, hss, Or.inl hat, htx, hnf, hff, hls, hta, ha32, hw, hr, ha, hrcw,
    fun _ => hat, fun _ => hp, fun _ => ⟨hat, hex⟩, fun _ => ⟨hacq, hpc, hrel⟩,
    fun h => False.elim (Bool.false_ne_true (hex.symm.trans h)), rfl⟩, trivial⟩

theorem cq_atomic {k : Nat} (s : State) (addr : BitVec 64) (cmp v : BitVec k)
    (acc : Model.AccessDescriptor) (hk : ∃ n, k = 8 * n ∧ BytesOK n)
    (hacc : AtomicAccOK s.regs acc) :
    CensusEncQV2 s (.mem (.atomic addr cmp v acc)) := by
  rcases hacc with ⟨hel, hss, hat, htx, hnf, hff, hls, hta, ha32, ha, hrcw, hr, hw, hex⟩
  exact ⟨fun _ => ⟨hel, hss, hat, htx, hnf, hff, hls, hta, ha32, ha, hrcw, hk, hr, hw, hex⟩,
    trivial⟩

/-! ### `CA` wrappers for `Mem.Call` preserving `ReadAccOK` / `WriteAccOK` -/

theorem ca_memRead [hM : IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {addr : BitVec 64} {n : Nat} {acc : Model.AccessDescriptor} {k : BitVec (n * 8) → Prog}
    (hn : BytesOK n) (hk : ∀ v, CA (fun r => ReadAccOK r acc) (k v)) :
    CA (fun r => ReadAccOK r acc) (.call (fun _ => .mem (.read addr n acc)) k) := by
  refine ca_call (fun s hs => cq_read s addr n acc hn hs) fun v => ?_
  refine ca_mono (fun r ⟨s, t, hs, hrun, hr⟩ => ?_) (hk v)
  have ⟨h1, h2, h3⟩ := accInputs_eq (hM.memRead_ok_accInputs addr n acc s v t hrun)
  rw [← hr]
  exact readAccOK_of_accInputs h1 h2 h3 hs

theorem ca_memWrite [hM : IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {addr : BitVec 64} {n : Nat} {acc : Model.AccessDescriptor} {v : BitVec (n * 8)}
    {k : Unit → Prog} (hn : BytesOK n)
    (hk : ∀ u, CA (fun r => WriteAccOK r acc) (k u)) :
    CA (fun r => WriteAccOK r acc) (.call (fun _ => .mem (.write addr n acc v)) k) := by
  refine ca_call (fun s hs => cq_write s addr n acc v hn hs) fun u => ?_
  refine ca_mono (fun r ⟨s, t, hs, hrun, hr⟩ => ?_) (hk u)
  have ⟨h1, h2, h3⟩ := accInputs_eq (hM.memSet_ok_accInputs addr n acc v s u t hrun)
  rw [← hr]
  exact writeAccOK_of_accInputs h1 h2 h3 hs

theorem ca_setExclusive [hM : IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {addr : BitVec 64} {sz : Int} {acc : Model.AccessDescriptor} {k : Unit → Prog}
    (hsz : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8 ∨ sz = 16)
    (hk : ∀ u, CA (fun r => ReadAccOK r acc) (k u)) :
    CA (fun r => ReadAccOK r acc) (.call (fun _ => .mem (.setExclusive addr sz)) k) := by
  refine ca_call (fun s _ => cq_setExclusive s addr sz hsz) fun u => ?_
  refine ca_mono (fun r ⟨s, t, hs, hrun, hr⟩ => ?_) (hk u)
  have ⟨h1, h2, h3⟩ := accInputs_eq (hM.setExclusive_ok_accInputs addr sz s u t hrun)
  rw [← hr]
  exact readAccOK_of_accInputs h1 h2 h3 hs

theorem ca_exclusivePass [hM : IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {addr : BitVec 64} {sz : Int} {acc : Model.AccessDescriptor} {k : Bool → Prog}
    (hsz : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8 ∨ sz = 16)
    (hk : ∀ b, CA (fun r => WriteAccOK r acc) (k b)) :
    CA (fun r => WriteAccOK r acc) (.call (fun _ => .mem (.exclusivePass addr sz)) k) := by
  refine ca_call (fun s _ => cq_exclusivePass s addr sz hsz) fun b => ?_
  refine ca_mono (fun r ⟨s, t, hs, hrun, hr⟩ => ?_) (hk b)
  have ⟨h1, h2, h3⟩ := accInputs_eq (hM.exclusivePass_ok_accInputs addr sz s b t hrun)
  rw [← hr]
  exact writeAccOK_of_accInputs h1 h2 h3 hs

/-! ### `CA` wrappers for `acc*Prog` and `loadVectorThen` / `storeVectorThen` -/

theorem ca_accGPRProg_load {nt priv tc : Bool} {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => ReadAccOK r acc) (k acc)) :
    CA0 (Std.Mem.accGPRProg .MemOp_LOAD nt priv tc k) :=
  choose fun D => skip (ca0_of_ca (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by rw [← heq]; exact accGPR0_read nt priv tc D r) (hk acc)))

theorem ca_accGPRProg_readP {nt priv tc : Bool} {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => ReadPAccOK r acc ∧ ReadAccOK r acc) (k acc)) :
    CA0 (Std.Mem.accGPRProg .MemOp_LOAD nt priv tc k) :=
  choose fun D => skip (ca0_of_ca (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by
      rw [← heq]; exact ⟨accGPR0_readP nt priv tc D r, accGPR0_read nt priv tc D r⟩) (hk acc)))

theorem ca_accGPRProg_store {nt priv tc : Bool} {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => WriteAccOK r acc) (k acc)) :
    CA0 (Std.Mem.accGPRProg .MemOp_STORE nt priv tc k) :=
  choose fun D => skip (ca0_of_ca (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by rw [← heq]; exact accGPR0_write nt priv tc D r) (hk acc)))

theorem ca_accGPRProg_writeP {nt priv tc : Bool} {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => WritePAccOK r acc ∧ WriteAccOK r acc) (k acc)) :
    CA0 (Std.Mem.accGPRProg .MemOp_STORE nt priv tc k) :=
  choose fun D => skip (ca0_of_ca (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by
      rw [← heq]; exact ⟨accGPR0_writeP nt priv tc D r, accGPR0_write nt priv tc D r⟩) (hk acc)))

theorem ca_accASIMDProg_load {nt tc : Bool} {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => ReadAccOK r acc) (k acc)) :
    CA0 (Std.Mem.accASIMDProg .MemOp_LOAD nt tc k) :=
  choose fun D => skip (ca0_of_ca (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by rw [← heq]; exact accASIMD0_read nt tc D r) (hk acc)))

theorem ca_accASIMDProg_store {nt tc : Bool} {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => WriteAccOK r acc) (k acc)) :
    CA0 (Std.Mem.accASIMDProg .MemOp_STORE nt tc k) :=
  choose fun D => skip (ca0_of_ca (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by rw [← heq]; exact accASIMD0_write nt tc D r) (hk acc)))

theorem ca_accAcqRelProg_load {tc : Bool} {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => ReadAccOK r acc) (k acc)) :
    CA0 (Std.Mem.accAcqRelProg .MemOp_LOAD tc k) :=
  choose fun D => skip (ca0_of_ca (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by rw [← heq]; exact accAcqRel0_read tc D r) (hk acc)))

theorem ca_accAcqRelProg_store {tc : Bool} {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => WriteAccOK r acc) (k acc)) :
    CA0 (Std.Mem.accAcqRelProg .MemOp_STORE tc k) :=
  choose fun D => skip (ca0_of_ca (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by rw [← heq]; exact accAcqRel0_write tc D r) (hk acc)))

theorem ca_accLORProg_load {tc : Bool} {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => ReadAccOK r acc) (k acc)) :
    CA0 (Std.Mem.accLORProg .MemOp_LOAD tc k) :=
  choose fun D => skip (ca0_of_ca (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by rw [← heq]; exact accLOR0_read tc D r) (hk acc)))

theorem ca_accLORProg_store {tc : Bool} {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => WriteAccOK r acc) (k acc)) :
    CA0 (Std.Mem.accLORProg .MemOp_STORE tc k) :=
  choose fun D => skip (ca0_of_ca (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by rw [← heq]; exact accLOR0_write tc D r) (hk acc)))

theorem ca_accLDAcqPCProg {tc : Bool} {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => ReadAccOK r acc) (k acc)) :
    CA0 (Std.Mem.accLDAcqPCProg tc k) :=
  choose fun D => skip (ca0_of_ca (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by rw [← heq]; exact accLDAcqPC0_read tc D r) (hk acc)))

theorem ca_accExLDSTProg_load {ar tc : Bool} {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => ReadAccOK r acc) (k acc)) :
    CA0 (Std.Mem.accExLDSTProg .MemOp_LOAD ar tc k) :=
  choose fun D => skip (ca0_of_ca (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by rw [← heq]; exact accExLDST0_read ar tc D r) (hk acc)))

theorem ca_accExLDSTProg_store {ar tc : Bool} {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => WriteAccOK r acc) (k acc)) :
    CA0 (Std.Mem.accExLDSTProg .MemOp_STORE ar tc k) :=
  choose fun D => skip (ca0_of_ca (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by rw [← heq]; exact accExLDST0_write ar tc D r) (hk acc)))

theorem ca_accAtomicOpProg {op : Model.MemAtomicOp} {acq rel tc : Bool}
    {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => AtomicAccOK r acc) (k acc)) :
    CA0 (Std.Mem.accAtomicOpProg op acq rel tc k) :=
  choose fun D => skip (ca0_of_ca (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by rw [← heq]; exact accAtomicOp0_atomic op acq rel tc D r)
      (hk acc)))

theorem ca_loadVectorThen [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop}
    (size : Impl.LdstKit.VectorTransferSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : Model.AccessDescriptor) (k : Prog)
    (hacc : ∀ r, G r → ReadAccOK r acc) (hk : CA0 k) :
    CA G (Impl.LdstKit.loadVectorThen size rt addr acc k) :=
  ca_mono hacc (by
    unfold Impl.LdstKit.loadVectorThen
    exact ca_memRead (vectorTransferSize_bytesOK size) fun _ =>
      ca_of_ca0 (thenProg (Heads.writeV rt _) hk))

theorem ca_storeVectorThen [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop}
    (size : Impl.LdstKit.VectorTransferSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : Model.AccessDescriptor) (k : Prog)
    (hacc : ∀ r, G r → WriteAccOK r acc) (hk : CA0 k) :
    CA G (Impl.LdstKit.storeVectorThen size rt addr acc k) :=
  ca_mono hacc (by
    unfold Impl.LdstKit.storeVectorThen
    exact ca_peek fun _ =>
      ca_memWrite (vectorTransferSize_bytesOK size) fun _ => ca_of_ca0 hk)

@[expose] def AccOK (memop : Model.MemOp) (r : Model.Regs) (acc : Model.AccessDescriptor) : Prop :=
  match memop with
  | .MemOp_LOAD => ReadAccOK r acc
  | .MemOp_STORE => WriteAccOK r acc
  | _ => True

@[expose, reducible] def AccGPROK (memop : Model.MemOp) (r : Model.Regs)
    (acc : Model.AccessDescriptor) : Prop :=
  match memop with
  | .MemOp_LOAD => ReadPAccOK r acc ∧ ReadAccOK r acc
  | .MemOp_STORE => WritePAccOK r acc ∧ WriteAccOK r acc
  | _ => True

theorem ca_accASIMDProg {G : Model.Regs → Prop} {memop : Model.MemOp} {nt tc : Bool}
    {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => AccOK memop r acc) (k acc)) :
    CA G (Std.Mem.accASIMDProg memop nt tc k) :=
  ca_choose fun D => ca_skip (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by
      rw [← heq]
      cases memop with
      | MemOp_LOAD => exact accASIMD0_read nt tc D r
      | MemOp_STORE => exact accASIMD0_write nt tc D r
      | MemOp_PREFETCH => exact trivial) (hk acc))

theorem ca_accGPRProg {G : Model.Regs → Prop} {memop : Model.MemOp} {nt priv tc : Bool}
    {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => AccGPROK memop r acc) (k acc)) :
    CA G (Std.Mem.accGPRProg memop nt priv tc k) :=
  ca_choose fun D => ca_skip (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by
      rw [← heq]
      cases memop with
      | MemOp_LOAD => exact ⟨accGPR0_readP nt priv tc D r, accGPR0_read nt priv tc D r⟩
      | MemOp_STORE => exact ⟨accGPR0_writeP nt priv tc D r, accGPR0_write nt priv tc D r⟩
      | MemOp_PREFETCH => exact trivial) (hk acc))

theorem ca_accAcqRelProg {G : Model.Regs → Prop} {memop : Model.MemOp} {tc : Bool}
    {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => AccOK memop r acc) (k acc)) :
    CA G (Std.Mem.accAcqRelProg memop tc k) :=
  ca_choose fun D => ca_skip (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by
      rw [← heq]
      cases memop with
      | MemOp_LOAD => exact accAcqRel0_read tc D r
      | MemOp_STORE => exact accAcqRel0_write tc D r
      | MemOp_PREFETCH => exact trivial) (hk acc))

theorem ca_accLORProg {G : Model.Regs → Prop} {memop : Model.MemOp} {tc : Bool}
    {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => AccOK memop r acc) (k acc)) :
    CA G (Std.Mem.accLORProg memop tc k) :=
  ca_choose fun D => ca_skip (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by
      rw [← heq]
      cases memop with
      | MemOp_LOAD => exact accLOR0_read tc D r
      | MemOp_STORE => exact accLOR0_write tc D r
      | MemOp_PREFETCH => exact trivial) (hk acc))

theorem ca_accLDAcqPCProg_G {G : Model.Regs → Prop} {tc : Bool}
    {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => ReadAccOK r acc) (k acc)) :
    CA G (Std.Mem.accLDAcqPCProg tc k) :=
  ca_choose fun D => ca_skip (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by rw [← heq]; exact accLDAcqPC0_read tc D r) (hk acc))

theorem ca_accExLDSTProg {G : Model.Regs → Prop} {memop : Model.MemOp} {ar tc : Bool}
    {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => AccOK memop r acc) (k acc)) :
    CA G (Std.Mem.accExLDSTProg memop ar tc k) :=
  ca_choose fun D => ca_skip (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by
      rw [← heq]
      cases memop with
      | MemOp_LOAD => exact accExLDST0_read ar tc D r
      | MemOp_STORE => exact accExLDST0_write ar tc D r
      | MemOp_PREFETCH => exact trivial) (hk acc))

theorem ca_accAtomicOpProg_G {G : Model.Regs → Prop} {op : Model.MemAtomicOp}
    {acq rel tc : Bool} {k : Model.AccessDescriptor → Prog}
    (hk : ∀ acc, CA (fun r => AtomicAccOK r acc) (k acc)) :
    CA G (Std.Mem.accAtomicOpProg op acq rel tc k) :=
  ca_choose fun D => ca_skip (ca_peek_guard fun acc =>
    ca_mono (fun r ⟨_, heq⟩ => by rw [← heq]; exact accAtomicOp0_atomic op acq rel tc D r)
      (hk acc))

/-! ### Guard-polymorphic `Mem.Call` rules for `ca_walk` -/

theorem ca_memRead_G [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop} {addr : BitVec 64} {n : Nat} {acc : Model.AccessDescriptor}
    {k : BitVec (n * 8) → Prog} (hn : BytesOK n) (hacc : ∀ r, G r → ReadAccOK r acc)
    (hk : ∀ v, CA (fun r => ReadAccOK r acc) (k v)) :
    CA G (.call (fun _ => .mem (.read addr n acc)) k) :=
  ca_mono hacc (ca_memRead hn hk)

theorem ca_memReadP_G {G : Model.Regs → Prop} {addr : BitVec 64} {n : Nat}
    {acc : Model.AccessDescriptor} {pair : Bool} {k : BitVec (n * 8) → Prog}
    (hn : BytesOK n) (hp : pair = true → PairBytesOK n) (hacc : ∀ r, G r → ReadPAccOK r acc)
    (hk : ∀ v, CA0 (k v)) :
    CA G (.call (fun _ => .mem (.readP addr n acc pair)) k) :=
  ca_call (fun s hs => cq_readP s addr n acc pair hn hp (hacc s.regs hs))
    fun v => ca_of_ca0 (hk v)

theorem ca_memWrite_G [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop} {addr : BitVec 64} {n : Nat} {acc : Model.AccessDescriptor}
    {v : BitVec (n * 8)} {k : Unit → Prog} (hn : BytesOK n)
    (hacc : ∀ r, G r → WriteAccOK r acc) (hk : ∀ u, CA (fun r => WriteAccOK r acc) (k u)) :
    CA G (.call (fun _ => .mem (.write addr n acc v)) k) :=
  ca_mono hacc (ca_memWrite hn hk)

theorem ca_memWriteP_G {G : Model.Regs → Prop} {addr : BitVec 64} {n : Nat}
    {acc : Model.AccessDescriptor} {v : BitVec (n * 8)} {k : Unit → Prog}
    (hn : BytesOK n) (hp : PairBytesOK n) (hacc : ∀ r, G r → WritePAccOK r acc)
    (hk : ∀ u, CA0 (k u)) :
    CA G (.call (fun _ => .mem (.writeP addr n acc true v)) k) :=
  ca_call (fun s hs => cq_writeP s addr n acc v hn hp (hacc s.regs hs))
    fun u => ca_of_ca0 (hk u)

theorem ca_memAtomic_G {G : Model.Regs → Prop} {m : Nat} {addr : BitVec 64}
    {cmp v : BitVec m} {acc : Model.AccessDescriptor} {k : BitVec m → Prog}
    (hm : ∃ n, m = 8 * n ∧ BytesOK n) (hacc : ∀ r, G r → AtomicAccOK r acc)
    (hk : ∀ r, CA0 (k r)) :
    CA G (.call (fun _ => .mem (.atomic addr cmp v acc)) k) :=
  ca_call (fun s hs => cq_atomic s addr cmp v acc hm (hacc s.regs hs))
    fun r => ca_of_ca0 (hk r)

theorem ca_setExclusive_G [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop} {addr : BitVec 64} {sz : Int} {acc : Model.AccessDescriptor}
    {k : Unit → Prog} (hsz : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8 ∨ sz = 16)
    (hacc : ∀ r, G r → ReadAccOK r acc) (hk : ∀ u, CA (fun r => ReadAccOK r acc) (k u)) :
    CA G (.call (fun _ => .mem (.setExclusive addr sz)) k) :=
  ca_mono hacc (ca_setExclusive hsz hk)

theorem ca_exclusivePass_G [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop} {addr : BitVec 64} {sz : Int} {acc : Model.AccessDescriptor}
    {k : Bool → Prog} (hsz : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8 ∨ sz = 16)
    (hacc : ∀ r, G r → WriteAccOK r acc) (hk : ∀ b, CA (fun r => WriteAccOK r acc) (k b)) :
    CA G (.call (fun _ => .mem (.exclusivePass addr sz)) k) :=
  ca_mono hacc (ca_exclusivePass hsz hk)

theorem cq_alignAbort_read (s : State) (va : BitVec 64) (acc : Model.AccessDescriptor)
    (h : ReadAccOK s.regs acc) : CensusEncQV2 s (.exc (.alignmentAbort va acc)) := by
  rcases h with ⟨hat, _, _, _, _, _, _, _, _, _, hls, _, _, _⟩
  refine ⟨fun _ => Or.inl ⟨hls, ?_⟩, trivial⟩
  rcases hat with h | h <;> rw [h] <;> decide

theorem cq_alignAbort_write (s : State) (va : BitVec 64) (acc : Model.AccessDescriptor)
    (h : WriteAccOK s.regs acc) : CensusEncQV2 s (.exc (.alignmentAbort va acc)) := by
  rcases h with ⟨_, _, hat, _, _, _, hls, _⟩
  refine ⟨fun _ => Or.inl ⟨hls, ?_⟩, trivial⟩
  rcases hat with h | h <;> rw [h] <;> decide

theorem ca_alignAbort_read [hM : IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop} {va : BitVec 64} {acc : Model.AccessDescriptor} {k : Unit → Prog}
    (hacc : ∀ r, G r → ReadAccOK r acc) (hk : ∀ u, CA (fun r => ReadAccOK r acc) (k u)) :
    CA G (.call (fun _ => .exc (.alignmentAbort va acc)) k) := by
  refine ca_mono hacc (ca_call (fun s hs => cq_alignAbort_read s va acc hs) fun u => ?_)
  refine ca_mono (fun r ⟨s, t, hs, hrun, hr⟩ => ?_) (hk u)
  have ⟨h1, h2, h3⟩ := accInputs_eq (hM.alignmentAbort_ok_accInputs va acc s u t hrun)
  rw [← hr]
  exact readAccOK_of_accInputs h1 h2 h3 hs

theorem ca_alignAbort_write [hM : IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop} {va : BitVec 64} {acc : Model.AccessDescriptor} {k : Unit → Prog}
    (hacc : ∀ r, G r → WriteAccOK r acc) (hk : ∀ u, CA (fun r => WriteAccOK r acc) (k u)) :
    CA G (.call (fun _ => .exc (.alignmentAbort va acc)) k) := by
  refine ca_mono hacc (ca_call (fun s hs => cq_alignAbort_write s va acc hs) fun u => ?_)
  refine ca_mono (fun r ⟨s, t, hs, hrun, hr⟩ => ?_) (hk u)
  have ⟨h1, h2, h3⟩ := accInputs_eq (hM.alignmentAbort_ok_accInputs va acc s u t hrun)
  rw [← hr]
  exact writeAccOK_of_accInputs h1 h2 h3 hs

theorem ca_pacAuth_read [hM : IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    {G : Model.Regs → Prop} {key : PacKey} {x y : BitVec 64} {c : Bool}
    {acc : Model.AccessDescriptor} {k : BitVec 64 → Prog}
    (hacc : ∀ r, G r → ReadAccOK r acc) (hk : ∀ v, CA (fun r => ReadAccOK r acc) (k v)) :
    CA G (.call (fun _ => .pac (.auth key x y c)) k) := by
  refine ca_mono hacc (ca_call (fun s _ => cq_pac s _) fun v => ?_)
  refine ca_mono (fun r ⟨s, t, hs, hrun, hr⟩ => ?_) (hk v)
  have hpres : S3CallsQ.accInputs t = S3CallsQ.accInputs s := by
    cases key with
    | ia => exact hM.authIA_ok_accInputs x y c s v t hrun
    | ib => exact hM.authIB_ok_accInputs x y c s v t hrun
    | da => exact hM.authDA_ok_accInputs x y c s v t hrun
    | db => exact hM.authDB_ok_accInputs x y c s v t hrun
  have ⟨h1, h2, h3⟩ := accInputs_eq hpres
  rw [← hr]
  exact readAccOK_of_accInputs h1 h2 h3 hs

theorem ca_thenProg_closed (G : Model.Regs → Prop) (k : Prog) :
    Impl.SimdControlFacts.ControlClosed (fun p => CA G (Impl.Prog.thenProg p k)) :=
  ⟨fun ht he => ca_test (ca_mono (fun _ h => h.1) ht) (ca_mono (fun _ h => h.1) he),
   fun h => ca_bump h⟩

theorem ca_thenWriteV_read {n : Nat} (rt : Fin 32) (f : Model.Regs → BitVec n)
    {acc : Model.AccessDescriptor} {k : Prog}
    (hk : CA (fun r => ReadAccOK r acc) k) :
    CA (fun r => ReadAccOK r acc) (Impl.Prog.thenProg (Impl.SimdReg.writeV rt f) k) := by
  have cl := ca_thenProg_closed (fun r => ReadAccOK r acc) k
  have store_ok : ∀ (v : State → BitVec n) (vl : Model.Regs → Int),
      CA (fun r => ReadAccOK r acc)
        (Impl.Prog.thenProg (Impl.SimdReg.storeWith rt v vl) k) := by
    intro v vl
    unfold Impl.SimdReg.storeWith Impl.Prog.thenProg
    refine ca_choose fun _ => ca_setRegs (ca_mono (fun r ⟨s, hs, hr⟩ => ?_) hk)
    rw [hr]
    exact readAccOK_of_accInputs rfl rfl rfl hs
  unfold Impl.SimdReg.writeV
  exact cl.test
    (Impl.SimdControlFacts.lengthSetup cl true
      (Impl.SimdControlFacts.askEnabled cl fun _ => store_ok _ _))
    (Impl.SimdControlFacts.lengthSetup cl false
      (Impl.SimdControlFacts.askEnabled cl fun _ => store_ok _ _))

end
end IsaWitness.Forms.Kit.CallArgs.Mem
