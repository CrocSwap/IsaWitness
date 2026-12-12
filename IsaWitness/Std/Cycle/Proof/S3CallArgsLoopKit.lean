module
public import IsaWitness.Std.Cycle.Proof.S3CallArgsLoop
public import IsaWitness.Std.Cycle.Proof.S3CallsQLSKit
public import IsaWitness.Std.Kit.LoadStore.SIMDStructureLoop
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

/-! # SIMD structure loops under the descriptor-input invariant (decision 239)

The element accesses inside a SIMD structure loop use the access descriptor peeked before the loop. Their
`ExcArgsOK` condition (`PartTakenQ`) depends on the call state's registers only through `inR`: `PSTATE.EL`,
`Mem.security0` and `Mem.tmeFlag`. The loop is checked under `InputsOf G`, the states whose `inR` equals that of
some state admitted by the loop-entry guard `G`. Memory calls keep it (`S3CallsQ.memCall_ok_accInputs`), and so do
vector register writes, which only write `_Z`. Each in-loop call then reduces to the same call condition under `G`
(`LaneCallsOK`, `TransferCallsOK`), which the census closers prove at the loop head.
-/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

namespace IsaWitness.Std.Cycle.Proof.S3CallArgsLoop
set_option autoImplicit false
set_option maxHeartbeats 400000

/-! ## Descriptor inputs, guard preservation and sequencing -/

public section

/-- The registers' descriptor inputs (`PSTATE.EL`, `Mem.security0`, `Mem.tmeFlag`). -/
@[expose] def inR (r : Regs) : BitVec 2 × SecurityState × Bool := (r.PSTATE.EL, Mem.security0 r, Mem.tmeFlag r)

/-- Every register write and every successful call keeps `Gi`. -/
@[expose] def Pres (Gi : Regs → Prop) : Prog → Prop
  | .done => True
  | .setRegs g _ _ k => (∀ s : State, Gi s.regs → Gi (g s s.regs)) ∧ Pres Gi k
  | .bump _ k => Pres Gi k
  | .skip _ k => Pres Gi k
  | .peek _ k => ∀ v, Pres Gi (k v)
  | .choose _ _ k => ∀ v, Pres Gi (k v)
  | .test _ t e => Pres Gi t ∧ Pres Gi e
  | .call c k => (∀ (s t : State) v, Gi s.regs → (c s).run s = .ok v t → Gi t.regs) ∧ ∀ v, Pres Gi (k v)
  | .raise _ => True

/-- Sequencing under an invariant: the continuation is checked under `Gi` instead of `True`. -/
theorem ca_thenPres (Gi : Regs → Prop) (q : Prog) (hq : q.CallArgs ExcArgsOK Gi) :
    ∀ (p : Prog), Pres Gi p → ∀ {G : Regs → Prop}, (∀ r, G r → Gi r) → p.CallArgs ExcArgsOK G →
      (p.thenProg q).CallArgs ExcArgsOK G := by
  intro p
  induction p with
  | done => intro _ G hG _; exact ca_mono _ hG hq
  | setRegs g fp fr k ih =>
    intro hP G hG h; simp only [Prog.thenProg, Prog.CallArgs] at h ⊢
    exact ih hP.2 (fun r ⟨s, hs, hr⟩ => hr ▸ hP.1 s (hG _ hs)) h
  | bump site k ih => intro hP G hG h; simp only [Prog.thenProg, Prog.CallArgs] at h ⊢; exact ih hP hG h
  | skip ks k ih => intro hP G hG h; simp only [Prog.thenProg, Prog.CallArgs] at h ⊢; exact ih hP hG h
  | peek f k ih =>
    intro hP G hG h; simp only [Prog.thenProg, Prog.CallArgs] at h ⊢
    exact fun v => ih v (hP v) (fun r hr => hG r hr.1) (h v)
  | choose site u k ih =>
    intro hP G hG h; simp only [Prog.thenProg, Prog.CallArgs] at h ⊢
    exact fun v => ih v (hP v) hG (h v)
  | test c t e iht ihe =>
    intro hP G hG h; simp only [Prog.thenProg, Prog.CallArgs] at h ⊢
    exact ⟨iht hP.1 (fun r hr => hG r hr.1) h.1, ihe hP.2 (fun r hr => hG r hr.1) h.2⟩
  | call c k ih =>
    intro hP G hG h; simp only [Prog.thenProg, Prog.CallArgs] at h ⊢
    exact ⟨h.1, fun v => ih v (hP.2 v) (fun r ⟨s, t, hs, hrun, ht⟩ => ht ▸ hP.1 s t v (hG _ hs) hrun) (h.2 v)⟩
  | raise e => intro _ G _ _; simp only [Prog.thenProg, Prog.CallArgs]

/-- The descriptor-input invariant of an entry guard `G`. -/
@[expose] def InputsOf (G : Regs → Prop) (r : Regs) : Prop := ∃ r0 : Regs, G r0 ∧ inR r0 = inR r

theorem inputsOf_of {G : Regs → Prop} {r : Regs} (h : G r) : InputsOf G r := ⟨r, h, rfl⟩

theorem inputsOf_mem {G : Regs → Prop} {α : Type} {m : Mem.Call α} (hk : S3CallsQ.OkFramed m) {s t : State} {v : α}
    (hs : InputsOf G s.regs) (h : (Call.mem m).run s = .ok v t) : InputsOf G t.regs := by
  obtain ⟨u, hu, he⟩ := hs
  have hf := S3CallsQ.memCall_ok_accInputs hk h
  refine ⟨u, hu, he.trans ?_⟩
  simp only [S3CallsQ.accInputs] at hf
  simp only [inR]; exact hf.symm

/-- `PartTakenQ` of a memory read depends on the call state only through its descriptor inputs. -/
theorem excArgs_read_transfer {s u : State} {a a' : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (h : ExcArgsOK s (.mem (.read a n acc))) (e : inR s.regs = inR u.regs) :
    ExcArgsOK u (.mem (.read a' n acc)) := by
  simp only [inR, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  simp only [ExcArgsOK, PartTakenQ] at h ⊢
  rw [← e1, ← e2, ← e3]; exact h

/-- The same for a memory write (the address and the value do not matter either). -/
theorem excArgs_write_transfer {s u : State} {a a' : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {x : BitVec (n * 8)} {x' : BitVec (n * 8)}
    (h : ExcArgsOK s (.mem (.write a n acc x))) (e : inR s.regs = inR u.regs) :
    ExcArgsOK u (.mem (.write a' n acc x')) := by
  simp only [inR, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  simp only [ExcArgsOK, PartTakenQ] at h ⊢
  rw [← e1, ← e2, ← e3]; exact h

end

/-! ## Register writes keep the invariant -/

public section

theorem inR_updateZ (i : Fin 32) (v : BitVec 2048) (r : Regs) : inR (SimdReg.updateZ i v r) = inR r := rfl

variable {Gi : Regs → Prop}

theorem pres_bumps_iff (l : List Nat) (k : Prog) : Pres Gi (BtiStep.bumps l k) ↔ Pres Gi k := by
  induction l with
  | nil => exact Iff.rfl
  | cons a l ih => exact ih

theorem inputsOf_updateZ {G : Regs → Prop} (i : Fin 32) (v : BitVec 2048) (r : Regs) :
    InputsOf G (SimdReg.updateZ i v r) ↔ InputsOf G r := by
  simp only [InputsOf, inR_updateZ]

theorem pres_askEL2 (k : Bool → Prog) (h : ∀ b, Pres Gi (k b)) : Pres Gi (SimdAccess.askEL2 k) := by
  simp [SimdAccess.askEL2, SimdAccess.testRegs, Pres, pres_bumps_iff, h]

theorem pres_askHost (k : Bool → Prog) (h : ∀ b, Pres Gi (k b)) : Pres Gi (SimdAccess.askHost k) := by
  simp [SimdAccess.askHost, SimdAccess.askEL2, SimdAccess.testRegs, Pres, pres_bumps_iff, h]

theorem pres_askEL0Mode (k : Bool → Prog) (h : ∀ b, Pres Gi (k b)) : Pres Gi (VectorEnable.askEL0Mode k) := by
  simp [VectorEnable.askEL0Mode, SimdAccess.testRegs, Pres, pres_bumps_iff, h]

theorem pres_queryMode (stream : Bool) (k : Bool → Prog) (h : ∀ b, Pres Gi (k b)) :
    Pres Gi (VectorEnable.queryMode stream k) := by
  simp only [VectorEnable.queryMode, Pres]
  refine pres_askEL0Mode _ (fun a32 => ?_)
  cases a32 <;> simp only [Bool.false_eq_true, ↓reduceIte, h]
  refine pres_askHost _ (fun host => ?_)
  have h3 := pres_askEL2 (Gi := Gi) (fun active =>
      if active = true then SimdAccess.testRegs (VectorEnable.el2Blocked stream) (k false)
        (SimdAccess.testRegs (fun r => SimdAccess.hasEL3 r && VectorEnable.el3Blocked stream r) (k false) (k true))
      else SimdAccess.testRegs (fun r => SimdAccess.hasEL3 r && VectorEnable.el3Blocked stream r) (k false) (k true))
    (fun b => by cases b <;> simp [SimdAccess.testRegs, Pres, h])
  cases host <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> first | exact h3 | exact ⟨h false, h3⟩

theorem pres_askEnabled (k : Bool → Prog) (h : ∀ b, Pres Gi (k b)) : Pres Gi (VectorEnable.askEnabled k) := by
  simp [VectorEnable.askEnabled, SimdAccess.testRegs, Pres, pres_queryMode _ _ h, h]

theorem pres_lengthSetup (stream : Bool) (p : Prog) (h : Pres Gi p) : Pres Gi (SimdLength.lengthSetup stream p) := by
  simp only [SimdLength.lengthSetup, Pres]
  exact pres_askHost _ (fun _ => pres_askHost _ (fun host => by
    cases host <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> first | exact h | exact pres_askEL2 _ (fun _ => h)))

theorem pres_storeWith {G : Regs → Prop} {n : Nat} (i : Fin 32) (value : State → BitVec n) (vlen : Regs → Int) :
    Pres (InputsOf G) (SimdReg.storeWith i value vlen) := by
  simp [SimdReg.storeWith, Pres, inputsOf_updateZ]

theorem pres_writeV {G : Regs → Prop} {n : Nat} (i : Fin 32) (value : Regs → BitVec n) :
    Pres (InputsOf G) (SimdReg.writeV i value) := by
  simp only [SimdReg.writeV, SimdAccess.testRegs, Pres]
  exact ⟨pres_lengthSetup _ _ (pres_askEnabled _ fun _ => pres_storeWith _ _ _),
    pres_lengthSetup _ _ (pres_askEnabled _ fun _ => pres_storeWith _ _ _)⟩

end

/-! ## Element accesses -/

public section

/-- A vector register write makes no call. -/
theorem ca_writeV {n : Nat} (i : Fin 32) (value : Regs → BitVec n) {G : Regs → Prop} :
    (SimdReg.writeV i value).CallArgs ExcArgsOK G :=
  ca_mono _ (fun _ _ => trivial) (by unfold SimdReg.writeV; ca_wrap)

/-- An element load under the descriptor-input invariant of an entry guard that admits the read. -/
theorem ca_loadLane {G : Regs → Prop} (sz : LdstKit.StructureSize) (e : Nat) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) (next : Prog)
    (hR : ∀ s : State, G s.regs → ∀ a, ExcArgsOK s (.mem (.read a sz.lane.bytes acc)))
    (hn : next.CallArgs ExcArgsOK (InputsOf G)) :
    (LdstKit.loadStructureLane sz e rt addr acc next).CallArgs ExcArgsOK (InputsOf G) := by
  unfold LdstKit.loadStructureLane
  refine Prog.CallArgs.peek fun current => Prog.CallArgs.call (fun s hs => ?_) (fun lane => ?_)
  · obtain ⟨⟨r0, h0, e0⟩, _⟩ := hs
    exact excArgs_read_transfer (s := { s with regs := r0 }) (hR { s with regs := r0 } h0 addr) e0
  · exact ca_thenPres (InputsOf G) next hn _ (pres_writeV _ _)
      (fun r ⟨s, t, hs, hrun, ht⟩ => ht ▸ inputsOf_mem (m := .read addr sz.lane.bytes acc) trivial hs.1 hrun)
      (ca_writeV _ _)

/-- An element store, likewise. -/
theorem ca_storeLane {G : Regs → Prop} (sz : LdstKit.StructureSize) (e : Nat) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) (next : Prog)
    (hW : ∀ s : State, G s.regs → ∀ a x, ExcArgsOK s (.mem (.write a sz.lane.bytes acc x)))
    (hn : next.CallArgs ExcArgsOK (InputsOf G)) :
    (LdstKit.storeStructureLane sz e rt addr acc next).CallArgs ExcArgsOK (InputsOf G) := by
  unfold LdstKit.storeStructureLane
  refine Prog.CallArgs.peek fun current => Prog.CallArgs.call (fun s hs => ?_) (fun _ => ?_)
  · obtain ⟨⟨r0, h0, e0⟩, _⟩ := hs
    exact excArgs_write_transfer (s := { s with regs := r0 }) (hW { s with regs := r0 } h0 addr 0) e0
  · exact ca_mono _ (fun r ⟨s, t, hs, hrun, ht⟩ => ht ▸ inputsOf_mem (m := .write addr sz.lane.bytes acc (LdstKit.structureElemRead sz e current)) trivial hs.1 hrun) hn

end

/-! ## Loop entry rules -/

public section

variable {G : Regs → Prop} (sz : LdstKit.StructureSize) (load : Bool) (base : BitVec 64) (acc : AccessDescriptor)

/-- The call conditions an entry guard must admit for the element accesses of a structure transfer. -/
@[expose] def LaneCallsOK (G : Regs → Prop) (sz : LdstKit.StructureSize) (load : Bool) (acc : AccessDescriptor) : Prop :=
  (load = true → ∀ s : State, G s.regs → ∀ a, ExcArgsOK s (.mem (.read a sz.lane.bytes acc))) ∧
  (load = false → ∀ s : State, G s.regs → ∀ a x, ExcArgsOK s (.mem (.write a sz.lane.bytes acc x)))

theorem ca_elementProg (h : LaneCallsOK G sz load acc) (e : Nat) (a : LdstKit.StructureCursor)
    (k : LdstKit.StructureCursor → Prog) (hk : ∀ v, (k v).CallArgs ExcArgsOK (InputsOf G)) :
    (LdstKit.elementProg sz load base acc e a k).CallArgs ExcArgsOK (InputsOf G) := by
  unfold LdstKit.elementProg
  cases load
  · exact ca_storeLane sz e a.2 (base + a.1) acc _ (h.2 rfl) (hk _)
  · exact ca_loadLane sz e a.2 (base + a.1) acc _ (h.1 rfl) (hk _)

theorem ca_structureRegisters (h : LaneCallsOK G sz load acc) (count e : Nat) (a : LdstKit.StructureCursor)
    (k : LdstKit.StructureCursor → Prog) (hk : ∀ v, (k v).CallArgs ExcArgsOK (InputsOf G)) :
    (LdstKit.structureRegisters sz load base acc count e a k).CallArgs ExcArgsOK (InputsOf G) :=
  ca_programInv (InputsOf G) count _ a k (fun _ a' k' hk' => ca_elementProg sz load base acc h e a' k' hk') hk

theorem ca_structureElements (h : LaneCallsOK G sz load acc) (registers : Nat) (rt : Fin 32) (offset : BitVec 64)
    (k : BitVec 64 → Prog) (hk : ∀ v, (k v).CallArgs ExcArgsOK (InputsOf G)) :
    (LdstKit.structureElements sz load base acc registers rt offset k).CallArgs ExcArgsOK (InputsOf G) :=
  ca_programInv (InputsOf G) sz.elements _ offset k
    (fun e a rest hrest => ca_structureRegisters sz load base acc h registers e (a, rt) _ (fun c => hrest c.1)) hk

theorem ca_structureTransfers (h : LaneCallsOK G sz load acc) (shape : LdstKit.StructureShape) (rt : Fin 32)
    (offset : BitVec 64) (k : BitVec 64 → Prog) (hk : ∀ v, (k v).CallArgs ExcArgsOK (InputsOf G)) :
    (LdstKit.structureTransfers sz shape load base acc rt offset k).CallArgs ExcArgsOK (InputsOf G) :=
  ca_programInv (InputsOf G) shape.repeats _ offset k
    (fun r a rest hrest => ca_structureElements sz load base acc h shape.registers _ a rest hrest) hk

/-- **Entry rule**: a structure transfer under the entry guard `G` that admits its element accesses; the
continuation is checked under the descriptor-input invariant `InputsOf G`. -/
theorem ca_structureTransfersG (h : LaneCallsOK G sz load acc) (shape : LdstKit.StructureShape) (rt : Fin 32)
    (offset : BitVec 64) (k : BitVec 64 → Prog) (hk : ∀ v, (k v).CallArgs ExcArgsOK (InputsOf G)) :
    (LdstKit.structureTransfers sz shape load base acc rt offset k).CallArgs ExcArgsOK G :=
  ca_mono _ (fun _ hr => inputsOf_of hr) (ca_structureTransfers sz load base acc h shape rt offset k hk)

/-- Entry rule at `structureElements`. -/
theorem ca_structureElementsG (h : LaneCallsOK G sz load acc) (registers : Nat) (rt : Fin 32) (offset : BitVec 64)
    (k : BitVec 64 → Prog) (hk : ∀ v, (k v).CallArgs ExcArgsOK (InputsOf G)) :
    (LdstKit.structureElements sz load base acc registers rt offset k).CallArgs ExcArgsOK G :=
  ca_mono _ (fun _ hr => inputsOf_of hr) (ca_structureElements sz load base acc h registers rt offset k hk)

/-- Entry rule at `structureRegisters`. -/
theorem ca_structureRegistersG (h : LaneCallsOK G sz load acc) (count e : Nat) (a : LdstKit.StructureCursor)
    (k : LdstKit.StructureCursor → Prog) (hk : ∀ v, (k v).CallArgs ExcArgsOK (InputsOf G)) :
    (LdstKit.structureRegisters sz load base acc count e a k).CallArgs ExcArgsOK G :=
  ca_mono _ (fun _ hr => inputsOf_of hr) (ca_structureRegisters sz load base acc h count e a k hk)

/-! ### Single-structure loops (`transferLoopProg`: lane and replicate formats) -/

theorem ca_replicateProgN (rt : Fin 32) (addr : BitVec 64) (next : Prog)
    (hR : ∀ s : State, G s.regs → ∀ a, ExcArgsOK s (.mem (.read a sz.lane.bytes acc)))
    (hn : next.CallArgs ExcArgsOK (InputsOf G)) :
    (LdstKit.replicateProgN sz rt addr acc next).CallArgs ExcArgsOK (InputsOf G) := by
  unfold LdstKit.replicateProgN
  refine Prog.CallArgs.call (fun s hs => ?_) (fun lane => ?_)
  · obtain ⟨r0, h0, e0⟩ := hs
    exact excArgs_read_transfer (s := { s with regs := r0 }) (hR { s with regs := r0 } h0 addr) e0
  · exact ca_thenPres (InputsOf G) next hn _ (pres_writeV _ _)
      (fun r ⟨s, t, hs, hrun, ht⟩ => ht ▸ inputsOf_mem (m := .read addr sz.lane.bytes acc) trivial hs hrun)
      (ca_writeV _ _)

/-- Which element accesses a single-structure format makes. -/
@[expose] def TransferCallsOK (G : Regs → Prop) (load : Bool) (format : LdstKit.SingleStructureFormat load)
    (acc : AccessDescriptor) : Prop :=
  match format with
  | .lane width _ => LaneCallsOK G ⟨true, width⟩ load acc
  | .replicate sz => LaneCallsOK G sz true acc

/-- **Entry rule** at `transferLoopProg`. -/
theorem ca_transferLoopProgG (selem : Nat) (format : LdstKit.SingleStructureFormat load) (rt : Fin 32)
    (h : TransferCallsOK G load format acc) (finish : BitVec 64 → Prog)
    (hf : ∀ v, (finish v).CallArgs ExcArgsOK (InputsOf G)) :
    (LdstKit.transferLoopProg selem load format rt base acc finish).CallArgs ExcArgsOK G := by
  refine ca_mono _ (fun _ hr => inputsOf_of hr) ?_
  cases format with
  | lane width index =>
    unfold LdstKit.transferLoopProg
    refine ca_programInv (InputsOf G) selem _ _ _ (fun _ st k hk => ?_) (fun st => hf st.1)
    unfold LdstKit.laneStepProg
    cases load
    · exact ca_storeLane _ _ st.2 (base + st.1) acc _ (h.2 rfl) (hk _)
    · exact ca_loadLane _ _ st.2 (base + st.1) acc _ (h.1 rfl) (hk _)
  | replicate sz =>
    unfold LdstKit.transferLoopProg
    exact ca_programInv (InputsOf G) selem _ _ _
      (fun _ st k hk => ca_replicateProgN sz acc st.2 (base + st.1) _ (h.1 rfl) (hk _)) (fun st => hf st.1)

end

end IsaWitness.Std.Cycle.Proof.S3CallArgsLoop
