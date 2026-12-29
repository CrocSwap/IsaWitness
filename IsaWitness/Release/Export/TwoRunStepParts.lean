/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunOrdered
public import IsaWitness.Release.Export.TwoRunStructure
public import IsaWitness.Release.Export.TwoRunReadPair
public import IsaWitness.Release.Export.TwoRunClz

/-! Parts of the steps for LDAR and LDAPR, DMB and ISB, loads with a sign, and LD1 to LD4 and ST1 to ST4: what a run of one instruction keeps
between two accesses to memory, the bytes and offsets of the parts, and what a write to a vector register leaves as it was. For one thread;
nothing is said about what another thread sees. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunStepParts
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.ModelIface.ModelFacts IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Forms.Impl
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
attribute [local instance] IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts

/-! ## State and barriers -/

private theorem restorePs (fp : Footprint) (a b : Regs)
    (h : ∀ l ∈ fp, ∀ r : Regs, (l.copy a r).PSTATE = r.PSTATE) :
    (Footprint.restore fp a b).PSTATE = b.PSTATE := by
  induction fp generalizing b with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (x.copy a b) (fun l hl => h l (.tail _ hl))).trans (h x (.head _) b)

/-- If `b` differs from `a` only in what a processor may change beside an instruction (`CycleAmbient`), PSTATE is the same. -/
theorem ambientPs {a b : Regs} (h : Footprint.restore CycleAmbient a b = a) :
    b.PSTATE = a.PSTATE := by
  have eq := restorePs CycleAmbient a b (by
    intro l hl r
    simp only [CycleAmbient, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  exact eq.symm.trans (congrArg Regs.PSTATE h)

/-- The barrier call changes no register. -/
theorem barrierFrame : CallFrames .barrier [] := by
  intro α c h s l _
  cases c
  case barrier =>
    exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl
  case mem x => cases x <;> cases h
  case exc x => cases x <;> cases h
  case sys x => cases x <;> cases h
  case userSys x => cases x <;> cases h
  all_goals cases h

open IsaWitness.Release.Export.SvebM1b (UserKeptV1) in
/-- The end of DMB or ISB, begun in `a`, with `u` the state before the body: the memory of `u`, the general registers of `a`, and all that a user program keeps. -/
def barrierEnd (a u b : State) : Prop :=
  b.mem = u.mem ∧ b.regs.gpr = a.regs.gpr ∧ UserKeptV1 a.regs b.regs

/-! ## Loads with acquire -/

section
open IsaWitness.Forms.Impl.Forms.LoadStore.Ordered IsaWitness.Release.Export.TwoRunOrdered
open IsaWitness.Release.Export.SvebM1b (BtiShape)

/-- One of LDAR, LDARB, LDARH and LDAPR with its fields: size of the access, size of the register, base and target. -/
structure Acquire where
  form : Form
  data : FormData form
  hdata : IsaWitness.Forms.Export.Inventory.fullData form = some data
  x : data.Fields
  sz : Nat
  rs : Nat
  rn : BitVec 5
  rt : BitVec 5
  rcpc : Bool
  shape : ∀ k ∈ data.cases, BtiShape form.seeIndex []
    (acquireBody rcpc sz rs rn rt) (k.prog Rat x)

def Acquire.ldar (x : LDAR.Fields) : Acquire :=
  ⟨LDAR.form, LDAR.data, rfl, x, LDAR.dsz x, LDAR.dsz x, x.Rn, x.Rt, false,
    IsaWitness.Release.Export.SvebM1b.btiCases_shapeG LDAR.execSpec _ [] x _ (ldar_program x) Rat⟩

def Acquire.ldarb (x : LDARB.Fields) : Acquire :=
  ⟨LDARB.form, LDARB.data, rfl, x, 8, 32, x.Rn, x.Rt, false,
    IsaWitness.Release.Export.SvebM1b.btiCases_shapeG LDARB.execSpec _ [] x _ (ldarb_program x) Rat⟩

def Acquire.ldarh (x : LDARH.Fields) : Acquire :=
  ⟨LDARH.form, LDARH.data, rfl, x, 16, 32, x.Rn, x.Rt, false,
    IsaWitness.Release.Export.SvebM1b.btiCases_shapeG LDARH.execSpec _ [] x _ (ldarh_program x) Rat⟩

def Acquire.ldapr (x : LDAPR.Fields) : Acquire :=
  ⟨LDAPR.form, LDAPR.data, rfl, x, (LDAPR.dsz x), (LDAPR.dsz x), x.Rn, x.Rt, true,
    IsaWitness.Release.Export.SvebM1b.btiCases_shapeG LDAPR.execSpec _ [] x _ (ldapr_program x) Rat⟩

end

/-! ## Loads with a sign -/

namespace SignedReads
open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf unalignedReadOk_of_normal)
open IsaWitness.Release.Export.KitLoad (plannedReadU_run)

/-- A user program reads the same bytes in `u` as in `s`, by the same translation, also after a first load. -/
structure Preserved (s u : State) : Prop where
  dis : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u
  bytes : ∀ q, el0ReadByte? u q = el0ReadByte? (seeReset s) q
  cfg : ∀ q, cfgAt u q = cfgAt (seeReset s) q

variable {s st : State} {va : BitVec 64} {d : BitVec 32} {acc : AccessDescriptor}

/-- `d` stands in the four bytes at `va`, and `st` can read them. -/
structure Word (s st : State) (va : BitVec 64) (d : BitVec 32) (acc : AccessDescriptor) : Prop where
  ready : IsaWitness.Std.Leak.ReadReady st va acc 4 false
  normal : ∀ i < 4, NormalLeaf st (va + BitVec.ofNat 64 i)
  bytes : ∀ i < 4, el0ReadByte? (seeReset s) (va + BitVec.ofNat 64 i) = some (d.extractLsb' (8 * i) 8)

/-- The load gives `d`, and a second word can still be read. -/
theorem Word.take (h : Word s st va d acc) (p : Preserved s st) :
    ∃ t, (Call.mem (Mem.Call.read va 4 acc)).run st = .ok d t ∧
      t.regs = st.regs ∧ Preserved s t ∧ ∀ vb e, Word s st vb e acc → Word s t vb e acc := by
  obtain ⟨got, t, hrun, post⟩ := plannedReadU_run h.ready
  have someAt : ∀ i < 4, (el0ReadByte? st (va + BitVec.ofNat 64 i)).isSome := fun i hi => by
    rw [p.bytes, h.bytes i hi]; rfl
  have seen := plannedRead_view post p.dis someAt
    (fun _ i hi => unalignedReadOk_of_normal (someAt i hi) (h.normal i hi))
  have eq : got = d := eq_of_bytes fun i hi => Option.some.inj
    ((seen i hi).symm.trans ((p.bytes _).trans (h.bytes i hi)))
  subst got
  obtain ⟨_, er, dis, normal, same⟩ :=
    IsaWitness.Release.Export.ReadPair.readReady_after_read h.ready h.ready p.dis (.inr ⟨rfl, hrun⟩)
  refine ⟨t, hrun, er, ⟨dis, fun q => (same q).trans (p.bytes q), fun q => ?_⟩, ?_⟩
  · exact (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only st t q er).trans (p.cfg q)
  · intro vb e h'
    exact ⟨(IsaWitness.Release.Export.ReadPair.readReady_after_read h.ready h'.ready p.dis (.inr ⟨rfl, hrun⟩)).1,
      fun i hi => normal _ (h'.normal i hi), h'.bytes⟩

end SignedReads

/-! ## Parts of LD1 to LD4 and ST1 to ST4 -/

namespace Structure
open IsaWitness.Forms.Impl.LdstKit IsaWitness.Release.Export.TwoRunStructure
open IsaWitness.Std.Simd (Bank)

/-- The bytes that a store writes for one part. The registers are those from before the instruction. -/
def partData (v : Bank) (sz : StructureSize) (p : Part) : BitVec (sz.lane.bytes * 8) :=
  structureElemRead sz (p.lane.getD 0) ((v p.reg).extractLsb' 0 sz.bits)

/-- The offset after `n` parts. -/
def skipParts (sz : StructureSize) (n : Nat) (off : BitVec 64) : BitVec 64 :=
  off + BitVec.ofNat 64 (n * sz.lane.bytes)

theorem skipParts_succ (sz : StructureSize) (n : Nat) (off : BitVec 64) :
    skipParts sz (n+1) off = skipParts sz n (advance sz off) := by
  unfold skipParts advance
  rw [IsaWitness.Std.Mem.Store.addInt_natCast, Nat.succ_mul, Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]

/-- `P` holds for the place of each of the `n` parts. -/
def grantsFor (P : BitVec 64 → Nat → Prop) (base : BitVec 64)
    (sz : StructureSize) (n : Nat) (off : BitVec 64) : Prop :=
  ∀ j < n, P (base + skipParts sz j off) sz.lane.bytes

/-- Part `j` of a block of `n` parts. -/
def chunks (sz : StructureSize) (n : Nat) (d : BitVec (n * sz.lane.bytes * 8))
    (j : Nat) := d.extractLsb' (8 * (j * sz.lane.bytes)) (sz.lane.bytes * 8)

/-- The step from one part to the next, as a number. -/
theorem strideEq (l : StructureLaneSize) :
    Sail.BitVec.addInt (0#64) (Int.ofNat l.bytes) = BitVec.ofNat 64 l.bytes := by
  cases l <;> rfl

end Structure

/-! ## Vector registers and later loads -/

section
open IsaWitness.Release.Export.S3RebuildCfg (rLocs rLocs_sub rebuildLocs)
open IsaWitness.Std.Simd (s1Same writeEnd writeRegs)
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_of_restore agree_refl)

/-- Writing a vector register changes none of `ls`, if no vector register is among them. -/
theorem vectorAgreement (r : Regs) (i : Fin 32) (z : BitVec 2048) (ls : List Loc)
    (apart : ∀ j : Fin 32, ∀ k ∈ ls, (Loc.z j).overlaps k = false) :
    Agree ls r (IsaWitness.Forms.Impl.SimdReg.updateZ i z r) := by
  apply agree_of_singletons
  intro k hk
  apply agree_of_restore (IsaWitness.Forms.Impl.SimdReg.updateZ_frames i z r)
  intro w hw
  rw [List.mem_singleton] at hw
  subst w
  exact apart i k hk

variable {st t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}

/-- What the state must keep so that a prepared load is still possible: it is ready for a cycle, and data is little-endian. -/
structure ReadControls (st : State) : Prop where
  ready : CycleExecReady st
  little : ∀ k, runVal (BigEndian k) st = some false

theorem ReadControls.move (h : ReadControls st) (ag : Agree rebuildLocs st.regs t.regs)
    (ready : CycleExecReady t) : ReadControls t :=
  ⟨ready, IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree (a := st) ag
    ⟨h.ready.1.user.el0, h.ready.1.user.aarch64, h.ready.1.user.noAArch32Above, h.ready.1.user.aa64el0⟩
    ⟨ready.1.user.el0, ready.1.user.aarch64, ready.1.user.noAArch32Above, ready.1.user.aa64el0⟩ h.little⟩

theorem ReadControls.same (h : ReadControls st) (hr : t.regs = st.regs) : ReadControls t := by
  apply h.move
  · rw [hr]
    exact agree_of_singletons fun _ _ => agree_refl
  · exact IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs hr h.ready

theorem ReadControls.written (h : ReadControls st) (i : Fin 32) {bits : Nat} (v : BitVec bits) :
    ReadControls (writeEnd i v st) ∧ Agree rebuildLocs st.regs (writeEnd i v st).regs := by
  obtain ⟨z, hz⟩ := writeRegs i v st
  have ag : Agree rebuildLocs st.regs (writeEnd i v st).regs := by
    rw [hz]
    exact vectorAgreement _ _ _ _ (by decide +kernel)
  refine ⟨h.move ag ?_, ag⟩
  have hk : Agree (S3Narrow.branchReads ++ readyEqLocs) st.regs (writeEnd i v st).regs := by
    rw [hz]
    exact vectorAgreement _ _ _ _ (by decide +kernel)
  have btt : BttNotReset (writeEnd i v st).regs := by
    rw [hz]
    exact h.ready.1.btt
  have changed := IsaWitness.Export.S3ExecSet.cycleExecReady_of_agree (s := st) (r := (writeEnd i v st).regs) hk btt h.ready
  exact IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs (s := { st with regs := (writeEnd i v st).regs }) rfl changed

theorem ReadControls.scope (h : ReadControls t) (ag : Agree rebuildLocs st.regs t.regs)
    (mem : t.mem = st.mem) {c : Cfg} (I : InScope st va acc c) : InScope t va acc c := by
  have ready := h.ready
  have cfg := (IsaWitness.Release.Export.S3RebuildCfg.cfgAt_of_agree (a := st) (b := t) ag va).trans I.cfg
  have hss : IsaWitness.Std.Mem.security0 t.regs = .SS_NonSecure := by
    unfold IsaWitness.Std.Mem.security0
    simp only [ready.2.1, ready.2.2.1, ready.2.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  refine ⟨cfg, I.el0, I.nonsecure, I.kind, I.plain, ?_, ready.1.user.el0, ready.1.user.aarch64,
    ready.1.user.aa64el0, ready.1.user.noAArch32Above, ?_, ready.1.off.speIdle,
    IsaWitness.ModelIface.Step.S3MemHelpers.Facts.el0_scope_debug
      ready.1.user ready.1.off ready.2.1 hss, ?_⟩
  · obtain ⟨_, F⟩ := IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts.cfgAt_facts cfg
    exact (s1Same F.v1 t).trans F.s1
  · rw [I.nonsecure]
    exact IsaWitness.Std.Leak.FetchND.V3.currentSecurity t ready hss
  · have mo : memOf t = memOf st := by unfold memOf; rw [mem]
    rw [mo, mem]
    exact I.descMem

theorem ReadControls.transport (h : ReadControls t) (ag : Agree rebuildLocs st.regs t.regs)
    (mem : t.mem = st.mem) (wr : IsaWitness.Std.Leak.ReadReady st va acc n false) :
    IsaWitness.Std.Leak.ReadReady t va acc n false := by
  obtain ⟨C, plan, I, A, P, size, pair, each, rp, ok, upd, _, align, low, top⟩ := wr
  have cfg := IsaWitness.Release.Export.S3RebuildCfg.cfgAt_of_agree (a := st) (b := t) ag
  have mo : memOf t = memOf st := by unfold memOf; rw [mem]
  have eF : ∀ f, featureAt t.regs f = featureAt st.regs f := fun f =>
    (featureAt_of_agree ag (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs])) f).symm
  have prem : Mem.Store.MemPremises t :=
    ⟨(eF .FEAT_LSE2).trans P.lse2, (eF .FEAT_MTE2).trans P.noMTE2,
      IsaWitness.Release.Export.S3RebuildCfg.noAlignCheck_of_agree ag I.execEL0 I.noA32 ⟨va, by rw [I.cfg]; rfl⟩ P.noAlignCheck⟩
  refine ⟨C, plan, h.scope ag mem I, A, prem, size, pair, fun i hi => h.scope ag mem (each i hi),
    ?_, ?_, ?_, h.little _, align, low, top⟩
  · simpa only [Mem.Store.readPlan, Mem.Store.readAt?, cfg, mo] using rp
  · refine ⟨ok.1, ok.2.1, ?_⟩
    simp only [cfg, mo]
    exact ok.2.2
  · rw [mem]
    exact upd

end

end IsaWitness.Release.Export.TwoRunStepParts
end
