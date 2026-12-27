/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunStoreFrame
public import IsaWitness.Release.Export.TwoRunKitLoadExact
public import IsaWitness.Base.Tools.Export.InstructionFacts.STwoRun
public import IsaWitness.Forms.Interface.STwoRunE
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Alg
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.Release.Export.TwoRunBridge

/-! Exact execution of unsigned-offset scalar loads, including the state entering the memory call. -/
open IsaWitness.Release.Export.SvebM1b (run_setRegs run_test)
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.ScalarLoad
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.Export.KitStore IsaWitness.Release.Export.KitLoad IsaWitness.Release.Export.KitStoreExact IsaWitness.Release.Export.KitTwoRunStep
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

open IsaWitness.Forms
open IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore
open IsaWitness.Release.Export.SvebM1b

structure Op where
  form : Form
  data : FormData form
  fields : data.Fields
  exec : IsaWitness.Forms.Impl.BtiStep.ExecSpec data.Fields
  dsz : Nat
  rn : BitVec 5
  rt : BitVec 5
  offset : BitVec 64
  base : rn.toNat ≠ 31
  k1 : Nat
  k2 : Nat
  k3 : Nat
  cases_eq : data.cases = IsaWitness.Forms.Impl.BtiStep.cases exec form.seeIndex [k1,k2,k3]
  shape : exec.prog fields = IsaWitness.Forms.Impl.LdstKit.loadUProg dsz 64 false rn rt offset

def n (x : Op) := IsaWitness.Forms.Impl.LdstKit.dbytes x.dsz
def word (x : Op) := x.data.encode x.fields
def seen (x : Op) (s : State) : State :=
  skipState [x.k1,x.k2,x.k3] {s with regs := Register.SEE.set x.form.seeIndex s.regs}
def start (x : Op) (s : State) := before (seen x s)
def addr (x : Op) (s : State) := IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.rn (seen x s).regs + x.offset
def desc (x : Op) (s : State) (D : AccessDescriptor) :=
  IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D (seen x s).regs
def finish (x : Op) (v : BitVec (n x * 8)) (u : State) : State :=
  {u with regs := loadRegs x.rt (IsaWitness.Forms.Impl.LdstKit.loadVal x.dsz 64 false
    (Sail.BitVec.castWidth v)) u.regs}

def Backed (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) : Prop :=
  ∃ c, InScope s va acc c ∧
    ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome

def ReadEvents : Prop :=
  ∀ {L : Lab} {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor},
    Low L s t → WalkCongr.WalkRegsEqHDE s.regs t.regs →
    LoadReady L.pubMem s → LoadReady L.pubMem t →
    Backed s va n acc → Backed t va n acc → DataLoadAcc acc →
    acc.acctype = .AccessType_GPR → (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) →
    isAligned va n = true →
    ∃ a x b y, (Mem.Call.read va n acc).run s = .ok a x ∧
      (Mem.Call.read va n acc).run t = .ok b y ∧ x.regs = s.regs ∧ y.regs = t.regs ∧
      x.choiceState = y.choiceState ∧ x.choiceOcc = y.choiceOcc ∧
      (∀ pa, L.pubMem pa → x.mem.get? pa = y.mem.get? pa) ∧
      SameObs eraseValue s x t y

structure Ready (x : Op) (s : State) : Prop where
  user : UserReady x.form s
  off : Debug.Off s
  bti : btiFault (seen x s) = false
  align : isAligned (addr x s) (n x) = true
  size : n x = 1 ∨ n x = 2 ∨ n x = 4 ∨ n x = 8
  read : ∀ D, Backed (start x s) (addr x s) (n x) (desc x s D)

theorem execute {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    {x : Op} (hv : FormValid x.data Q V) {s : State} (h : Ready x s) {D : AccessDescriptor}
    (draw : drawn (seen x s) D) {a : BitVec (n x * 8)} {u : State}
    (run : (Mem.Call.read (addr x s) (n x) (desc x s D)).run (start x s) = .ok a u) :
    (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s =
        .ok () (finish x a u) := by
  obtain ⟨c,hc,ctx⟩ := hv.covers s h.user
  have st := hv.step
  unfold FormData.Step at st
  have dec : (__DecodeA64 (real := Rat) s.regs._PC.toNat (word x) : SailM Unit) s =
      (c.prog Rat x.fields).run s := by
    split at st <;> exact st c hc Rat x.fields _ s h.user ctx
  have body := IsaWitness.Release.Export.KitLoadExact.loadU_run x.dsz 64 false x.rn x.rt x.offset x.base (seen x s) D draw a u run
  have out : (c.prog Rat x.fields).run s = .ok () (finish x a u) := by
    rw [x.cases_eq] at hc
    have hp := btiCaseProg_cases x.exec x.form.seeIndex [x.k1,x.k2,x.k3] Rat x.fields c hc
    rcases hp with hp|hp
    · rw [hp,x.shape]
      exact body
    · rw [hp,x.shape]
      unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix
      rw [run_setRegs]
      change (Prog.test btiFault _ _).run (seen x s) = _
      rw [run_test,h.bti]
      exact body
  rw [Decode.decodeExecute_eq_of_noSee _ s h.off (by rw [dec,out]; trivial)]
  exact dec.trans out

end IsaWitness.Release.TwoRun.ScalarLoad
end
