/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormsStepLoadStoreLitPref
public import IsaWitness.Release.Export.TwoRunNop

/-! PRFM with a fixed offset and with an index register: a prefetch reads and writes no memory and changes no general or vector register, no stack pointer
and no flag. The model may advance its draw counters and record a sample, which changes a register for profiling. Nothing is said about caches or time. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunPrfm
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms.Impl.Forms.LoadStore ArmFull
open IsaWitness.Forms.Impl.LdstKit (prefetchProg regPrefetchProg pbaseProg)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

def afterHint (r : Regs) : Regs :=
  if Register.SPESampleInFlight.get r then IsaWitness.Forms.Impl.LdstKit.speGPR r else r

/-- No body call, even a read. The model may advance draw counters and record a sample. -/
def Keeps (p : Prog) : Prop :=
  Prog.Calls [] p ∧ ∀ s : State, ∃ t, p.run s = .ok () t ∧ t.regs = afterHint s.regs ∧
    t.regs.gpr = s.regs.gpr ∧ t.regs._Z = s.regs._Z ∧ t.regs.PSTATE = s.regs.PSTATE ∧
    t.regs.SP_EL0 = s.regs.SP_EL0 ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events

theorem Keeps.idle {p : Prog} (k : Keeps p) (s : State)
    (h : Register.SPESampleInFlight.get s.regs = false) :
    ∃ t, p.run s = .ok () t ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  obtain ⟨t, run, regs, _, _, _, _, mem, _⟩ := k.2 s
  exact ⟨t, run, by rw [regs, afterHint, h]; rfl, mem⟩

theorem skipped (ks : List Nat) (s : State) :
    (skipState ks s).mem = s.mem ∧ (skipState ks s).tags = s.tags ∧
    (skipState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i _ ih => exact ih (bumpState i s)

theorem tailRun (s : State) :
    IsaWitness.Forms.Impl.LdstKit.speTail.run s =
      .ok () { s with regs := afterHint s.regs } := by
  unfold IsaWitness.Forms.Impl.LdstKit.speTail afterHint
  rw [IsaWitness.Std.Prog.run_test]
  split
  · rw [IsaWitness.Std.Prog.run_setRegs, IsaWitness.Std.Prog.run_done]
  · rw [IsaWitness.Std.Prog.run_done]

theorem prefetchKeeps (i j : Nat) (rn : BitVec 5) :
    Keeps (prefetchProg i j rn false) := by
  constructor
  · unfold prefetchProg IsaWitness.Forms.Impl.Mem.accGPRProg
    refine .bump (.bump (.choose fun _ => .skip (.peek fun _ => ?_)))
    unfold pbaseProg
    split <;> exact .peek fun _ => .bump (.test (.setRegs .done) .done)
  intro s
  unfold prefetchProg
  rw [IsaWitness.Std.Prog.run_bump, IsaWitness.Std.Prog.run_bump]
  let a := bumpState j (bumpState i s)
  let u := skipState (IsaWitness.Std.Mem.accSites a.regs) (bumpState 769 a)
  have run : (IsaWitness.Forms.Impl.Mem.accGPRProg .MemOp_PREFETCH false false false
      (fun _ => pbaseProg rn fun _ => .bump 2460 IsaWitness.Forms.Impl.LdstKit.speTail)).run a =
      IsaWitness.Forms.Impl.LdstKit.speTail.run (bumpState 2460 u) := by
    change (IsaWitness.Std.Mem.accGPRProg .MemOp_PREFETCH false false false
      (fun _ => pbaseProg rn fun _ => .bump 2460 IsaWitness.Forms.Impl.LdstKit.speTail)).run a = _
    rw [IsaWitness.Std.Mem.accGPRProg_run]
    unfold pbaseProg
    split <;> rw [IsaWitness.Std.Prog.run_peek, IsaWitness.Std.Prog.run_bump]
  have er : (bumpState 2460 u).regs = s.regs := IsaWitness.Std.skipState_regs _ (bumpState 769 a)
  obtain ⟨m, t, e⟩ := skipped (IsaWitness.Std.Mem.accSites a.regs) (bumpState 769 a)
  refine ⟨_, run.trans (tailRun _), congrArg afterHint er, ?_, ?_, ?_, ?_, m, t, e⟩
  all_goals
    dsimp only
    rw [er]
    unfold afterHint
    split <;> rfl

def immBody (f : PrfmImm.Fields) := prefetchProg 4678 4679 f.Rn false

theorem prfmImm_program {real : Type} [Sail.SailReal real] (f : PrfmImm.Fields) :
    ∀ c ∈ PrfmImm.data.cases, SvebM1b.BtiShape PrfmImm.form.seeIndex
      [4680, 4681, 4682] (immBody f) (c.prog real f) := by
  intro c h
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  cases h

theorem prfmImm_keeps (f : PrfmImm.Fields) : Keeps (immBody f) :=
  prefetchKeeps _ _ _

def regBody (f : PrfmReg.Fields) := regPrefetchProg f.Rn f.Rm false

theorem prfmReg_program {real : Type} [Sail.SailReal real] (f : PrfmReg.Fields) :
    ∀ c ∈ PrfmReg.data.cases, SvebM1b.BtiShape PrfmReg.form.seeIndex
      [4566, 4567, 4568] (regBody f) (c.prog real f) := by
  intro c h
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  cases h

theorem prfmReg_keeps (f : PrfmReg.Fields) : Keeps (regBody f) := by
  have k := prefetchKeeps 4546 4547 f.Rn
  constructor
  · exact .peek fun _ => .bump (.bump k.1)
  intro s
  unfold regBody regPrefetchProg IsaWitness.Forms.Impl.BtiStep.bumps
    IsaWitness.Forms.Impl.Forms.AddSubExtend.extendSites
  rw [IsaWitness.Std.Prog.run_peek, List.foldr_cons, List.foldr_cons, List.foldr_nil, IsaWitness.Std.Prog.run_bump, IsaWitness.Std.Prog.run_bump]
  exact k.2 (bumpState 2458 (bumpState 2457 s))

end IsaWitness.Release.Export.TwoRunPrfm
