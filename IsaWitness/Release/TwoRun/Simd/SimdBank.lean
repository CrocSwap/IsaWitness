/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSimdSteps
public import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Model.BtiStep
public import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Model.Run
public import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Model.SimdAccess

/-! The low 128 bits of each Z register form the Advanced SIMD bank.
No assertion about higher scalable bits is needed for the base PCS. -/
@[expose] public noncomputable section
namespace IsaWitness.Std.Simd
open IsaWitness.Std
open Sail ArmFull
set_option autoImplicit false

abbrev Bank := Fin 32 → BitVec 128

def bank (s : State) : Bank := fun i => (s.regs._Z[i]).extractLsb' 0 128

def read (v : Bank) (r : BitVec 5) : BitVec 128 := v r.toFin

def put (v : Bank) (r : BitVec 5) (x : BitVec 128) : Bank :=
  fun i => if i = r.toFin then x else v i

@[simp] theorem read_put (v : Bank) (r : BitVec 5) (x : BitVec 128) :
    read (put v r x) r = x := by simp [read, put]

theorem read_other (v : Bank) {r j : BitVec 5} (ne : j ≠ r) (x : BitVec 128) :
    read (put v r x) j = read v j := by
  have h : j.toFin ≠ r.toFin := fun e => ne (BitVec.eq_of_toNat_eq (congrArg Fin.val e))
  exact ite_eq_right h

def lane (width : Nat) (x : BitVec 128) (i : Fin (128 / width)) : BitVec width :=
  x.extractLsb' (width * i.val) width

theorem bumpsMem (ks : List Nat) (s : State) : (BtiStep.bumpsState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih _

open IsaWitness.Std.SimdAccess

/-- Bit 31 (FA64) of a streaming mode control register. -/
def fa64 (b : Bank_BitVec_64) (r : Regs) : Bool := (r.bank_BitVec_64 b).extractLsb 31 31 != 0#1

/-- EL0 can execute Advanced SIMD and FP instructions: no exception level traps them, and the processor is not in
streaming mode, or all A64 instructions are allowed there (FA64). -/
structure Enabled (s : State) : Prop where
  el1 : hostAt s.regs = false → el1FpenDisabled s.regs = false
  el2 : el2At s.regs = true → el2TrapUsesFpen s.regs = true → el2TrapFpenDisabled s.regs = false
  tfp : el2At s.regs = true → el2TrapUsesFpen s.regs = false → el2TrapTfp s.regs = false
  el3 : (hasEL3 s.regs && el3TrapEnabled s.regs) = false
  full : streaming s.regs = true → featureAt s.regs .FEAT_SME_FA64 = true ∧
    (hostAt s.regs || fa64 .SMCR_EL1 s.regs) = true ∧
    (!(el2At s.regs && !fa64 .SMCR_EL2 s.regs)) = true ∧
    (!hasEL3 s.regs || fa64 .SMCR_EL3 s.regs) = true

theorem Enabled.of_regs {s t : State} (h : Enabled s) (eq : t.regs = s.regs) : Enabled t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [eq]
  · exact h.el1
  · exact h.el2
  · exact h.tfp
  · exact h.el3
  · exact h.full

/-- `p` continues as `q` after unused draws: registers and memory are those of `s`. -/
def Reaches (p q : Prog) (s : State) : Prop :=
  ∃ u, p.run s = q.run u ∧ u.regs = s.regs ∧ u.mem = s.mem

theorem Reaches.trans {p q r : Prog} {s : State} (h : Reaches p q s)
    (k : ∀ u : State, u.regs = s.regs → Reaches q r u) : Reaches p r s := by
  obtain ⟨u, e, er, em⟩ := h
  obtain ⟨v, f, fr, fm⟩ := k u er
  exact ⟨v, e.trans f, fr.trans er, fm.trans em⟩

private theorem draws {p q : Prog} {s : State} (ks : List Nat)
    (h : p.run s = q.run (BtiStep.bumpsState ks s)) : Reaches p q s :=
  ⟨_, h, IsaWitness.Std.BtiStep.bumpsState_regs ks s, bumpsMem ks s⟩

private theorem taken {c : Regs → Bool} {p q : Prog} {s : State}
    (h : c s.regs = true) : Reaches (testRegs c p q) p s := by
  refine ⟨s, ?_, rfl, rfl⟩
  unfold testRegs
  rw [IsaWitness.Std.Prog.run_test, h]
  rfl

private theorem skipped {c : Regs → Bool} {p q : Prog} {s : State}
    (h : c s.regs = false) : Reaches (testRegs c p q) q s := by
  refine ⟨s, ?_, rfl, rfl⟩
  unfold testRegs
  rw [IsaWitness.Std.Prog.run_test, h]
  rfl

private theorem host {k : Bool → Prog} (s : State) :
    Reaches (askHost k) (k (hostAt s.regs)) s :=
  draws _ (IsaWitness.Std.SimdAccess.askHost_run k s)

private theorem el2 {k : Bool → Prog} (s : State) :
    Reaches (askEL2 k) (k (el2At s.regs)) s :=
  draws _ (IsaWitness.Std.SimdAccess.askEL2_run k s)

private theorem noTrap3 (p : Prog) (s : State) (h : Enabled s) : Reaches (checkEL3 p) p s := by
  have e := skipped (c := fun r => hasEL3 r && el3TrapEnabled r)
    (p := testRegs el3TrapUndefined (.raise (fun _ => .Error_Undefined ())) (fpTrap 0b11#2))
    (q := p) h.el3
  exact e

private theorem cptr (p : Prog) (s : State) (h : Enabled s) : Reaches (checkCptr p) p s := by
  refine (el2 (k := afterEL2Query p) s).trans fun u hu => ?_
  have hn := h.of_regs hu
  cases he : el2At s.regs with
  | false => exact noTrap3 p u hn
  | true =>
    have he' : el2At u.regs = true := by rw [hu]; exact he
    cases uses : el2TrapUsesFpen u.regs with
    | false =>
      refine (skipped (c := el2TrapUsesFpen) uses).trans fun v hv => ?_
      have hm := hn.of_regs hv
      refine (skipped (c := el2TrapTfp) ?_).trans fun w hw => noTrap3 p w (hm.of_regs hw)
      rw [hv]; exact hn.tfp he' uses
    | true =>
      refine (taken (c := el2TrapUsesFpen) uses).trans fun v hv => ?_
      have hm := hn.of_regs hv
      refine (draws (q := testRegs el2TrapFpenDisabled (fpTrap 0b10#2) (checkEL3 p)) [2416]
        (IsaWitness.Std.Prog.run_bump _ _ _)).trans fun w hw => ?_
      have ho := hm.of_regs hw
      refine (skipped (c := el2TrapFpenDisabled) ?_).trans
        fun x hx => noTrap3 p x (ho.of_regs hx)
      rw [hw, hv]; exact hn.el2 he' uses

theorem Enabled.checkFpen {s : State} (h : Enabled s) (p : Prog) :
    ∃ u, (SimdAccess.checkFpen p).run s = p.run u ∧ u.regs = s.regs ∧ u.mem = s.mem := by
  suffices Reaches (SimdAccess.checkFpen p) p s from this
  unfold SimdAccess.checkFpen
  refine (host s).trans fun u hu => ?_
  have hn := h.of_regs hu
  cases hh : hostAt s.regs with
  | true => exact cptr p u hn
  | false =>
    refine (draws (q := testRegs el1FpenDisabled (fpTrap 0b01#2) (checkCptr p)) [2417]
      (IsaWitness.Std.Prog.run_bump _ _ _)).trans fun v hv => ?_
    have hm := hn.of_regs hv
    refine (skipped (c := el1FpenDisabled) ?_).trans
      fun w hw => cptr p w (hm.of_regs hw)
    rw [hv]; exact hn.el1 (by rw [hu]; exact hh)

/-- `askFullA64` with its three register bits spelled out. -/
private def askFull (k : Bool → Prog) : Prog :=
  testRegs (fun r => featureAt r .FEAT_SME_FA64)
    (askHost fun host =>
      if host then
        askEL2 fun enabled => if enabled then
          testRegs (fa64 .SMCR_EL2) (testRegs (fun r => !hasEL3 r || fa64 .SMCR_EL3 r) (k true)
            (k false)) (k false)
          else testRegs (fun r => !hasEL3 r || fa64 .SMCR_EL3 r) (k true) (k false)
      else testRegs (fa64 .SMCR_EL1)
        (askEL2 fun enabled => if enabled then
          testRegs (fa64 .SMCR_EL2) (testRegs (fun r => !hasEL3 r || fa64 .SMCR_EL3 r) (k true)
            (k false)) (k false)
          else testRegs (fun r => !hasEL3 r || fa64 .SMCR_EL3 r) (k true) (k false)) (k false))
    (k false)

private theorem askFull_eq (k : Bool → Prog) : askFullA64 k = askFull k := rfl

private theorem fullTail (k : Bool → Prog) (s : State)
    (h2 : (!(el2At s.regs && !fa64 .SMCR_EL2 s.regs)) = true)
    (h3 : (!hasEL3 s.regs || fa64 .SMCR_EL3 s.regs) = true) :
    Reaches (askEL2 fun enabled => if enabled then
      testRegs (fa64 .SMCR_EL2) (testRegs (fun r => !hasEL3 r || fa64 .SMCR_EL3 r) (k true)
        (k false)) (k false)
      else testRegs (fun r => !hasEL3 r || fa64 .SMCR_EL3 r) (k true) (k false)) (k true) s := by
  have last : ∀ u : State, u.regs = s.regs → Reaches
      (testRegs (fun r => !hasEL3 r || fa64 .SMCR_EL3 r) (k true) (k false)) (k true) u := by
    intro u hu
    exact taken (c := fun r => !hasEL3 r || fa64 .SMCR_EL3 r) (by rw [hu]; exact h3)
  refine (el2 s).trans fun u hu => ?_
  cases he : el2At s.regs with
  | false => exact last u hu
  | true =>
    have bit : fa64 .SMCR_EL2 u.regs = true := by rw [hu]; simpa [he] using h2
    exact (taken (c := fa64 .SMCR_EL2) bit).trans fun v hv => last v (hv.trans hu)

private theorem fullRun (k : Bool → Prog) (s : State)
    (hf : featureAt s.regs .FEAT_SME_FA64 = true)
    (h1 : (hostAt s.regs || fa64 .SMCR_EL1 s.regs) = true)
    (h2 : (!(el2At s.regs && !fa64 .SMCR_EL2 s.regs)) = true)
    (h3 : (!hasEL3 s.regs || fa64 .SMCR_EL3 s.regs) = true) :
    Reaches (askFullA64 k) (k true) s := by
  rw [askFull_eq]
  unfold askFull
  refine (taken (c := fun r => featureAt r .FEAT_SME_FA64) hf).trans fun w hw => ?_
  refine (host w).trans fun x hx => ?_
  have ex : x.regs = s.regs := hx.trans hw
  have t2 : ∀ y : State, y.regs = s.regs → _ := fun y hy =>
    fullTail k y (by rw [hy]; exact h2) (by rw [hy]; exact h3)
  rw [hw]
  cases hh : hostAt s.regs with
  | true =>
    simp only [↓reduceIte]
    exact t2 x ex
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have bit : fa64 .SMCR_EL1 x.regs = true := by
      rw [hh, Bool.false_or] at h1
      rw [ex]; exact h1
    exact (taken (c := fa64 .SMCR_EL1) bit).trans fun y hy => t2 y (hy.trans ex)

theorem Enabled.checkAdvSimd {s : State} (h : Enabled s) (p : Prog) :
    ∃ u, (SimdAccess.checkAdvSimd p).run s = p.run u ∧ u.regs = s.regs ∧ u.mem = s.mem := by
  suffices Reaches (SimdAccess.checkAdvSimd p) p s from this
  refine Reaches.trans (q := checkStreaming p) (h.checkFpen _) fun u hu => ?_
  have hn := h.of_regs hu
  unfold checkStreaming
  cases hs : streaming u.regs with
  | false => exact skipped hs
  | true =>
    refine (taken hs).trans fun v hv => ?_
    obtain ⟨hf, h1, h2, h3⟩ := (hn.of_regs hv).full (by rw [hv]; exact hs)
    exact fullRun (fun full => if full then p else streamingTrap) v hf h1 h2 h3

theorem Enabled.see {s : State} (h : Enabled s) (m : State) (k : Int)
    (e : m.regs = Register.SEE.set k s.regs) : Enabled m := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [e]
  · exact h.el1
  · exact h.el2
  · exact h.tfp
  · exact h.el3
  · exact h.full

end IsaWitness.Std.Simd
end
