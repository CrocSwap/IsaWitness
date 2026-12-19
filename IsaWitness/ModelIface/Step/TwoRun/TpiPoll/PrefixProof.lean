/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.TpiPoll.Prefix
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.Arch.Interface.Debug

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

@[expose] public section
namespace IsaWitness.ModelIface.Step.TwoRun.TpiPoll
variable [IsaWitness.ModelIface.Step.StepFacts]
set_option maxHeartbeats 3500000
set_option autoImplicit false
set_option maxRecDepth 24000

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem undefBool_regs (site : Nat) (s : State) :
    ∃ b u, (do let l ← occLabel site; undefined_bool_at l ()) s = .ok b u ∧ u.regs = s.regs := by
  have h1 : (occLabel site : SailM ChoiceLabel) s = .ok (nextLabel site s) (bumpState site s) := by
    simp [occLabel, PreSail.occLabel, nextLabel, bumpState, MonadStateOf.modifyGet, modifyGet,
      EStateM.modifyGet]
  have h2 : (do let l ← occLabel site; undefined_bool_at l ()) s =
      .ok (oracleChoiceSource.chooseAt .bool (nextLabel site s) (bumpState site s).choiceState)
        (bumpState site s) := by
    simp only [bind, EStateM.bind, h1, undefined_bool_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]
  exact ⟨_, bumpState site s, h2, rfl⟩

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem bind_okS {α β : Type} {m : SailM α} {k : α → SailM β} {s u : State} {a : α}
    (h : m s = .ok a u) : (m >>= k) s = k a u := by
  simp only [bind, EStateM.bind, h]

theorem tpi_false_eq_poll64 (req : InterruptReq) {s t : State}
    (hu : Debug.UserCtx s)
    (h : TakePendingInterrupts req s = .ok false t) :
    tpiPoll64 req s = .ok (false, false, false, false, false, false) t := by
  obtain ⟨b0, s0, h0, r0⟩ := undefBool_regs 2871 s
  obtain ⟨b1, s1, h1, r1⟩ := undefBool_regs 2872 s0
  obtain ⟨b2, s2, h2, r2⟩ := undefBool_regs 2873 s1
  obtain ⟨b3, s3, h3, r3⟩ := undefBool_regs 2874 s2
  obtain ⟨b4, s4, h4, r4⟩ := undefBool_regs 2875 s3
  obtain ⟨b5, s5, h5, r5⟩ := undefBool_regs 2876 s4
  obtain ⟨b6, s6, h6, r6⟩ := undefBool_regs 2877 s5
  obtain ⟨b7, s7, h7, r7⟩ := undefBool_regs 2878 s6
  obtain ⟨b8, s8, h8, r8⟩ := undefBool_regs 2879 s7
  obtain ⟨b9, s9, h9, r9⟩ := undefBool_regs 2880 s8
  have hr9 : s9.regs = s.regs :=
    r9.trans (r8.trans (r7.trans (r6.trans (r5.trans
      (r4.trans (r3.trans (r2.trans (r1.trans r0))))))))
  have hua32 : UsingAArch32 () s9 = .ok false s9 :=
    Exception.usingAArch32_false s9 (hr9 ▸ hu.aarch64) (by simp [hr9, hu.aa64el0])
  unfold TakePendingInterrupts at h
  unfold tpiPoll64
  rw [bind_okS h0, bind_okS h1, bind_okS h2, bind_okS h3, bind_okS h4,
      bind_okS h5, bind_okS h6, bind_okS h7, bind_okS h8, bind_okS h9, bind_okS hua32] at h ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  have hrp : ∀ u : State, (readReg Register.PSTATE : SailM ProcState) u = .ok u.regs.PSTATE u :=
    fun _ => rfl
  rw [bind_okS (hrp s9), bind_okS (hrp s9), bind_okS (hrp s9)] at h ⊢
  cases hv : AArch64_PendingUnmaskedVirtualInterrupts
      (s9.regs.PSTATE.A +++ (s9.regs.PSTATE.I +++ s9.regs.PSTATE.F)) s9 with
  | error e u => simp only [bind, EStateM.bind, hv] at h; cases h
  | ok vres sv =>
    rw [bind_okS hv] at h ⊢
    rcases vres with ⟨vSE, vIRQ, vFIQ⟩
    rw [bind_okS (hrp sv), bind_okS (hrp sv), bind_okS (hrp sv)] at h ⊢
    cases hp : AArch64_PendingUnmaskedPhysicalInterrupts
        (sv.regs.PSTATE.A +++ (sv.regs.PSTATE.I +++ sv.regs.PSTATE.F)) sv with
    | error e u => simp only [bind, EStateM.bind, hp] at h; cases h
    | ok pres sp =>
      rw [bind_okS hp] at h ⊢
      rcases pres with ⟨SE, IRQ, FIQ⟩
      dsimp only at h ⊢
      generalize (if (!req.take_SE) = true then false else SE) = SE' at h ⊢
      generalize (if (!req.take_vSE) = true then false else vSE) = vSE' at h ⊢
      generalize (if (!req.take_IRQ) = true then false else IRQ) = IRQ' at h ⊢
      generalize (if (!req.take_vIRQ) = true then false else vIRQ) = vIRQ' at h ⊢
      generalize (if (!req.take_FIQ) = true then false else FIQ) = FIQ' at h ⊢
      generalize (if (!req.take_vFIQ) = true then false else vFIQ) = vFIQ' at h ⊢
      cases hpend : (((((SE' || FIQ') || IRQ') || vSE') || vFIQ') || vIRQ')
      · simp only [hpend, Bool.false_eq_true, ↓reduceIte] at h
        rw [bind_okS (show (pure (FIQ', IRQ', SE', false, vFIQ', vIRQ', vSE') : SailM _) sp =
            .ok (FIQ', IRQ', SE', false, vFIQ', vIRQ', vSE') sp from rfl)] at h
        have hF : FIQ' = false := by cases FIQ' <;> simp_all
        have hI : IRQ' = false := by cases IRQ' <;> simp_all
        have hS : SE' = false := by cases SE' <;> simp_all
        have hvF : vFIQ' = false := by cases vFIQ' <;> simp_all
        have hvI : vIRQ' = false := by cases vIRQ' <;> simp_all
        have hvS : vSE' = false := by cases vSE' <;> simp_all
        simp only [hF, hI, hS, hvF, hvI, hvS, Bool.false_eq_true, ↓reduceIte,
          pure, EStateM.pure] at h ⊢
        cases h; rfl
      · exfalso
        have hbind : ∀ {α β : Type} {f : SailM α} {g : α → SailM β} {u w : State} {b : β},
            (f >>= g) u = .ok b w → ∃ a v, f u = .ok a v ∧ g a v = .ok b w := by
          intro α β f g u w b hm
          simp only [bind, EStateM.bind] at hm
          cases hf : f u with
          | error e v => rw [hf] at hm; cases hm
          | ok a v => rw [hf] at hm; exact ⟨a, v, rfl, hm⟩
        obtain ⟨⟨f1, i1, s1, it, vf1, vi1, vs1⟩, v, h1, h2⟩ := hbind h
        simp only [hpend, ↓reduceIte] at h1
        obtain ⟨_, _, _, h1'⟩ := hbind h1
        obtain ⟨_, _, _, h1''⟩ := hbind h1'
        cases h1''
        have hite : ∀ {b : Bool} {m₁ m₂ : SailM Unit} {u : State},
            (if b = true then m₁ >>= fun _ => pure true else m₂ >>= fun _ => pure true) u =
              .ok false t → False := by
          intro b m₁ m₂ u hm
          cases b <;> (obtain ⟨_, _, _, hm'⟩ := hbind hm; cases hm')
        exact hite h2

end IsaWitness.ModelIface.Step.TwoRun.TpiPoll
