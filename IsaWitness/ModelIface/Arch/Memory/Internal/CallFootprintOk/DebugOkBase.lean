/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.NonDebugLeaves
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `CallFootprintOk.DebugOkBase`: `OkInv` combinators and `C27cEnsureDebugConfig` under counts `≠ -1`

Proves that when `NUM_BREAKPOINTS`, `NUM_WATCHPOINTS`, and `__num_ctx_breakpoints` are all `≠ -1`,
`C27cEnsureDebugConfig` (and its 6 `getNum*`/`Num*Implemented` wrappers) preserves all three
registers on every `.ok` return (`OkInv (DebugEq b₀ w₀ c₀)`).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.SuccessFrame

namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

/-- Projection onto the 3 debug-resource count registers in `cfgLocs`. -/
def dbg3Proj (s : State) : Int × Int × Int :=
  (s.regs.bank_Int .NUM_BREAKPOINTS, s.regs.bank_Int .NUM_WATCHPOINTS,
   s.regs.bank_Int .«__num_ctx_breakpoints»)

/-- Fixed-value invariant on the 3 debug-resource count registers. -/
def DebugEq (b₀ w₀ c₀ : Int) (s : State) : Prop :=
  dbg3Proj s = (b₀, w₀, c₀)

/-- OK-path invariant preservation: every `.ok` return from a state satisfying `P` satisfies `P`. -/
def OkInv {ε σ α : Type} (P : σ → Prop) (m : EStateM ε σ α) : Prop :=
  ∀ s v t, P s → m s = .ok v t → P t

namespace OkInv

theorem of_preserves {ε σ α π : Type} {proj : σ → π} {v₀ : π} {m : EStateM ε σ α}
    (h : Preserves proj m) : OkInv (fun s => proj s = v₀) m :=
  fun s v t hs hm => (h s v t hm).trans hs

theorem of_cfg5 {α : Type} {b₀ w₀ c₀ : Int} {m : SailM α}
    (h : Preserves cfg5Proj m) : OkInv (DebugEq b₀ w₀ c₀) m := by
  intro s v t hs hm
  have h5 := h s v t hm
  have h3 : dbg3Proj t = dbg3Proj s := congrArg (fun p => p.2.2) h5
  exact h3.trans hs

theorem of_never {ε σ α : Type} {P : σ → Prop} {m : EStateM ε σ α}
    (h : NeverReturns m) : OkInv P m :=
  fun s v t _ hm => (h s v t hm).elim

theorem pure_inv {ε σ α : Type} (P : σ → Prop) (a : α) :
    OkInv P (EStateM.pure a : EStateM ε σ α) :=
  fun _ _ _ hs h => by cases h; exact hs

theorem throw_inv {ε σ α : Type} (P : σ → Prop) (e : ε) :
    OkInv P (EStateM.throw e : EStateM ε σ α) :=
  fun _ _ _ _ h => by cases h

theorem bind_inv {ε σ α β : Type} {P : σ → Prop} {m : EStateM ε σ α} {k : α → EStateM ε σ β}
    (hm : OkInv P m) (hk : ∀ a, OkInv P (k a)) : OkInv P (EStateM.bind m k) := by
  intro s v t hs h
  cases h1 : m s with
  | error e u => simp [EStateM.bind, h1] at h
  | ok a u =>
    simp only [EStateM.bind, h1] at h
    exact hk a u v t (hm s a u hs h1) h

theorem map_inv {ε σ α β : Type} {P : σ → Prop} {m : EStateM ε σ α} (f : α → β)
    (hm : OkInv P m) : OkInv P (EStateM.map f m) := by
  intro s v t hs h
  cases h1 : m s with
  | error e u => simp [EStateM.map, h1] at h
  | ok a u =>
    simp only [EStateM.map, h1] at h; cases h
    exact hm s a t hs h1

theorem ite_inv {ε σ α : Type} {P : σ → Prop} (c : Prop) [Decidable c]
    {a b : EStateM ε σ α} (ha : OkInv P a) (hb : OkInv P b) :
    OkInv P (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem dite_inv {ε σ α : Type} {P : σ → Prop} (c : Prop) [Decidable c]
    {a : c → EStateM ε σ α} {b : ¬c → EStateM ε σ α}
    (ha : ∀ h, OkInv P (a h)) (hb : ∀ h, OkInv P (b h)) :
    OkInv P (if h : c then a h else b h) := by
  split
  · exact ha _
  · exact hb _

theorem except_bind_inv {ε ε' σ α β : Type} {P : σ → Prop}
    {m : ExceptT ε' (EStateM ε σ) α} {k : α → ExceptT ε' (EStateM ε σ) β}
    (hm : OkInv P m) (hk : ∀ a, OkInv P (k a)) : OkInv P (ExceptT.bind m k) := by
  unfold ExceptT.bind
  refine bind_inv hm (fun r => ?_)
  cases r with
  | error e => exact pure_inv P (Except.error e)
  | ok a => exact hk a

theorem except_lift_inv {ε ε' σ α : Type} {P : σ → Prop}
    {m : EStateM ε σ α} (hm : OkInv P m) :
    OkInv P (ExceptT.lift m : ExceptT ε' (EStateM ε σ) α) :=
  map_inv Except.ok hm

theorem except_map_inv {ε ε' σ α β : Type} {P : σ → Prop}
    {m : ExceptT ε' (EStateM ε σ) α} (f : α → β) (hm : OkInv P m) :
    OkInv P (ExceptT.map f m) := by
  unfold ExceptT.map
  refine bind_inv hm (fun r => ?_)
  cases r with
  | error e => exact pure_inv P (Except.error e)
  | ok a => exact pure_inv P (Except.ok (f a))

theorem sailME_run_inv {ρ : Type} {P : State → Prop} {m : SailME ρ ρ}
    (hm : OkInv P m) : OkInv P (SailME.run m) := by
  intro s v t hs h
  unfold SailME.run PreSail.PreSailME.run at h
  cases h1 : ExceptT.run m s with
  | error e u => simp [EStateM.bind, bind, h1] at h
  | ok a u =>
    simp only [EStateM.bind, bind, h1] at h
    rcases a with (e | e) | a
    · cases h
    · simp only [pure, EStateM.pure] at h; cases h; exact hm s _ t hs h1
    · simp only [pure, EStateM.pure] at h; cases h; exact hm s _ t hs h1

theorem int_range_loop_inv {ε σ β : Type} {P : σ → Prop} (range : IntRange)
    (body : (index : Int) → index ∈ range → β → EStateM ε σ (ForInStep β))
    (hbody : ∀ index member value, OkInv P (body index member value))
    (value : β) (index : Int) (aligned : (index - range.start) % range.step = 0) :
    OkInv P (IntRange.forIn'.loop range body value index aligned) := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left member]
    refine bind_inv (hbody index member value) (fun step => ?_)
    cases step with
    | done v => exact pure_inv P v
    | yield v => exact ih v
  | case2 value index aligned outside =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_right outside]
    exact pure_inv P value

theorem int_range_loop_except_inv {ε ε' σ β : Type} {P : σ → Prop} (range : IntRange)
    (body : (index : Int) → index ∈ range → β → ExceptT ε' (EStateM ε σ) (ForInStep β))
    (hbody : ∀ index member value, OkInv P (body index member value))
    (value : β) (index : Int) (aligned : (index - range.start) % range.step = 0) :
    OkInv P (IntRange.forIn'.loop (m := ExceptT ε' (EStateM ε σ))
      range body value index aligned) := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left member]
    refine except_bind_inv (hbody index member value) (fun step => ?_)
    cases step with
    | done v => exact pure_inv P (Except.ok v)
    | yield v => exact ih v
  | case2 value index aligned outside =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_right outside]
    exact pure_inv P (Except.ok value)

theorem assert_inv {P : State → Prop} (c : Bool) (msg : String) :
    OkInv P (ArmFull.assert c msg) := by
  intro s v t hs h
  cases c
  · cases h
  · simp only [ArmFull.assert, PreSail.assert, ↓reduceIte] at h; cases h; exact hs

theorem readReg_inv {α : Type} {P : State → Prop} (r : RegisterRef Regs α) :
    OkInv P (readReg r : SailM α) := by
  intro s v t hs h
  change EStateM.Result.ok (r.get s.regs) s = EStateM.Result.ok v t at h
  cases h; exact hs

end OkInv

source_success_projection_frame havev8p9Debug_dbg3 :
  fun (u : Unit) => Havev8p9Debug u using dbg3Proj

source_success_projection_frame haveAArch32EL_dbg3 :
  fun (el : BitVec 2) => HaveAArch32EL el using dbg3Proj

/-- Core lemma: under `b₀ ≠ -1`, `w₀ ≠ -1`, `c₀ ≠ -1`, `C27cEnsureDebugConfig` skips all three
lazy `writeReg` branches and preserves `DebugEq b₀ w₀ c₀` on every `.ok` return. -/
theorem c27c_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1) :
    OkInv (DebugEq b₀ w₀ c₀) (C27cEnsureDebugConfig ()) := by
  unfold C27cEnsureDebugConfig
  refine OkInv.bind_inv (OkInv.bind_inv (OkInv.of_preserves (havev8p9Debug_dbg3 ())) (fun b =>
    OkInv.ite_inv _ (OkInv.bind_inv (OkInv.of_preserves (haveAArch32EL_dbg3 EL1))
      (fun _ => OkInv.pure_inv _ _)) (OkInv.pure_inv _ _))) (fun w2 => ?_)
  have hskip : ∀ {α : Type} (r : RegisterRef Regs Int) (k rest : SailM α) (val : Int),
      (∀ s, DebugEq b₀ w₀ c₀ s → r.get s.regs = val) → val ≠ -1 →
      OkInv (DebugEq b₀ w₀ c₀) rest →
      OkInv (DebugEq b₀ w₀ c₀)
        (EStateM.bind (readReg r) fun w => if ((w == -1) : Bool) then k else rest) := by
    intro α r k rest val hr hne hrest s v t hs h
    have hv : (val == -1) = false := beq_false_of_ne hne
    have hread : (readReg r : SailM Int) s = .ok val s := by
      change EStateM.Result.ok (r.get s.regs) s = .ok val s; rw [hr s hs]
    simp only [EStateM.bind, hread, hv, Bool.false_eq_true, ↓reduceIte] at h
    exact hrest s v t hs h
  have hchk : ∀ (r : RegisterRef Regs Int) (lo hi : Int),
      OkInv (DebugEq b₀ w₀ c₀) (do
        if ((← do let a ← (( do readReg r ) : SailM Int); (pure (((a ≥b lo) : Bool)))) : Bool)
        then (do let b ← (( do readReg r ) : SailM Int); (pure (((b ≤b hi) : Bool))))
        else (pure false)) := fun r lo hi =>
    OkInv.bind_inv (OkInv.readReg_inv r) (fun _ =>
      OkInv.bind_inv (OkInv.pure_inv _ _) (fun _ => OkInv.ite_inv _
        (OkInv.bind_inv (OkInv.readReg_inv r) (fun _ => OkInv.pure_inv _ _))
        (OkInv.pure_inv _ _)))
  dsimp only
  refine hskip Register.NUM_BREAKPOINTS _ _ b₀ (fun s h => congrArg Prod.fst h) hb ?_
  refine OkInv.bind_inv (hchk Register.NUM_BREAKPOINTS 2 _) (fun _ =>
    OkInv.bind_inv (OkInv.assert_inv _ _) (fun _ => ?_))
  refine hskip Register.NUM_WATCHPOINTS _ _ w₀ (fun s h => congrArg (fun p => p.2.1) h) hw ?_
  refine OkInv.bind_inv (hchk Register.NUM_WATCHPOINTS 2 _) (fun _ =>
    OkInv.bind_inv (OkInv.assert_inv _ _) (fun _ => ?_))
  refine OkInv.bind_inv (OkInv.readReg_inv _) (fun _ =>
    OkInv.bind_inv (OkInv.assert_inv _ _) (fun _ => ?_))
  refine hskip Register.__num_ctx_breakpoints _ _ c₀ (fun s h => congrArg (fun p => p.2.2) h) hc ?_
  exact OkInv.bind_inv (hchk Register.__num_ctx_breakpoints 1 _) (fun _ => OkInv.assert_inv _ _)

theorem getNumBreakpoints_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1) :
    OkInv (DebugEq b₀ w₀ c₀) (getNumBreakpoints ()) := by
  unfold getNumBreakpoints
  exact OkInv.bind_inv (c27c_okInv hb hw hc) (fun _ => OkInv.readReg_inv _)

theorem getNumWatchpoints_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1) :
    OkInv (DebugEq b₀ w₀ c₀) (getNumWatchpoints ()) := by
  unfold getNumWatchpoints
  exact OkInv.bind_inv (c27c_okInv hb hw hc) (fun _ => OkInv.readReg_inv _)

theorem getNumCtxBreakpoints_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1) :
    OkInv (DebugEq b₀ w₀ c₀) (getNumCtxBreakpoints ()) := by
  unfold getNumCtxBreakpoints
  exact OkInv.bind_inv (c27c_okInv hb hw hc) (fun _ => OkInv.readReg_inv _)

theorem numBreakpointsImpl_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1) :
    OkInv (DebugEq b₀ w₀ c₀) (NumBreakpointsImplemented ()) := by
  unfold NumBreakpointsImplemented __IMPDEF_integer ImpDefInt
  simp only [beq_iff_eq, ↓reduceIte]
  exact getNumBreakpoints_okInv hb hw hc

theorem numWatchpointsImpl_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1) :
    OkInv (DebugEq b₀ w₀ c₀) (NumWatchpointsImplemented ()) := by
  unfold NumWatchpointsImplemented __IMPDEF_integer ImpDefInt
  simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]
  exact getNumWatchpoints_okInv hb hw hc

theorem numCtxBreakpointsImpl_okInv {b₀ w₀ c₀ : Int} (hb : b₀ ≠ -1) (hw : w₀ ≠ -1) (hc : c₀ ≠ -1)
    (b : Int) :
    OkInv (DebugEq b₀ w₀ c₀) (NumContextAwareBreakpointsImplemented b) := by
  unfold NumContextAwareBreakpointsImplemented
  refine OkInv.bind_inv (c27c_okInv hb hw hc) (fun _ =>
    OkInv.bind_inv (OkInv.readReg_inv _) (fun _ =>
      OkInv.bind_inv (OkInv.assert_inv _ _) (fun _ => OkInv.readReg_inv _)))

end IsaWitness.Std.Mem.CallFootprintOk
