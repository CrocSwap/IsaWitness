module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysEL3TrapsDefs
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPerfOffDefs
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSpmOffDefs
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

/-!
# System-register dispatch: segment combinators (decision 142)

`AArch64_AutoGen_SysRegRead` / `AArch64_AutoGen_SysRegWrite` run their segments in order; a segment either misses
(`pure true`, state unchanged) or runs one per-register handler and returns `false`. `SegOK` is the segment-level
property: a miss keeps the strong mode, a hit (or a model error) lands where the terminal mode `GT` allows. Each
handler's `GT` comes from its generator root lemma (`SysGen.okS.<root>`, weakened, or `SysGen.okT.<root>`), packed as
`RootOK`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

/-- The type of a per-register system-register handler (and of the dispatcher). -/
abbrev SysHandler := BitVec 2 → BitVec 2 → BitVec 3 → BitVec 4 → BitVec 3 → BitVec 4 → Int → SailM Unit

/-- Terminal mode from a strong state: the shape `sysRegCallsT` needs (with `ExcTakenDone ⊆ CallTaken`). -/
abbrev GT (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop :=
  G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) m

/-- A handler is terminal-safe for every transfer register `0 ≤ t ≤ 31` (the generator's root statement). -/
abbrev RootOK (W : Footprint) (sX : State) (h : SysHandler) : Prop :=
  ∀ el op0 op1 CRn op2 CRm t, 0 ≤ t ∧ t ≤ 31 → GT W sX (h el op0 op1 CRn op2 CRm t)

/-- A dispatcher segment: a miss (`true`) keeps the strong mode, a hit (`false`) or an error is terminal-safe. -/
def SegOK (W : Footprint) (sX : State) (m : SailM Bool) : Prop :=
  ∀ s, ExecInvW W sX s →
    match m s with
    | .ok true t => ExecInvW W sX t
    | .ok false t => ExecW sX t
    | .error (.User e) t => AllowedExc e ∧ (if IsExceptionTaken e then ExcTakenDone W sX t else ExecW sX t)
    | .error _ _ => False

/-- The dispatcher's last-segment fallback is terminal-safe (unallocated encodings). -/
abbrev UnallocOK (W : Footprint) (sX : State) : Prop :=
  ∀ op0 op1 crn op2 crm read t, 0 ≤ t ∧ t ≤ 31 → GT W sX (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm read t)

/-- The premises a generator root lemma may take (sysStmt's binder set), bundled once for the dispatcher. -/
structure SysRegCtx (W : Footprint) (sX : State) : Prop where
  fp : WriteFpOK W
  a64 : sX.regs.PSTATE.nRW = 0#1
  wd : W.Pairwise Exception.Disj
  t3 : EL3SysTrapsAt W sX
  perf : PerfOffAt W sX
  spm : SpmOffAt W sX
  dbg : IsaWitness.Std.DebugResourcesWellFormed sX.regs
  dbgW : ∀ k ∈ IsaWitness.Std.Cycle.Proof.dbgCfgLocs, ∀ l ∈ W, IsaWitness.Std.UserView.LocAlg.overlap k l = false

-- `sys_ctx` closes a root lemma's premise from the bundled context (`ctx`: the shard's binder, unhygienic).
set_option hygiene false in
macro "sys_ctx" : tactic => `(tactic| first
  | assumption | exact ctx.fp | exact ctx.a64 | exact ctx.wd | exact ctx.t3 | exact ctx.perf | exact ctx.spm
  | exact ctx.dbg | exact ctx.dbgW | exact fun _ h => nomatch h)

variable {W : Footprint} {sX : State}

theorem rootOK_of_okS {h : SysHandler}
    (hS : ∀ el op0 op1 CRn op2 CRm t, 0 ≤ t ∧ t ≤ 31 →
      G (ExecInvW W sX) (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (h el op0 op1 CRn op2 CRm t)) :
    RootOK W sX h :=
  fun el op0 op1 CRn op2 CRm t ht => g_post (fun _ hs => le_execW hs) (hS el op0 op1 CRn op2 CRm t ht)

/-- A handler that raises `Undefined` at EL0 without changing state (`SystemEl0Undefined.<H>_el0`). -/
theorem rootOK_of_el0Undef {h : SysHandler}
    (hu : ∀ el op0 op1 crn op2 crm t (s : State), s.regs.PSTATE.EL = 0#2 →
      h el op0 op1 crn op2 crm t s = .error (.User (.Error_Undefined ())) s) :
    RootOK W sX h := fun el op0 op1 CRn op2 CRm t _ s hs => by
  have hel : s.regs.PSTATE.EL = 0#2 := ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0
  show RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (h el op0 op1 CRn op2 CRm t s)
  rw [hu el op0 op1 CRn op2 CRm t s hel]
  exact ⟨by simp [AllowedExc, IsUNDEFINED], by simpa [IsExceptionTaken] using hs.1.1⟩

theorem segOK_pure_true : SegOK W sX (pure true) := fun _ hs => hs

theorem segOK_ite {c : Prop} [Decidable c] {a b : SailM Bool}
    (ha : c → SegOK W sX a) (hb : ¬ c → SegOK W sX b) : SegOK W sX (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem segOK_handler {m : SailM Unit} (hm : GT W sX m) : SegOK W sX (do m; pure false) := by
  intro s hs
  have h := hm s hs
  cases o : m s with
  | ok a t =>
    rw [o] at h
    simp only [bind, EStateM.bind, o, pure, EStateM.pure]
    exact h
  | error e t =>
    rw [o] at h
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h

theorem gt_ite {c : Prop} [Decidable c] {a b : SailM Unit}
    (ha : c → GT W sX a) (hb : ¬ c → GT W sX b) : GT W sX (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem gt_chain {seg : SailM Bool} {rest : SailM Unit} (hseg : SegOK W sX seg) (hrest : GT W sX rest) :
    GT W sX (do let b ← seg; if b then rest else pure ()) := by
  intro s hs
  have h1 := hseg s hs
  cases o : seg s with
  | ok b t =>
    rw [o] at h1
    cases b with
    | true =>
      have h2 := hrest t h1
      simpa only [bind, EStateM.bind, o, ite_true] using h2
    | false =>
      simp only [bind, EStateM.bind, o, Bool.false_eq_true, ite_false, pure, EStateM.pure, RunOK2]
      exact h1
  | error e t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o, RunOK2]
    cases e <;> exact h1

end

end IsaWitness.Std.Cycle.Proof.SysGen
