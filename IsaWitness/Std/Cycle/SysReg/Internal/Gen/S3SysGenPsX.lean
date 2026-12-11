module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
public import IsaWitness.Std.Forms.Branch.CompareCore

/-! `MSR DIT/SSBS/TCO, Xt` shape: `readReg PSTATE >>= fun w => X_read t 64 >>= fun v => writeReg PSTATE {w with F := v}`.
The GPR read keeps the state, so it commutes ahead of the `PSTATE` read; the stock read-modify-write rule
(`g_rmwPSTATE`) then applies with `v` as a free variable. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

/-- A 64-bit GPR read at an index `0..31` keeps the state. -/
theorem xRead64_keeps (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (s : State) : ∃ v, X_read t 64 s = .ok v s := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, t = (n : Int) := ⟨t.toNat, by omega⟩
  have hn : n < 32 := by omega
  have h := IsaWitness.Std.Forms.Branch.Compare.operand_run 1#1 n s hn
  cases eq : X_read (n : Int) 64 s with
  | ok v s' =>
      simp (config := {decide := true}) [IsaWitness.Std.Forms.Branch.Compare.size, eq, Functor.map,
        EStateM.map] at h
      cases h; exact ⟨_, rfl⟩
  | error e s' =>
      simp (config := {decide := true}) [IsaWitness.Std.Forms.Branch.Compare.size, eq, Functor.map,
        EStateM.map] at h

/-- The GPR read commutes ahead of a `PSTATE` read. -/
theorem g_readPSTATE_xread_swap {Pre Is Iw E : State → Prop} {β : Type} {t : Int}
    {K : ProcState → BitVec 64 → SailM β} (ht : 0 ≤ t ∧ t ≤ 31)
    (h : G Pre Is Iw E (X_read t 64 >>= fun v => readReg Register.PSTATE >>= fun w => K w v)) :
    G Pre Is Iw E (readReg Register.PSTATE >>= fun w => X_read t 64 >>= fun v => K w v) := by
  intro s hs
  obtain ⟨v, hv⟩ := xRead64_keeps t ht s
  have e : (readReg Register.PSTATE >>= fun w => X_read t 64 >>= fun v => K w v : SailM β) s =
      (X_read t 64 >>= fun v => readReg Register.PSTATE >>= fun w => K w v : SailM β) s := by
    simp only [bind, EStateM.bind, readPSTATE_run, hv]
  rw [e]; exact h s hs

end

macro_rules
  | `(tactic| sys_step) =>
    `(tactic| (sys_bind_head readReg; refine g_readPSTATE_xread_swap (by first | assumption | omega) ?_))

end IsaWitness.Std.Cycle.Proof.SysGen
