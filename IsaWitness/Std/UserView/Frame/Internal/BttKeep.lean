/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.Closure.CSKeep
public import IsaWitness.Std.Kit.Tools.ReadCongr
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
import all IsaWitness.Std.Kit.Tools.ProjectionFrame
public meta import Lean
public section

/-! # `Branchtypetaken ≠ RESET` is kept by the model's programs

`BttKeep p`: every run of `p` (ok or error) from a state whose `Branchtypetaken` is not `RESET` ends in such a state.
It is closed under the ArmFull constructs (`bttClosed`); a register write keeps it unless it writes `RESET` to
`Branchtypetaken` (`writeRegOther`, `writeRegBtt`). The functions that take the branch type as a parameter
(`Hint_Branch`, `BranchTo`, `BranchToAddr`, `BXWritePC`, `BranchWritePC` and the two unconditional-branch executes)
keep it when the argument is not `RESET` (`BP`); every call site passes a literal (or a choice of literals) other
than `RESET`, which the generator's `btt_param` rule checks. Generation (`#btt_gen`) fails at a function that could
write `RESET` (the reset entries).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option Elab.async false

open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.UserView.Btt
set_option autoImplicit false
open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.Kit.Closure.CS (fin)

/-- Every run (ok or error) from a state whose `Branchtypetaken` is not `RESET` ends in such a state. -/
@[irreducible] def BttKeep {α : Type} (p : M α) : Prop :=
  ∀ s : St, s.regs.Branchtypetaken ≠ BranchType.BranchType_RESET → (fin (p s)).regs.Branchtypetaken ≠ BranchType.BranchType_RESET

theorem bttKeep_iff {α : Type} (p : M α) : BttKeep p ↔
    ∀ s : St, s.regs.Branchtypetaken ≠ BranchType.BranchType_RESET → (fin (p s)).regs.Branchtypetaken ≠ BranchType.BranchType_RESET := by
  unfold BttKeep; exact Iff.rfl

theorem of_frame {α : Type} (p : M α) (h : ∀ s : St, (fin (p s)).regs.Branchtypetaken = s.regs.Branchtypetaken) :
    BttKeep p := (bttKeep_iff p).2 fun s hs => (h s).symm ▸ hs

/-- A program that keeps `Branchtypetaken` on every run (a projection frame) keeps `BttKeep`. -/
theorem of_preserves {α : Type} (p : M α)
    (h : IsaWitness.Std.Kit.Core.ObservationFrame.Preserves (fun s : St => s.regs.Branchtypetaken) p) :
    BttKeep p :=
  of_frame p fun s => by
    have hs := h s
    revert hs
    cases p s <;> exact id

theorem pureK {α : Type} (a : α) : BttKeep (pure a : M α) := of_frame _ (fun _ => rfl)
theorem throwK {α : Type} (e : Sail.Error ArmFull.exception) : BttKeep (EStateM.throw e : M α) :=
  of_frame _ (fun _ => rfl)

theorem bindK {α β : Type} (p : M α) (f : α → M β) (hp : BttKeep p) (hf : ∀ a, BttKeep (f a)) :
    BttKeep (p >>= f) := by
  rw [bttKeep_iff] at hp ⊢
  intro s hs
  have h0 := hp s hs
  simp only [Bind.bind, EStateM.bind]
  revert h0
  cases p s with
  | ok a s₁ => intro h0; exact (bttKeep_iff _).1 (hf a) s₁ h0
  | error e s₁ => intro h0; exact h0

theorem tryCatchK {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α) (hp : BttKeep p)
    (hh : ∀ e, BttKeep (h e)) : BttKeep (EStateM.tryCatch p h : M α) := by
  rw [bttKeep_iff] at hp ⊢
  intro s hs
  have h0 := hp s hs
  simp only [EStateM.tryCatch]
  revert h0
  cases p s with
  | ok a s₁ => intro h0; exact h0
  | error e s₁ => intro h0; exact (bttKeep_iff _).1 (hh e) s₁ h0

theorem readRegK {α : Type} (r : RegisterRef ArmFull.Regs α) : BttKeep (readReg r : M α) :=
  of_frame _ (fun _ => rfl)
theorem logEventK (e : Sail.ConcurrencyInterfaceV1.Event) :
    BttKeep (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit) := of_frame _ (fun _ => rfl)
theorem occLabelK (n : Nat) : BttKeep (occLabel n : M ChoiceLabel) := of_frame _ (fun _ => rfl)
theorem chooseAtK (q : Sail.Primitive) (l : ChoiceLabel) :
    BttKeep (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect) := of_frame _ (fun _ => rfl)
theorem writeByteK (a : Nat) (v : BitVec 8) :
    BttKeep (Sail.ConcurrencyInterfaceV1.PreSail.writeByte a v : M PUnit) := of_frame _ (fun _ => rfl)
theorem readBytesK (n a : Nat) :
    BttKeep (Sail.ConcurrencyInterfaceV1.PreSail.readBytes n a : M ((BitVec (8 * n)) × Option Bool)) := by
  refine of_frame _ (fun s => ?_)
  rcases Sail.ConcurrencyInterfaceV1.PreSail.readBytes_state (ue := ArmFull.exception) n a s with ⟨v, hv⟩ | ⟨e, he⟩
  · rw [hv]; rfl
  · rw [he]; rfl
theorem memReadK {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    BttKeep (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read
  refine bindK _ _ (logEventK _) (fun _ => bindK _ _ (readBytesK _ _) (fun r => ?_))
  first | exact pureK _ | (split <;> first | exact pureK _ | exact throwK _)

/-- A write to a register other than `Branchtypetaken`. -/
theorem writeRegOther {α : Type} (r : RegisterRef Regs α) (v : α)
    (h : ∀ regs : Regs, (r.set v regs).Branchtypetaken = regs.Branchtypetaken) :
    BttKeep (Sail.ConcurrencyInterfaceV1.PreSail.writeReg r v : M PUnit) :=
  of_frame _ (fun s => h s.regs)

/-- A write of a non-`RESET` branch type. -/
theorem writeRegBtt (v : BranchType) (hv : v ≠ BranchType.BranchType_RESET) :
    BttKeep (Sail.ConcurrencyInterfaceV1.PreSail.writeReg Register.Branchtypetaken v : M PUnit) :=
  (bttKeep_iff _).2 fun _ _ => hv

theorem bttClosed : CS.ClosedCS @BttKeep where
  pure := pureK
  bind := bindK
  throw := throwK
  readReg := readRegK
  logEvent := logEventK
  occLabel := occLabelK
  chooseAt := chooseAtK
  memRead := memReadK
  writeByte := writeByteK
  tryCatch := tryCatchK


/-- A branch type that is not `RESET`: a literal, a parameter with that fact, or a choice between literals. -/
macro "btt_ne" : tactic => `(tactic| first | assumption | decide | (split <;> decide) | (simp_all) | (intro h; cases h))

/-- The register-write rule. -/
macro "btt_write" : tactic => `(tactic| first
  | (refine IsaWitness.Std.UserView.Btt.writeRegBtt _ ?_; btt_ne)
  | (refine IsaWitness.Std.UserView.Btt.writeRegOther _ _ ?_; intro _; reg_read_eq))

/-- Functions taking a branch type parameter: kept when the argument is not `RESET`. -/
macro "btt_param" : tactic => `(tactic| first
  | (refine IsaWitness.Std.UserView.Btt.BP.hint_Branch _ ?_; btt_ne)
  | (refine IsaWitness.Std.UserView.Btt.BP.branchTo _ _ _ ?_; btt_ne)
  | (refine IsaWitness.Std.UserView.Btt.BP.branchToAddr _ _ ?_; btt_ne)
  | (refine IsaWitness.Std.UserView.Btt.BP.bxWritePC _ _ ?_; btt_ne)
  | (refine IsaWitness.Std.UserView.Btt.BP.branchWritePC _ _ ?_; btt_ne)
  | (refine IsaWitness.Std.UserView.Btt.BP.branchImm _ _ ?_; btt_ne)
  | (refine IsaWitness.Std.UserView.Btt.BP.branchReg _ _ _ _ _ _ ?_; btt_ne))

macro "btt_free" : tactic => `(tactic| repeat' (first
  | ev_known IsaWitness.Std.UserView.Btt.BttAuto
  | cs_heads IsaWitness.Std.UserView.Btt.bttClosed
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; btt_write)
  | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg; btt_write)
  | btt_param
  | cs_prims IsaWitness.Std.UserView.Btt.bttClosed
  | (ev_unfold_head)
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))


/-! ## Generation: frame first, closure rule where `Branchtypetaken` is mentioned

A monadic function whose body never mentions `Branchtypetaken` (directly or through any model function it reaches)
keeps the register unchanged on every run. For such a function the generator proves the projection frame
`BttFrame.f : ∀ xs, Preserves (·.regs.Branchtypetaken) (f xs)` with the kernel-checked source frame prover
(`source_projection_frame`, the direct callees' frames as leaves) and derives `BttAuto.f` by `of_preserves`. The
remaining functions (those that reach a write of `Branchtypetaken`: the branch family and its callers) are proved by
`btt_free`, which cites the callee lemmas by name. Any frame attempt that fails falls back to `btt_free`. -/

open Lean Elab Term Meta in
/-- `btt_eta% f`: `fun xs => f xs` over all of `f`'s binders. -/
elab "btt_eta% " f:ident : term => do
  let c ← mkConstWithLevelParams (← realizeGlobalConstNoOverload f)
  forallTelescope (← inferType c) fun xs _ => mkLambdaFVars xs (mkAppN c xs)

/-- The model function a frame theorem `∀ xs, Preserves proj (f xs)` is about. -/
meta def frameRoot? (type : Lean.Expr) : Option Lean.Name :=
  let rec concl : Lean.Expr → Lean.Expr
    | .forallE _ _ b _ => concl b
    | e => e
  let c := concl type
  if c.isAppOf `IsaWitness.Std.Kit.Core.ObservationFrame.Preserves then
    c.getAppArgs.back!.getAppFn.constName?
  else none

open Lean Elab Command Meta in
/-- Generate `BttAuto.f` for the monadic functions at positions `[lo, hi)` of the callee-first order of `root`.
1. Frames, callers first: one `source_projection_frame` run per function not yet covered proves it and summarises every
   model callee it reaches (one cache per run); each summary is re-exported as `BttFrame.g`, and later runs take the
   `BttFrame` theorems of everything they reach as leaves.
2. `BttAuto.f := of_preserves (BttFrame.f xs)` for every framed function.
3. `btt_free`, callees first, for the rest (they cite the lemmas of steps 2 and 3 by name). -/
meta def bttGenRun (root : Ident) (lo : Nat) (hiOpt : Option Nat) (dbg : Bool := false) : CommandElabM Unit := do
  let env ← getEnv
  let ns ← getCurrNamespace
  let order := IsaWitness.Std.Kit.Closure.callOrder env root.getId
  let hi := (hiOpt.getD order.size).min order.size
  -- mention (does the body reach `Branchtypetaken`?) and monadic direct dependencies, callee-first
  let mut mention : Std.HashMap Name Bool := {}
  let mut deps : Std.HashMap Name (Array Name) := {}
  let mut monadic : NameSet := {}
  for n in order do
    if ← IsaWitness.Std.Kit.Closure.isMonadicFn n then monadic := monadic.insert n
  -- `mention`: least fixpoint (a call cycle mentions only if some member does)
  let mut changed := true
  while changed do
    changed := false
    for n in order do
      let mut m := false
      let mut ds : Array Name := #[]
      if let some (.defnInfo d) := env.find? n then
        for c in d.value.getUsedConstants do
          if let .str _ s := c then
            if s == "Branchtypetaken" then m := true
          if c == n || !(`ArmFull.Functions).isPrefixOf c then continue
          m := m || mention.getD c false
          if monadic.contains c then ds := ds.push c
          else ds := ds ++ deps.getD c #[]
      if mention.getD n false != m then changed := true
      mention := mention.insert n m
      deps := deps.insert n ds.toList.eraseDups.toArray
  let slice := (order.extract lo hi).filter monadic.contains
  let autoOf (n : Name) : Name := `IsaWitness.Std.UserView.Btt.BttAuto ++ n
  let frameOf (n : Name) : Name := ns ++ `BttFrame ++ n
  let todo ← slice.filterM fun n => return !(← getEnv).contains (autoOf n)
  let frameable := todo.filter fun n => !(mention.getD n true)
  -- 1. frames, callees first, one prover cache for the whole slice (callee frames are its summaries)
  let mut runs : Nat := 0
  let mut nFail : Nat := 0
  let cur ← getEnv
  let mut seed : NameMap Name := {}
  for (n, _) in deps.toList do
    if cur.contains (frameOf n) then seed := seed.insert n (frameOf n)
  let actions ← IO.mkRef ({} : Std.HashMap Expr Expr)
  let summ ← IO.mkRef seed
  let pending ← IO.mkRef ({} : NameSet)
  let cache : IsaWitness.Std.Kit.Tools.ProjectionFrame.Cache :=
    { actions, summaries := summ, pending, stem := ns ++ `BttFrame ++ `_s }
  let mut tProve : Nat := 0
  let mut tCor : Nat := 0
  let mut tTac : Nat := 0
  for n in frameable do
    if (← getEnv).contains (frameOf n) then continue
    runs := runs + 1
    let t0 ← IO.monoMsNow
    let ok ← liftTermElabM do
      let saved ← saveState
      tryCatchRuntimeEx (do
        withTheReader Core.Context (fun c => { c with maxHeartbeats := 40000 * 1000, maxRecDepth := 100000 }) <|
          Core.withCurrHeartbeats do
            let c ← mkConstWithLevelParams n
            let proj ← Term.elabTerm (← `(fun s : IsaWitness.Std.Kit.Closure.St => s.regs.Branchtypetaken)) none
            let proj ← instantiateMVars proj
            let (type, value) ← forallTelescope (← inferType c) fun xs _ => do
              let p := mkAppN c xs
              let proof ← IsaWitness.Std.Kit.Tools.ProjectionFrame.prove cache proj p 0
              let proof ← instantiateMVars proof
              let target ← mkAppM ``IsaWitness.Std.Kit.Core.ObservationFrame.Preserves #[proj, p]
              return (← mkForallFVars xs target, ← mkLambdaFVars xs (← mkExpectedTypeHint proof target))
            if value.hasMVar || value.hasSorry || value.hasFVar then throwError "incomplete"
            addDecl (.thmDecl { name := frameOf n, levelParams := [], type, value })
            summ.modify (·.insert n (frameOf n))
            return true) fun e => do
        saved.restore
        if dbg then logInfo m!"FAILED {n}: {(← e.toMessageData.toString).take 200}"
        return false
    unless ok do nFail := nFail + 1
    tProve := tProve + ((← IO.monoMsNow) - t0)
  -- 2. corollaries
  let mut nFrame : Nat := 0
  let t1 ← IO.monoMsNow
  for n in todo do
    let env ← getEnv
    unless env.contains (frameOf n) && !env.contains (autoOf n) do continue
    let ok ← liftTermElabM do
      try
        let c ← mkConstWithLevelParams n
        let (type, value) ← forallTelescope (← inferType c) fun xs _ => do
          let p := mkAppN c xs
          let type ← mkForallFVars xs (← mkAppM ``IsaWitness.Std.UserView.Btt.BttKeep #[p])
          let value ← mkLambdaFVars xs
            (← mkAppM ``IsaWitness.Std.UserView.Btt.of_preserves #[p, mkAppN (mkConst (frameOf n)) xs])
          return (type, value)
        addDecl (.thmDecl { name := autoOf n, levelParams := [], type, value })
        return true
      catch _ => return false
    if ok then nFrame := nFrame + 1
  tCor := (← IO.monoMsNow) - t1
  -- 3. the closure rule for the rest
  let t2 ← IO.monoMsNow
  let holds : Ident := mkIdent `IsaWitness.Std.UserView.Btt.BttKeep
  let pfx : Ident := mkIdent `IsaWitness.Std.UserView.Btt.BttAuto
  let tac ← `(Lean.Parser.Tactic.tacticSeq| btt_free)
  let rest ← todo.filterM fun n => return !(← getEnv).contains (autoOf n)
  IsaWitness.Std.Kit.Closure.propGenNames m!"#btt_gen_fast {root.getId} [{lo}:{hi}] of {order.size}: frame runs {runs} (failed {nFail}), framed {nFrame}; btt_free"
    rest holds pfx tac
  tTac := (← IO.monoMsNow) - t2
  if dbg then logInfo m!"timing ms: prove {tProve} corollary {tCor} btt_free {tTac}"

open Lean Elab Command in
/-- `BttAuto.f` for every monadic Sail function reachable from `root` (frame first, `btt_free` otherwise). -/
elab "#btt_gen_fast " root:ident : command => bttGenRun root 0 none
elab "#btt_gen_dbg " root:ident lo:num hi:num : command => bttGenRun root lo.getNat (some hi.getNat) true

open Lean Elab Command in
/-- `#btt_gen_fast` over positions `[lo, hi)` of the callee-first order. -/
elab "#btt_gen_fast_slice " root:ident lo:num hi:num : command => bttGenRun root lo.getNat (some hi.getNat)

namespace BttAuto
theorem ArmFull.Functions.Hint_Branch : True := trivial
theorem ArmFull.Functions.BranchTo : True := trivial
theorem ArmFull.Functions.BranchToAddr : True := trivial
theorem ArmFull.Functions.BXWritePC : True := trivial
theorem ArmFull.Functions.BranchWritePC : True := trivial
theorem ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_immediate : True := trivial
theorem ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_register : True := trivial
end BttAuto
#btt_gen_fast ArmFull.Functions.AArch64_BranchAddr
#btt_gen_fast ArmFull.Functions.BRBEBranch
#btt_gen_fast ArmFull.Functions.HaveBRBExt
#btt_gen_fast ArmFull.Functions.HaveStatisticalProfiling
#btt_gen_fast ArmFull.Functions.SPEBranch
#btt_gen_fast ArmFull.Functions.UsingAArch32
#btt_gen_fast ArmFull.Functions.ZeroExtend1
namespace BP
set_option maxRecDepth 100000
theorem hint_Branch (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) : BttKeep (Hint_Branch b) := by
  unfold Hint_Branch; btt_free
theorem branchTo {k_N : Nat} (target : BitVec k_N) (b : BranchType) (c : Bool) (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (BranchTo target b c) := by
  unfold BranchTo; btt_free
theorem branchToAddr {k_N : Nat} (target : BitVec k_N) (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (BranchToAddr target b) := by
  unfold BranchToAddr; btt_free
end BP

-- the callees of the remaining parametric functions (each function is last in its callee-first order)
#btt_gen_fast_slice ArmFull.Functions.BXWritePC 0 277
#btt_gen_fast_slice ArmFull.Functions.BranchWritePC 0 276
#btt_gen_fast_slice ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_immediate 0 1673
#btt_gen_fast_slice ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_register 0 1752

namespace BP
set_option maxRecDepth 100000
theorem bxWritePC (a : BitVec 32) (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (BXWritePC a b) := by
  unfold BXWritePC; btt_free
theorem branchWritePC (a : BitVec 32) (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (BranchWritePC a b) := by
  unfold BranchWritePC; btt_free
theorem branchImm (b : BranchType) (offset : BitVec 64) (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (execute_aarch64_instrs_branch_unconditional_immediate b offset) := by
  unfold execute_aarch64_instrs_branch_unconditional_immediate; btt_free
theorem branchReg (b : BranchType) (m n : Nat) (pac sp keyA : Bool) (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (execute_aarch64_instrs_branch_unconditional_register b m n pac sp keyA) := by
  unfold execute_aarch64_instrs_branch_unconditional_register; btt_free
end BP

/-- `BttAuto.f : ∀ xs, BttKeep (f xs)` for every monadic Sail function reachable from `root`. -/
macro "#btt_gen " root:ident : command =>
  `(#prop_gen $root IsaWitness.Std.UserView.Btt.BttKeep IsaWitness.Std.UserView.Btt.BttAuto by btt_free)
macro "#btt_gen_stage " root:ident small:num big:num stage:num part:num : command =>
  `(#prop_gen_stage $root IsaWitness.Std.UserView.Btt.BttKeep IsaWitness.Std.UserView.Btt.BttAuto $small $big $stage $part by btt_free)


end IsaWitness.Std.UserView.Btt
