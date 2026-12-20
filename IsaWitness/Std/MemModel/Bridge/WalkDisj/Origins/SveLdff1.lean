/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Cone.C015c
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Cone.C016
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Cone.C017
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Cone.C018
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Cone.C019
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Cone.C020
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.SysOps
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ConeClose1
public noncomputable section
/-!
# D2758: Close all 60 SVE `LDFF1*` functions, `__DecodeA64_SVE`, `__DecodeA64`, and `ExecuteA64`

* `origS_mem_read_nf`: `OrigS OEL0S OEL0S OEL0S (Mem_read addr size acc)` for `accDataReadNFB acc = true`
  (calls `orig_memSingle_read_nf_b` from `MemAll.lean`, covering `firstfault = true` on `LDFF1*`).
* `origS_forInInt_inv`: `ForIn.forIn` over `IntRange` with an `OrigPost`-preserved loop invariant
  `I lv := accDataReadNFB lv.1 = true`.
* Meta driver closing all 60 `execute_LDFF1*` + all 60 `decode_LDFF1*` + `__DecodeA64_SVE` +
  `__DecodeA64` + `GenX.ArmFull.Functions.ExecuteA64`.
-/

open Lean Meta Elab Tactic Command
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply

set_option Elab.async false
set_option maxRecDepth 100000

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

private theorem origS_memSingle_read__1_nf
    (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (aligned ispair : Bool) (hacc : accDataReadNFB accdesc_in = true) :
    OrigS OEL0S OEL0S OEL0S (AArch64_MemSingle_read__1 address size accdesc_in aligned ispair) :=
  origS_oel0S_of_supply
    (RLDirect.ArmFull.Functions.AArch64_MemSingle_read__1 address size accdesc_in aligned ispair).1
    (fun hSup =>
      orig_memSingle_read_nf_b hSup.2.1 (memSingleReadDeps hSup) address size accdesc_in aligned ispair hacc)
    (nosee_memSingle_read__1 address size accdesc_in aligned ispair)

private theorem origS_map_K {α β : Type} (f : α → β) {p : M α}
    (hp : OrigS OEL0S OEL0S OEL0S p) : OrigS OEL0S OEL0S OEL0S (f <$> p) :=
  IsaWitness.Std.MemModel.Bridge.EL0.mapG (C := origSClosedES) f p hp

private theorem origS_memSingle_read_nf
    (address : BitVec 64) (size : Nat) (accdesc : AccessDescriptor) (aligned : Bool)
    (hacc : accDataReadNFB accdesc = true) :
    OrigS OEL0S OEL0S OEL0S (AArch64_MemSingle_read address size accdesc aligned) := by
  unfold AArch64_MemSingle_read
  exact origS_map_K _ (origS_memSingle_read__1_nf address size accdesc aligned false hacc)

/-- `Mem_read__2` under `accDataReadNFB accdesc = true` (covers SVE `LDFF1` `firstfault = true`). -/
theorem origS_mem_read__2_nf
    (address : BitVec 64) (size : Nat) (accdesc : AccessDescriptor)
    (ispair highestAddressfirst : Bool) (hacc : accDataReadNFB accdesc = true) :
    OrigS OEL0S OEL0S OEL0S (Mem_read__2 address size accdesc ispair highestAddressfirst) := by
  unfold Mem_read__2
  simp only [bind_assoc, pure_bind]
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_ite_gen _ _ _ (fun _ => origS_bind OEL0S _ _ (by o_prove) (fun f => origS_bind_noret _ _ (origS_weaken _ (GenN.ArmFull.Functions.AArch64_Abort _ f) (fun _ _ _ h => oel0_idle h.2) (oimp_refl OFF)) (fun _ => by mr_direct))) (fun _ => ?_)
  refine origS_bind OEL0S _ _ ?_ (fun _ => by o_prove)
  refine origS_ite_gen _ _ _ (fun _ => ?_) (fun _ => ?_)
  · refine origS_bind OEL0S _ _ (origS_map_K _ (origS_memSingle_read__1_nf _ _ _ _ _ hacc)) (fun _ => ?_)
    refine origS_bind OEL0S _ _ (origS_map_K _ (origS_memSingle_read__1_nf _ _ _ _ _ hacc)) (fun _ => ?_)
    o_prove
  · refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
    refine origS_bind OEL0S _ _ (by o_prove) (fun w5 => ?_)
    refine origS_ite_gen _ _ _ (fun _ => origS_map_K _ (origS_memSingle_read__1_nf _ _ _ _ _ hacc)) (fun _ => ?_)
    refine origS_ite_gen _ _ _ (fun _ => ?_) (fun _ => ?_)
    · refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
      refine origS_bind OEL0S _ _ ?_ (fun _ => by o_prove)
      refine origS_ite_gen _ _ _ (fun _ => ?_) (fun _ => ?_)
      · refine origS_bind OEL0S _ _ (origS_map_K _ (origS_memSingle_read_nf _ _ _ _ hacc)) (fun _ => ?_)
        refine origS_bind OEL0S _ _ (origS_map_K _ (origS_memSingle_read_nf _ _ _ _ hacc)) (fun _ => by o_prove)
      · refine origS_bind OEL0S _ _ (origS_map_K _ (origS_memSingle_read_nf _ _ _ _ hacc)) (fun _ => ?_)
        refine origS_bind OEL0S _ _ (origS_map_K _ (origS_memSingle_read_nf _ _ _ _ hacc)) (fun _ => by o_prove)
    · refine origS_ite_gen _ _ _ (fun _ => origS_map_K _ (origS_memSingle_read__1_nf _ _ _ _ _ hacc)) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
      refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
      refine origS_ite_gen _ _ _ (fun _ => ?_) (fun _ => ?_)
      · refine origS_bind OEL0S _ _ (IsaWitness.Std.MemModel.Bridge.EL0.forInIntG (C := origSClosedES) _ _ _ fun _ _ =>
          origS_bind OEL0S _ _ (origS_memSingle_read_nf _ _ _ _ hacc) (fun _ => by o_prove)) (fun _ => ?_)
        refine origS_bind OEL0S _ _ (IsaWitness.Std.MemModel.Bridge.EL0.forInIntG (C := origSClosedES) _ _ _ fun _ _ =>
          origS_bind OEL0S _ _ (origS_memSingle_read_nf _ _ _ _ hacc) (fun _ => by o_prove)) (fun _ => by o_prove)
      · refine origS_bind OEL0S _ _ (origS_memSingle_read_nf _ _ _ _ hacc) (fun _ => ?_)
        refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
        refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
        refine origS_bind OEL0S _ _ (IsaWitness.Std.MemModel.Bridge.EL0.forInIntG (C := origSClosedES) _ _ _ fun _ _ =>
          origS_bind OEL0S _ _ (origS_memSingle_read_nf _ _ _ _ hacc) (fun _ => by o_prove)) (fun _ => by o_prove)


/-- `Mem_read` under `accDataReadNFB accdesc = true` (covers SVE `LDFF1` `firstfault = true`). -/
theorem origS_mem_read_nf
    (address : BitVec 64) (size : Nat) (accdesc : AccessDescriptor)
    (hacc : accDataReadNFB accdesc = true) :
    OrigS OEL0S OEL0S OEL0S (Mem_read address size accdesc) := by
  unfold Mem_read
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  exact origS_map_K _ (origS_mem_read__2_nf address size accdesc false false hacc)

/-- `ForIn.forIn` over `IntRange` preserving a loop-state invariant `I : β → Prop`. -/
theorem origS_forInInt_inv {β : Type} (I : β → Prop)
    (r : IntRange) (b : β) (hb : I b) (f : Int → β → M (ForInStep β))
    (hmr : ∀ a c, MemReify (f a c))
    (hf : ∀ a c, I c → OrigS OEL0S OEL0S OEL0S (f a c))
    (hinv : ∀ a c, I c → OrigPost (f a c) (fun st => match st with | .yield c' => I c' | .done _ => True)) :
    OrigS OEL0S OEL0S OEL0S (forIn r b f) := by
  show OrigS OEL0S OEL0S OEL0S (IntRange.forIn' r b (fun a _ c => f a c))
  unfold IntRange.forIn'
  have hmr_loop : ∀ (n : Nat) (c : β) (i : Int) (hs : (i - r.start) % r.step = 0),
      (if r.step > 0 then (r.stop - i + 1).toNat else (i - r.stop + 1).toNat) ≤ n →
      MemReify (IntRange.forIn'.loop r (fun a _ c => f a c) c i hs) := by
    intro n; induction n with
    | zero =>
      intro c i hs hn
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem; exfalso; simp only [Membership.mem] at hmem; split at hn <;> simp_all <;> omega
      · exact mr_pure _
    | succ n ih =>
      intro c i hs hn
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem
        refine mr_bind _ _ (hmr _ _) (fun st => ?_)
        cases st with
        | done c' => exact mr_pure _
        | yield c' =>
          apply ih
          have := r.step_pos; simp only [Membership.mem] at hmem
          split at hn <;> split <;> simp_all <;> omega
      · exact mr_pure _
  have key : ∀ (n : Nat) (c : β) (i : Int) (hs : (i - r.start) % r.step = 0),
      I c → (if r.step > 0 then (r.stop - i + 1).toNat else (i - r.stop + 1).toNat) ≤ n →
      OrigS OEL0S OEL0S OEL0S (IntRange.forIn'.loop r (fun a _ c => f a c) c i hs) := by
    intro n; induction n with
    | zero =>
      intro c i hs _ hn
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem; exfalso; simp only [Membership.mem] at hmem; split at hn <;> simp_all <;> omega
      · exact origS_pure _ ors_oel0S
    | succ n ih =>
      intro c i hs hc hn
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem
        refine origS_bind_post_gen _ _ _ (hinv i c hc) (hf i c hc) (fun st => ?_) (fun st hst => ?_)
        · cases st with
          | done _ => exact mr_pure _
          | yield c' =>
            apply hmr_loop n
            have := r.step_pos; simp only [Membership.mem] at hmem
            split at hn <;> split <;> simp_all <;> omega
        · cases st with
          | done _ => exact origS_pure _ ors_oel0S
          | yield c' =>
            apply ih c' _ _ hst
            have := r.step_pos; simp only [Membership.mem] at hmem
            split at hn <;> split <;> simp_all <;> omega
      · exact origS_pure _ ors_oel0S
  exact key _ b r.start (by simp) hb (Nat.le_refl _)

theorem accDataReadNFB_clearFirst (a : AccessDescriptor) :
    accDataReadNFB { a with first := false } = accDataReadNFB a := rfl


/-- Pure postcondition (ignores `OEL0`, holds on any `p u = .ok a t`). -/
def PurePost {α : Type} (p : M α) (Q : α → Prop) : Prop :=
  ∀ u a t, p u = .ok a t → Q a

theorem origPost_of_purePost {α : Type} {p : M α} {Q : α → Prop} (h : PurePost p Q) : OrigPost p Q :=
  fun _ _ u _ a t hok => h u a t hok

theorem purePost_pure {α : Type} (a : α) {Q : α → Prop} (hq : Q a) : PurePost (pure a) Q := by
  intro u a' t h; cases h; exact hq

theorem purePost_bind {α β : Type} (p : M α) (k : α → M β) {Q : β → Prop}
    (hk : ∀ a, PurePost (k a) Q) : PurePost (p >>= k) Q := by
  intro u b t h
  obtain ⟨a, v, _, hk'⟩ := ok_bind h
  exact hk a v b t hk'

theorem purePost_bind_inv {α β : Type} (p : M α) (k : α → M β) (P : α → Prop) {Q : β → Prop}
    (hp : PurePost p P) (hk : ∀ a, P a → PurePost (k a) Q) : PurePost (p >>= k) Q := by
  intro u b t h
  obtain ⟨a, v, hp', hk'⟩ := ok_bind h
  exact hk a (hp u a v hp') v b t hk'

theorem purePost_ite {α : Type} (c : Prop) [Decidable c] (p q : M α) {Q : α → Prop}
    (hp : c → PurePost p Q) (hq : ¬ c → PurePost q Q) : PurePost (if c then p else q) Q := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact hp hc
  · rw [ite_eq_right hc]; exact hq hc

/-- Walk a `PurePost` goal on an `execute_LDFF1*` loop body, preserving `accDataReadNFB`. -/
elab "ldff1_pure_post" : tactic => do
  let rec go (depth : Nat) : TacticM Unit := do
    if depth == 0 then return
    let g ← getMainGoal
    let t ← g.withContext do instantiateMVars (← g.getType)
    let t ← whnfR t
    unless t.isAppOfArity ``PurePost 3 do return
    let p := (← g.withContext do whnfR (t.getArg! 1))
    if p.isAppOf ``Bind.bind then
      let lhs := p.getArg! 4
      let _rhs := p.getArg! 5
      -- Check if lhs returns a tuple whose first component is AccessDescriptor
      let lhsTy ← g.withContext do inferType lhs
      let retTy := lhsTy.getAppArgs.back!
      let isAccTuple ← g.withContext do
        let rt ← whnfR retTy
        if rt.isAppOfArity ``Prod 2 then
          let fstTy ← whnfR (rt.getArg! 0)
          pure (fstTy.isConstOf ``ArmFull.AccessDescriptor)
        else pure false
      if isAccTuple then
        evalTactic (← `(tactic| refine purePost_bind_inv _ _ (fun x => accDataReadNFB x.1 = true) ?_ (fun _ hacc => ?_)))
        let gs ← getGoals
        for sub in gs do
          setGoals [sub]
          go (depth - 1)
        setGoals (← (← getGoals).filterM (fun m => return !(← m.isAssigned)))
      else
        evalTactic (← `(tactic| refine purePost_bind _ _ (fun _ => ?_)))
        go (depth - 1)
    else if p.isAppOfArity ``ite 5 then
      evalTactic (← `(tactic| refine purePost_ite _ _ _ (fun _ => ?_) (fun _ => ?_)))
      let gs ← getGoals
      for sub in gs do
        setGoals [sub]
        go (depth - 1)
      setGoals (← (← getGoals).filterM (fun m => return !(← m.isAssigned)))
    else if p.isAppOf ``Pure.pure then
      evalTactic (← `(tactic| exact purePost_pure _ (by dsimp only [accDataReadNFB_clearFirst]; assumption)))
    else if p.isLet then
      evalTactic (← `(tactic| dsimp only))
      go (depth - 1)
  go 64

/-- Walk an `OrigS OEL0S OEL0S OEL0S` goal inside an `execute_LDFF1*` loop body with `hacc : accDataReadNFB acc = true`. -/
elab "ldff1_loop_orig" hacc:ident : tactic => do
  let rec go (depth : Nat) : TacticM Unit := do
    if depth == 0 then return
    let g ← getMainGoal
    if ← g.isAssigned then return
    let t ← g.withContext do instantiateMVars (← g.getType)
    let t ← whnfR t
    unless t.isAppOfArity ``OrigS 5 do return
    let p := (← g.withContext do whnfR (t.getArg! 4))
    -- Try o_prove first if p does not mention Mem_read
    if p.find? (fun e => e.isConstOf ``ArmFull.Functions.Mem_read) |>.isNone then
      try
        evalTactic (← `(tactic| o_prove))
        return
      catch _ => pure ()
    if p.isAppOf ``Bind.bind then
      let lhs := p.getArg! 4
      let lhsW ← g.withContext do whnfR lhs
      if lhsW.isAppOf ``Functor.map && (lhsW.find? (fun e => e.isConstOf ``ArmFull.Functions.Mem_read)).isSome then
        evalTactic (← `(tactic| refine origS_bind OEL0S _ _ (origS_map_K _ (origS_mem_read_nf _ _ _ $hacc)) (fun _ => ?_)))
        go (depth - 1)
      else if lhsW.isAppOf ``ArmFull.Functions.Mem_read then
        evalTactic (← `(tactic| refine origS_bind OEL0S _ _ (origS_mem_read_nf _ _ _ $hacc) (fun _ => ?_)))
        go (depth - 1)
      else
        evalTactic (← `(tactic| refine origS_bind OEL0S _ _ ?_ (fun _ => ?_)))
        let gs ← getGoals
        for sub in gs do
          setGoals [sub]
          go (depth - 1)
        setGoals (← (← getGoals).filterM (fun m => return !(← m.isAssigned)))
    else if p.isAppOfArity ``ite 5 then
      evalTactic (← `(tactic| refine origS_ite_gen _ _ _ (fun _ => ?_) (fun _ => ?_)))
      let gs ← getGoals
      for sub in gs do
        setGoals [sub]
        go (depth - 1)
      setGoals (← (← getGoals).filterM (fun m => return !(← m.isAssigned)))
    else if p.isAppOf ``Functor.map && (p.find? (fun e => e.isConstOf ``ArmFull.Functions.Mem_read)).isSome then
      evalTactic (← `(tactic| exact origS_map_K _ (origS_mem_read_nf _ _ _ $hacc)))
    else if p.isAppOf ``ArmFull.Functions.Mem_read then
      evalTactic (← `(tactic| exact origS_mem_read_nf _ _ _ $hacc))
    else
      evalTactic (← `(tactic| o_prove))
  go 64

/-- Prove `Gen.<f>` for an `execute_LDFF1*` function. -/
meta def proveLdff1 (f : Name) : Elab.Command.CommandElabM Unit := do
  let lemName := `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen ++ f
  if (← getEnv).contains lemName then return
  let (ty, val) ← Elab.Command.liftTermElabM do
    let info ← getConstInfo f
    forallTelescope info.type fun xs _ => do
      let app := mkAppN (mkConst f) xs
      let goalTy := mkAppN (mkConst ``OrigS)
        #[mkConst ``OEL0S, mkConst ``OEL0S, mkConst ``OEL0S, mkConst ``Unit, app]
      let g ← mkFreshExprMVar goalTy
      let gs ← Elab.Tactic.run g.mvarId! do
        evalTactic (← `(tactic| unfold $(mkIdent f)))
        evalTactic (← `(tactic| simp only [bind_assoc, pure_bind]))
        -- Walk binds until CreateAccDescSVEFF, then until ForIn.forIn
        let mut foundAcc := false
        for _ in [:40] do
          let mg ← getMainGoal
          if ← mg.isAssigned then break
          let t ← mg.withContext do instantiateMVars (← mg.getType)
          let p := (← mg.withContext do whnfR (t.getArg! 4))
          if !p.isAppOf ``Bind.bind then break
          let lhs := p.getArg! 4
          if lhs.isAppOf ``ArmFull.Functions.CreateAccDescSVEFF then
            evalTactic (← `(tactic|
              refine origS_bind_post_gen _ _ _ (Builders.CreateAccDescSVEFF _ _) (by o_prove)
                (fun _ => by mr_direct) (fun acc hacc0 => ?_)))
            foundAcc := true
          else if foundAcc && lhs.isAppOf ``ForIn.forIn then
            evalTactic (← `(tactic|
              refine origS_bind OEL0S _ _
                (origS_forInInt_inv (fun lv => accDataReadNFB lv.1 = true) _ _ hacc0 _
                  (fun _ _ => by mr_direct)
                  (fun _ lv hacc => by
                    try dsimp only
                    ldff1_loop_orig hacc)
                  (fun _ lv hacc => origPost_of_purePost (by
                    try dsimp only
                    ldff1_pure_post)))
                (fun _ => by o_prove)))
            break
          else
            evalTactic (← `(tactic| refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)))
      unless gs.isEmpty do throwError "proveLdff1 unsolved for {f} ({gs.length} goals)"
      let pf ← instantiateMVars g
      let fullTy ← mkForallFVars xs goalTy
      let fullVal ← mkLambdaFVars xs pf
      return (fullTy, fullVal)
  liftCoreM <| addDecl (.thmDecl {
    name := lemName, levelParams := [], type := ty, value := val
  })

open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Direct in
run_cmd do
  let env ← getEnv
  let order := IsaWitness.Std.Kit.Closure.callOrder env `ArmFull.Functions.__DecodeA64_SVE
  let mut cnt := 0
  for f in order do
    let s := f.toString
    if s.startsWith "ArmFull.Functions.execute_LDFF1" && (s.splitOn ".match_").length == 1 && (s.splitOn "._proof_").length == 1 then
      if !env.contains (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen ++ f) then
        try
          proveLdff1 f
          cnt := cnt + 1
        catch e =>
          IO.println s!"ldff1 fail {f}: {← e.toMessageData.toString}"
  IO.println s!"execute_LDFF1* proved: {cnt}"
  let env ← getEnv
  let todo := order.filter fun f =>
    !env.contains (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen ++ f) &&
    !env.contains (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GenX ++ f) &&
    (let s := f.toString
     s.startsWith "ArmFull.Functions.decode_LDFF1" ||
     s.startsWith "ArmFull.Functions.__DecodeA64_SVE")
  runDirect todo 0

#o_hb 5000000
#o_direct_range ArmFull.Functions.__TopLevel 17074 17077
#o_mode_fn ArmFull.Functions.__DecodeA64 X
#o_mode_fn ArmFull.Functions.AArch64_UndefinedFault N
#o_mode_fn ArmFull.Functions.ExecuteA64 X

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
