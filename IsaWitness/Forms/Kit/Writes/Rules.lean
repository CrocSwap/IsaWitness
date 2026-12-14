module
public import IsaWitness.Forms.Common.Data0
public import IsaWitness.Forms.Kit.Raises.Rules

/-!
# Write-footprint rules for the kit control heads (cycle-design S3 V2: per-form `writes_ok`)

The `Prog.Writes` counterparts of the raise-kind / draw-safety / call-kind rules: one lemma per
`Prog` constructor and one per kit control head. Only `setRegs` has a footprint subset side
condition (`∀ l ∈ fp, l ∈ ws`); control heads do not write registers.
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Writes.Rules
public section

/-! ### Footprint subset helpers -/

theorem sub_nil {ws : List Loc} : ∀ l ∈ ([] : List Loc), l ∈ ws := fun _ h => nomatch h

theorem sub_cons {ws : List Loc} {a : Loc} {as : List Loc} (ha : a ∈ ws)
    (has : ∀ l ∈ as, l ∈ ws) : ∀ l ∈ a :: as, l ∈ ws := fun l hl => by
  rcases List.mem_cons.mp hl with rfl | h
  · exact ha
  · exact has l h

theorem sub_append {ws : List Loc} {xs ys : List Loc} (hx : ∀ l ∈ xs, l ∈ ws)
    (hy : ∀ l ∈ ys, l ∈ ws) : ∀ l ∈ xs ++ ys, l ∈ ws := fun l hl => by
  rcases List.mem_append.mp hl with h | h
  · exact hx l h
  · exact hy l h

theorem gpr_mem_of_all {ws : List Loc}
    (h : (List.finRange 31).all (fun i => decide (Loc.gpr i ∈ ws)) = true) (i : Fin 31) :
    Loc.gpr i ∈ ws :=
  of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

theorem z_mem_of_all {ws : List Loc}
    (h : (List.finRange 32).all (fun i => decide (Loc.z i ∈ ws)) = true) (i : Fin 32) :
    Loc.z i ∈ ws :=
  of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

theorem xFp_sub {ws : List Loc}
    (h : (List.finRange 31).all (fun i => decide (Loc.gpr i ∈ ws)) = true) (d : BitVec 5) :
    ∀ l ∈ LdstKit.xFp d, l ∈ ws := by
  unfold LdstKit.xFp
  split
  · exact sub_cons (gpr_mem_of_all h _) sub_nil
  · exact sub_nil


theorem allZ_userLocs :
    (List.finRange 32).all
      (fun i => decide (Loc.z i ∈ IsaWitness.Forms.Impl.UserView.userLocs)) = true := by
  decide

theorem allGpr_userLocs :
    (List.finRange 31).all
      (fun i => decide (Loc.gpr i ∈ IsaWitness.Forms.Impl.UserView.userLocs)) = true := by
  decide

theorem z_mem_userLocs (i : Fin 32) : Loc.z i ∈ IsaWitness.Forms.Impl.UserView.userLocs :=
  z_mem_of_all allZ_userLocs i

theorem gpr_mem_userLocs (i : Fin 31) : Loc.gpr i ∈ IsaWitness.Forms.Impl.UserView.userLocs :=
  gpr_mem_of_all allGpr_userLocs i

theorem z_mem_userLocs_append (tail : List Loc) (i : Fin 32) :
    Loc.z i ∈ IsaWitness.Forms.Impl.UserView.userLocs ++ tail :=
  List.mem_append_left tail (z_mem_userLocs i)

theorem gpr_mem_userLocs_append (tail : List Loc) (i : Fin 31) :
    Loc.gpr i ∈ IsaWitness.Forms.Impl.UserView.userLocs ++ tail :=
  List.mem_append_left tail (gpr_mem_userLocs i)

theorem xFp_sub_userLocs (d : BitVec 5) :
    ∀ l ∈ LdstKit.xFp d, l ∈ IsaWitness.Forms.Impl.UserView.userLocs :=
  xFp_sub allGpr_userLocs d

theorem xFp_sub_userLocs_append (tail : List Loc) (d : BitVec 5) :
    ∀ l ∈ LdstKit.xFp d, l ∈ IsaWitness.Forms.Impl.UserView.userLocs ++ tail := fun l hl =>
  List.mem_append_left tail (xFp_sub_userLocs d l hl)

theorem see_sub {ws : List Loc} (h : Loc.bInt Model.Bank_Int.SEE ∈ ws) :
    ∀ l ∈ BtiStep.seeFootprint, l ∈ ws :=
  sub_cons h sub_nil

/-! ### One lemma per `Prog` constructor -/

theorem done {ws : List Loc} : Prog.Writes ws .done := .done
theorem setRegs {ws : List Loc} {g fp} {k : Prog} (hf : ∀ l ∈ fp, l ∈ ws) (h : k.Writes ws) :
    (Prog.setRegs g fp k).Writes ws := .setRegs hf h
theorem bump {ws : List Loc} {site} {k : Prog} (h : k.Writes ws) :
    (Prog.bump site k).Writes ws := .bump h
theorem skip {ws : List Loc} {ks} {k : Prog} (h : k.Writes ws) :
    (Prog.skip ks k).Writes ws := .skip h
theorem peek {ws : List Loc} {α : Type} {f : Model.Regs → α} {k : α → Prog}
    (h : ∀ v, (k v).Writes ws) : (Prog.peek f k).Writes ws := .peek h
theorem choose {ws : List Loc} {α : Type} {site} {u : Undef α} {k : α → Prog}
    (h : ∀ v, (k v).Writes ws) : (Prog.choose site u k).Writes ws := .choose h
theorem test {ws : List Loc} {c} {t e : Prog} (ht : t.Writes ws) (he : e.Writes ws) :
    (Prog.test c t e).Writes ws := .test ht he
theorem call {ws : List Loc} {α : Type} {c : State → Call α} {k : α → Prog}
    (h : ∀ v, (k v).Writes ws) : (Prog.call c k).Writes ws := .call h
theorem raise {ws : List Loc} {e} : (Prog.raise e).Writes ws := .raise

theorem closed (ws : List Loc) : SimdControlFacts.ControlClosed (fun p => Prog.Writes ws p) :=
  ⟨fun ht he => .test ht he, fun h => .bump h⟩

/-! ### Kit control heads -/

theorem askEL2 {ws : List Loc} {k : Bool → Prog} (h : ∀ b, (k b).Writes ws) :
    (SimdAccess.askEL2 k).Writes ws :=
  SimdControlFacts.askEL2 (closed ws) h
theorem askHost {ws : List Loc} {k : Bool → Prog} (h : ∀ b, (k b).Writes ws) :
    (SimdAccess.askHost k).Writes ws :=
  SimdControlFacts.askHost (closed ws) h
theorem askFullA64 {ws : List Loc} {k : Bool → Prog} (h : ∀ b, (k b).Writes ws) :
    (SimdAccess.askFullA64 k).Writes ws :=
  SimdControlFacts.askFullA64 (closed ws) h
theorem askEL0Mode {ws : List Loc} {k : Bool → Prog} (h : ∀ b, (k b).Writes ws) :
    (VectorEnable.askEL0Mode k).Writes ws :=
  SimdControlFacts.askEL0Mode (closed ws) h
theorem queryMode {ws : List Loc} (stream : Bool) {k : Bool → Prog}
    (h : ∀ b, (k b).Writes ws) : (VectorEnable.queryMode stream k).Writes ws :=
  SimdControlFacts.queryMode (closed ws) stream h
theorem askEnabled {ws : List Loc} {k : Bool → Prog} (h : ∀ b, (k b).Writes ws) :
    (VectorEnable.askEnabled k).Writes ws :=
  SimdControlFacts.askEnabled (closed ws) h
theorem lengthSetup {ws : List Loc} (stream : Bool) {p : Prog} (h : p.Writes ws) :
    (SimdLength.lengthSetup stream p).Writes ws :=
  SimdControlFacts.lengthSetup (closed ws) stream h
theorem fpTrap {ws : List Loc} (el : BitVec 2) : (SimdAccess.fpTrap el).Writes ws :=
  .call fun _ => .done
theorem undef {ws : List Loc} : (Prog.raise (fun _ => .Error_Undefined ())).Writes ws :=
  .raise
theorem streamingTrap {ws : List Loc} : SimdAccess.streamingTrap.Writes ws :=
  IsaWitness.Forms.Kit.Raises.Facts.streamingTrap (closed ws) (fun _ => by
    unfold SimdAccess.enterStreamingTrap
    exact .choose fun _ => .choose fun _ => .choose fun _ => .call fun _ => .done)
theorem checkEL3 {ws : List Loc} {p : Prog} (h : p.Writes ws) :
    (SimdAccess.checkEL3 p).Writes ws :=
  SimdControlFacts.checkEL3 (closed ws) h fpTrap undef
theorem checkCptr {ws : List Loc} {p : Prog} (h : p.Writes ws) :
    (SimdAccess.checkCptr p).Writes ws :=
  IsaWitness.Forms.Kit.Raises.Facts.checkCptr (closed ws) h fpTrap undef
theorem checkFpen {ws : List Loc} {p : Prog} (h : p.Writes ws) :
    (SimdAccess.checkFpen p).Writes ws :=
  IsaWitness.Forms.Kit.Raises.Facts.checkFpen (closed ws) h fpTrap undef
theorem checkStreaming {ws : List Loc} {p : Prog} (h : p.Writes ws) :
    (SimdAccess.checkStreaming p).Writes ws :=
  IsaWitness.Forms.Kit.Raises.Facts.checkStreaming (closed ws) h streamingTrap
theorem checkAdvSimd {ws : List Loc} {p : Prog} (h : p.Writes ws) :
    (SimdAccess.checkAdvSimd p).Writes ws :=
  checkFpen (checkStreaming h)
theorem bumps {ws : List Loc} (sites : List Nat) {p : Prog} (h : p.Writes ws) :
    (sites.foldr Prog.bump p).Writes ws :=
  (closed ws).bumps sites h

theorem eodW {ws : List Loc} {p : Prog} (bti : Bool) (h : p.Writes ws) :
    (EodCases.eodW bti p).Writes ws := by
  cases bti
  · exact h
  · exact .test (.call fun _ => h) h

theorem cuStep {ws : List Loc} (site : Nat) (overlap bti : Bool) (k : Bool → Prog)
    (h : ∀ b, (k b).Writes ws) : (LdstKit.ExclStoreCU.cuStep site overlap bti k).Writes ws := by
  cases overlap
  · exact h false
  · unfold LdstKit.ExclStoreCU.cuStep
    refine .choose fun rank => ?_
    cases LdstKit.pairAction rank <;> first | exact h _ | exact eodW bti .raise

theorem rangeProgram {ws : List Loc} {α : Type} (count : Nat)
    (step : Nat → α → (α → Prog) → Prog) (accum : α) (next : α → Prog)
    (each : ∀ i a k, (∀ v, (k v).Writes ws) → (step i a k).Writes ws)
    (finish : ∀ a, (next a).Writes ws) :
    (RangeTransfer.program count step accum next).Writes ws :=
  RangeTransfer.program_property (fun p => p.Writes ws) count step accum next each finish

theorem thenProg {ws : List Loc} {p q : Prog} (hp : p.Writes ws) (hq : q.Writes ws) :
    (IsaWitness.Forms.Impl.Prog.thenProg p q).Writes ws := by
  induction hp with
  | done => exact hq
  | setRegs hf _ ih => exact .setRegs hf ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

end
end IsaWitness.Forms.Kit.Writes.Rules
