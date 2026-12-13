module
public import IsaWitness.Forms.Kit.Raises.Rules
public import IsaWitness.Cycle.Interface.S3.Calls

/-!
# View-quiet rules for the kit control heads (cycle-design S3 V2: per-form `viewQuiet_ok`)

The `Prog.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm` counterparts of the kit walker
rules. Disjointness from `entryReadLocs` is proved once here for every common footprint (`SEE`,
`gpr`, `z`, `xFp`, `FPSR`, `SP_EL0`, `speFp`, `BTypeNext`, `BTypeCompatible`, `Branchtypetaken`,
`_PC`/`__BranchTaken`, `GCSPR_EL0`), so per-form modules run zero `decide` over `entryReadLocs`.
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Forms

namespace IsaWitness.Forms.Kit.ViewQuiet.Rules
public section

def VQ (p : Prog) : Prop :=
  p.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm

theorem of_vq {p : Prog} (h : VQ p) :
    p.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm := h

/-! ### Disjointness helpers (proved once over fixed `entryReadLocs`) -/

def DisjLoc (l : Loc) : Prop :=
  ∀ r ∈ Exception.Iesb.entryReadLocs, UserView.LocAlg.overlap r l = false

def DisjFp (fp : Footprint) : Prop :=
  ∀ r ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false

theorem disj_nil : DisjFp [] := fun _ _ _ h => nomatch h

theorem disj_cons {a : Loc} {as : List Loc} (ha : DisjLoc a) (has : DisjFp as) :
    DisjFp (a :: as) := fun r hr l hl => by
  rcases List.mem_cons.mp hl with rfl | h
  · exact ha r hr
  · exact has r hr l h

theorem disj_append {xs ys : List Loc} (hx : DisjFp xs) (hy : DisjFp ys) :
    DisjFp (xs ++ ys) := fun r hr l hl => by
  rcases List.mem_append.mp hl with h | h
  · exact hx r hr l h
  · exact hy r hr l h

theorem disj_gpr_all :
    (List.finRange 31).all (fun i =>
      Exception.Iesb.entryReadLocs.all (fun r =>
        !UserView.LocAlg.overlap r (Loc.gpr i))) = true := by
  decide

theorem disj_gpr (i : Fin 31) : DisjLoc (Loc.gpr i) := fun r hr => by
  have h1 := List.all_eq_true.mp disj_gpr_all i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 r hr
  simpa using h2

theorem disj_z_all :
    (List.finRange 32).all (fun i =>
      Exception.Iesb.entryReadLocs.all (fun r =>
        !UserView.LocAlg.overlap r (Loc.z i))) = true := by
  decide

theorem disj_z (i : Fin 32) : DisjLoc (Loc.z i) := fun r hr => by
  have h1 := List.all_eq_true.mp disj_z_all i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 r hr
  simpa using h2

theorem disj_xFp (d : BitVec 5) : DisjFp (Impl.LdstKit.xFp d) := by
  unfold Impl.LdstKit.xFp
  split
  · exact disj_cons (disj_gpr _) disj_nil
  · exact disj_nil

theorem disj_see : DisjFp Impl.BtiStep.seeFootprint := by
  unfold DisjFp; decide

theorem disj_fpsr : DisjFp [Loc.field RField.FPSR] := by
  unfold DisjFp; decide

theorem disj_sp : DisjFp Impl.LdstKit.spFp := by
  unfold DisjFp; decide

theorem disj_spe : DisjFp Impl.LdstKit.speFp := by
  unfold DisjFp; decide

theorem disj_bTypeNext : DisjFp [Loc.field RField.BTypeNext] := by
  unfold DisjFp; decide

theorem disj_bTypeCompatible : DisjFp [Loc.field RField.BTypeCompatible] := by
  unfold DisjFp; decide

theorem disj_branchtypetaken : DisjFp [Loc.field RField.Branchtypetaken] := by
  unfold DisjFp; decide

theorem disj_target : DisjFp [Loc.field RField._PC, Loc.field RField.__BranchTaken] := by
  unfold DisjFp; decide

theorem disj_gcspr : DisjFp [Loc.bBitVec_64 Model.Bank_BitVec_64.GCSPR_EL0] := by
  unfold DisjFp; decide

theorem disj_of_bool (l : Loc)
    (h : Exception.Iesb.entryReadLocs.all (fun r => !UserView.LocAlg.overlap r l) = true) :
    DisjLoc l := fun r hr => by
  simpa using List.all_eq_true.mp h r hr

theorem late_done : Prog.Late .done := ⟨.done, .done⟩

/-! ### One lemma per `Prog` constructor -/

theorem done : VQ .done := trivial
theorem setRegs_late {g fp} {k : Prog} (hl : k.Late) : VQ (.setRegs g fp k) := Or.inr hl
theorem setRegs_disj {g fp} {k : Prog} (hd : DisjFp fp) (hk : VQ k) : VQ (.setRegs g fp k) :=
  Or.inl ⟨hd, hk⟩
theorem bump {site} {k : Prog} (h : VQ k) : VQ (.bump site k) := h
theorem skip {ks} {k : Prog} (h : VQ k) : VQ (.skip ks k) := h
theorem peek {α : Type} {f : Model.Regs → α} {k : α → Prog} (h : ∀ v, VQ (k v)) :
    VQ (.peek f k) := h
theorem choose {α : Type} {site} {u : Undef α} {k : α → Prog} (h : ∀ v, VQ (k v)) :
    VQ (.choose site u k) := h
theorem test {c} {t e : Prog} (ht : VQ t) (he : VQ e) : VQ (.test c t e) := ⟨ht, he⟩
theorem call_nonTerm {α : Type} {c : State → Call α} {k : α → Prog}
    (hc : ∀ s, ¬ PartTakenTerm (c s)) (h : ∀ v, VQ (k v)) : VQ (.call c k) :=
  Or.inl ⟨hc, h⟩
theorem call_term {α : Type} {c : State → Call α} {k : α → Prog}
    (hc : ∀ s, PartTakenTerm (c s)) (h : ∀ v, (k v).Late) : VQ (.call c k) :=
  Or.inr ⟨hc, h⟩
theorem raise {e} : VQ (.raise e) := trivial

theorem closed : Impl.SimdControlFacts.ControlClosed VQ :=
  ⟨fun ht he => test ht he, fun h => bump h⟩

/-! ### Kit control heads -/

theorem askEL2 {k : Bool → Prog} (h : ∀ b, VQ (k b)) : VQ (Impl.SimdAccess.askEL2 k) :=
  Impl.SimdControlFacts.askEL2 closed h
theorem askHost {k : Bool → Prog} (h : ∀ b, VQ (k b)) : VQ (Impl.SimdAccess.askHost k) :=
  Impl.SimdControlFacts.askHost closed h
theorem askFullA64 {k : Bool → Prog} (h : ∀ b, VQ (k b)) : VQ (Impl.SimdAccess.askFullA64 k) :=
  Impl.SimdControlFacts.askFullA64 closed h
theorem askEL0Mode {k : Bool → Prog} (h : ∀ b, VQ (k b)) : VQ (Impl.VectorEnable.askEL0Mode k) :=
  Impl.SimdControlFacts.askEL0Mode closed h
theorem queryMode (stream : Bool) {k : Bool → Prog} (h : ∀ b, VQ (k b)) :
    VQ (Impl.VectorEnable.queryMode stream k) :=
  Impl.SimdControlFacts.queryMode closed stream h
theorem askEnabled {k : Bool → Prog} (h : ∀ b, VQ (k b)) : VQ (Impl.VectorEnable.askEnabled k) :=
  Impl.SimdControlFacts.askEnabled closed h
theorem lengthSetup (stream : Bool) {p : Prog} (h : VQ p) :
    VQ (Impl.SimdLength.lengthSetup stream p) :=
  Impl.SimdControlFacts.lengthSetup closed stream h
theorem fpTrap (el : BitVec 2) : VQ (Impl.SimdAccess.fpTrap el) :=
  call_nonTerm (fun _ h => h) (fun _ => done)
theorem undef : VQ (Prog.raise (fun _ => .Error_Undefined ())) := trivial
theorem streamingTrap : VQ Impl.SimdAccess.streamingTrap :=
  IsaWitness.Forms.Kit.Raises.Facts.streamingTrap closed (fun _ => by
    unfold Impl.SimdAccess.enterStreamingTrap
    exact choose fun _ => choose fun _ => choose fun _ =>
      call_nonTerm (fun _ h => h) fun _ => done)
theorem checkEL3 {p : Prog} (h : VQ p) : VQ (Impl.SimdAccess.checkEL3 p) :=
  Impl.SimdControlFacts.checkEL3 closed h fpTrap undef
theorem checkCptr {p : Prog} (h : VQ p) : VQ (Impl.SimdAccess.checkCptr p) :=
  IsaWitness.Forms.Kit.Raises.Facts.checkCptr closed h fpTrap undef
theorem checkFpen {p : Prog} (h : VQ p) : VQ (Impl.SimdAccess.checkFpen p) :=
  IsaWitness.Forms.Kit.Raises.Facts.checkFpen closed h fpTrap undef
theorem checkStreaming {p : Prog} (h : VQ p) : VQ (Impl.SimdAccess.checkStreaming p) :=
  IsaWitness.Forms.Kit.Raises.Facts.checkStreaming closed h streamingTrap
theorem checkAdvSimd {p : Prog} (h : VQ p) : VQ (Impl.SimdAccess.checkAdvSimd p) :=
  checkFpen (checkStreaming h)
theorem bumps (sites : List Nat) {p : Prog} (h : VQ p) : VQ (sites.foldr Prog.bump p) :=
  closed.bumps sites h

theorem eodW {p : Prog} (bti : Bool) (h : VQ p) : VQ (Impl.EodCases.eodW bti p) := by
  cases bti
  · exact h
  · exact test (call_nonTerm (fun _ h => h) fun _ => h) h

theorem cuStep (site : Nat) (overlap bti : Bool) (k : Bool → Prog) (h : ∀ b, VQ (k b)) :
    VQ (Impl.LdstKit.ExclStoreCU.cuStep site overlap bti k) := by
  cases overlap
  · exact h false
  · unfold Impl.LdstKit.ExclStoreCU.cuStep
    refine choose fun rank => ?_
    cases Impl.LdstKit.pairAction rank <;> first | exact h _ | exact eodW bti raise

theorem rangeProgram {α : Type} (count : Nat) (step : Nat → α → (α → Prog) → Prog) (accum : α)
    (next : α → Prog) (each : ∀ i a k, (∀ v, VQ (k v)) → VQ (step i a k))
    (finish : ∀ a, VQ (next a)) : VQ (Impl.RangeTransfer.program count step accum next) :=
  Impl.RangeTransfer.program_property VQ count step accum next each finish

/-- Strict view-quietness: every `setRegs` is disjoint from `entryReadLocs` and every `call` is
non-terminal (so `Prog.thenProg p q` preserves `VQ` for any `VQ q`). -/
def StrictVQ : Prog → Prop
  | .done => True
  | .setRegs _ fp k => DisjFp fp ∧ StrictVQ k
  | .bump _ k => StrictVQ k
  | .skip _ k => StrictVQ k
  | .peek _ k => ∀ v, StrictVQ (k v)
  | .choose _ _ k => ∀ v, StrictVQ (k v)
  | .test _ t e => StrictVQ t ∧ StrictVQ e
  | .call c k => (∀ s, ¬ PartTakenTerm (c s)) ∧ ∀ v, StrictVQ (k v)
  | .raise _ => True

theorem strict_closed : Impl.SimdControlFacts.ControlClosed StrictVQ :=
  ⟨fun ht he => ⟨ht, he⟩, fun h => h⟩

theorem strict_writeV {n : Nat} (i : Fin 32) (value : Model.Regs → BitVec n) :
    StrictVQ (Impl.SimdReg.writeV i value) := by
  have hst (vlen : Model.Regs → Int) : StrictVQ (Impl.SimdReg.storeWith i (fun s => value s.regs)
  vlen) :=
    fun _ => ⟨disj_cons (disj_z i) disj_nil, trivial⟩
  unfold Impl.SimdReg.writeV Impl.SimdAccess.testRegs
  exact ⟨Impl.SimdControlFacts.lengthSetup strict_closed _
      (Impl.SimdControlFacts.askEnabled strict_closed fun _ => hst _),
    Impl.SimdControlFacts.lengthSetup strict_closed _
      (Impl.SimdControlFacts.askEnabled strict_closed fun _ => hst _)⟩

theorem strict_speSIMDFPTail : StrictVQ Impl.LdstKit.speSIMDFPTail := by
  unfold Impl.LdstKit.speSIMDFPTail
  exact ⟨⟨disj_spe, trivial⟩, trivial⟩

theorem thenProg {p q : Prog} (hp : StrictVQ p) (hq : VQ q) :
    VQ (Impl.Prog.thenProg p q) := by
  induction p with
  | done => exact hq
  | setRegs _ _ _ ih => exact Or.inl ⟨hp.1, ih hp.2⟩
  | bump _ _ ih => exact ih hp
  | skip _ _ ih => exact ih hp
  | peek _ _ ih => exact fun v => ih v (hp v)
  | choose _ _ _ ih => exact fun v => ih v (hp v)
  | test _ _ _ iht ihe => exact ⟨iht hp.1, ihe hp.2⟩
  | call _ _ ih => exact Or.inl ⟨hp.1, fun v => ih v (hp.2 v)⟩
  | raise _ => exact trivial

end
end IsaWitness.Forms.Kit.ViewQuiet.Rules
