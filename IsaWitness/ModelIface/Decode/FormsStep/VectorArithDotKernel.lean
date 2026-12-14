/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.RangeTransfer

/-!
# `FormsStep` kernel for DotProduct, MixedDotProduct, MatrixMultiplyAccumulate, IntegerReciprocal
    (12 forms; D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hSVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
variable [hRT : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]

theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem bit2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have upper : x.toNat < 4 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases vals with h | h | h | h <;>
    · have hx : x = BitVec.ofNat 2 x.toNat := by simp
      rw [hx, h]; decide

theorem bit1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have upper : x.toNat < 2 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases vals with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

theorem bumpsState_regs (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).regs = s.regs := by
  induction ks generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem run_bumps (ks : List Nat) (p : Prog) (s : State) :
    (BtiStep.bumps ks p).run s = p.run (BtiStep.bumpsState ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem prog_run_bump (site : Nat) (k : Prog) (s : State) :
    (Prog.bump site k).run s = k.run (bumpState site s) := rfl

theorem prog_run_peek {α : Type} (f : Regs → α) (k : α → Prog) (s : State) :
    (Prog.peek f k).run s = (k (f s.regs)).run s := rfl

theorem prog_run_choose {α : Type} (site : Nat) (u : Undef α) (k : α → Prog) (s : State) :
    (Prog.choose site u k).run s =
      EStateM.bind (PreSail.occLabel site) (fun lbl =>
        EStateM.bind (u.run lbl) (fun v => (k v).run)) s := rfl

private def PreservesRegs (p : Prog) : Prop :=
  ∀ s t, p.run s = .ok () t → t.regs = s.regs

private theorem done_preserves : PreservesRegs .done := by
  intro s t h; cases h; rfl

private theorem testRegs_preserves (c : Regs → Bool) {p q : Prog}
    (hp : PreservesRegs p) (hq : PreservesRegs q) : PreservesRegs (testRegs c p q) := by
  intro s t h
  cases hc : c s.regs
  · exact hq s t (by simpa only [testRegs, Prog.run, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, hc, Bool.false_eq_true, ↓reduceIte] using h)
  · exact hp s t (by simpa only [testRegs, Prog.run, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, hc, ↓reduceIte] using h)

private theorem askEL2_preserves {k : Bool → Prog} (h : ∀ b, PreservesRegs (k b)) :
    PreservesRegs (askEL2 k) := by
  intro s t hrun
  rw [hSA.askEL2_run] at hrun
  exact (h _ _ _ hrun).trans (bumpsState_regs _ _)

private theorem askHost_preserves {k : Bool → Prog} (h : ∀ b, PreservesRegs (k b)) :
    PreservesRegs (askHost k) := by
  intro s t hrun
  rw [hSA.askHost_run] at hrun
  exact (h _ _ _ hrun).trans (bumpsState_regs _ _)

private theorem askFullA64_preserves {k : Bool → Prog} (h : ∀ b, PreservesRegs (k b)) :
    PreservesRegs (askFullA64 k) := by
  unfold askFullA64
  apply testRegs_preserves _ _ (h false)
  have h3 : PreservesRegs (testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)) :=
    testRegs_preserves _ (h true) (h false)
  have h2 : PreservesRegs (askEL2 fun enabled => if enabled then
      testRegs fullA64El2 (testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)) (k
          false)
      else testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)) := by
    apply askEL2_preserves; intro b; cases b
    · exact h3
    · exact testRegs_preserves _ h3 (h false)
  apply askHost_preserves; intro b; cases b
  · exact testRegs_preserves _ h2 (h false)
  · exact h2

private theorem enterStreamingTrap_preserves (el : BitVec 2) : PreservesRegs (enterStreamingTrap
    el) := by
  intro s t h
  simp only [enterStreamingTrap, Prog.run, bind, EStateM.bind, Call.run, Exc.run] at h
  repeat (split at h <;> try cases h)
  rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ htake
  obtain ⟨_, _, he⟩ := (hAE.ae_take el _ _ 0).err _
  rw [he] at htake; cases htake

theorem checkAdvSimd_regs (s t : State) (h0 : s.regs.PSTATE.EL = EL0)
    (h32 : Regime.noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (h : AArch64_CheckFPAdvSIMDEnabled () s = .ok () t) : t.regs = s.regs := by
  have he := hSA.checkAdvSimd_run .done s h0 h32 h64
  have hrun : (checkFpen (checkStreaming .done)).run s = .ok () t := by
    change (checkAdvSimd .done).run s = .ok () t
    rw [← he]; simp [EStateM.bind, h, Prog.run, pure, EStateM.pure]
  rw [← hSA.checkFpen_run _ s h0 h32 h64] at hrun
  cases hf : AArch64_CheckFPEnabled () s with
  | error e u => simp only [EStateM.bind, hf] at hrun; cases hrun
  | ok _ u =>
    simp only [EStateM.bind, hf] at hrun
    have hu := hSA.checkFPEnabled_regs s u h0 h32 h64 hf
    have hst : PreservesRegs streamingTrap :=
      askEL2_preserves (fun b => by
        cases b
        · exact enterStreamingTrap_preserves EL1
        · exact testRegs_preserves _ (enterStreamingTrap_preserves EL2)
            (enterStreamingTrap_preserves EL1))
    have hcs : PreservesRegs (checkStreaming .done) :=
      testRegs_preserves _ (askFullA64_preserves (fun b => by
        cases b
        · exact hst
        · exact done_preserves)) done_preserves
    exact (hcs u t hrun).trans hu

namespace DotProduct

inductive Source where
  | uniform
  | indexed (group : Fin 4)

def lanes (wide : Bool) : Nat := if wide then 4 else 2

def Source.width (source : Source) (wide : Bool) : Nat :=
  match source with | .uniform => dataSize wide | .indexed _ => 128

def Source.group (source : Source) (lane : Nat) : Nat :=
  match source with | .uniform => lane | .indexed i => i.val

def Source.sites (source : Source) : Nat × Nat :=
  match source with | .uniform => (4763, 4764) | .indexed _ => (4765, 4766)

def byteVal (signed : Bool) {w : Nat} (x : BitVec w) (i : Nat) : Int :=
  if signed then (element x i 8).toInt else (element x i 8).toNat

def dot {w v : Nat} (signed : Bool) (a : BitVec w) (b : BitVec v) (e g : Nat) : Int :=
  (List.range' 0 4).foldl (fun acc i => acc + byteVal signed a (4 * e + i) * byteVal signed b (4 *
      g + i)) 0

def update {w v : Nat} (signed : Bool) (a : BitVec w) (b : BitVec v) (e g : Nat) (acc : BitVec w) :
    BitVec w := insert acc e 32 (BitVec.addInt (element acc e 32) (dot signed a b e g))

noncomputable def model (source : Source) (wide signed : Bool) (d n m : Fin 32) : SailM Unit :=
  match source with
  | .uniform => execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp
      d.val (dataSize wide) (lanes wide) 32 m.val n.val signed
  | .indexed g => execute_aarch64_instrs_vector_arithmetic_binary_element_dotp
      d.val (dataSize wide) (lanes wide) 32 g.val m.val n.val signed


private theorem Source.legal (source : Source) (wide : Bool) : SimdReg.Width (source.width wide)
    := by
  cases source
  · exact dataSize_legal wide
  · exact dataSize_legal true

private def Source.groupAt (source : Source) (lane : Int) : Int :=
  match source with | .uniform => lane | .indexed i => i.val

private theorem Source.groupAt_nat (source : Source) (lane : Nat) :
    source.groupAt lane = (source.group lane : Int) := by cases source <;> rfl

private theorem lane_fit (wide : Bool) (lane : Nat) (inside : lane < lanes wide) :
    (lane + 1) * 32 ≤ dataSize wide := by
  cases wide <;> simp only [lanes, dataSize, Bool.false_eq_true, ↓reduceIte] at inside ⊢ <;> omega

private theorem group_fit (source : Source) (wide : Bool) (lane : Nat) (inside : lane < lanes
    wide) :
    (source.group lane + 1) * 32 ≤ source.width wide := by
  cases source with
  | uniform => exact lane_fit wide lane inside
  | indexed group =>
    have hi := group.isLt
    change (group.val + 1) * 32 ≤ 128
    omega

private abbrev Sum := Int × Int × Int

private def byteStep {w v : Nat} (signed : Bool) (a : BitVec w) (b : BitVec v) (e g : Nat)
    (i : Nat) (acc : Sum) : Sum :=
  let x := byteVal signed a (4 * e + i)
  let y := byteVal signed b (4 * g + i)
  (x, y, acc.2.2 + x * y)

private noncomputable def innerBody {w v : Nat} (signed : Bool) (a : BitVec w) (b : BitVec v) (e g
    : Int)
    (i : Int) (acc : Sum) : SailM (ForInStep Sum) := do
  let out ← do
    let (x, y) ← if signed then do
      let x ← Sail.BitVec.castWidth (m := 8) <$> Elem_read a (4 * e + i) 8
      let y ← Sail.BitVec.castWidth (m := 8) <$> Elem_read b (4 * g + i) 8
      pure (x.toInt, y.toInt)
      else do
        let x ← Sail.BitVec.castWidth (m := 8) <$> Elem_read a (4 * e + i) 8
        let y ← Sail.BitVec.castWidth (m := 8) <$> Elem_read b (4 * g + i) 8
        pure ((x.toNat : Int), (y.toNat : Int))
    pure (x, y, acc.2.2 + x * y)
  pure (.yield out)

private theorem innerBody_run {w v : Nat} (signed : Bool) (a : BitVec w) (b : BitVec v)
    (e g : Nat) (ha : (e + 1) * 32 ≤ w) (hb : (g + 1) * 32 ≤ v)
    (i : Nat) (hi : i < 4) (acc : Sum) (s : State) :
    innerBody signed a b e g i acc s = .ok (.yield (byteStep signed a b e g i acc)) s := by
  have ea : (4 * e + i + 1) * 8 ≤ w := by omega
  have eb : (4 * g + i + 1) * 8 ≤ v := by omega
  have ra := element_run a (4 * e + i) 8 ea s
  have rb := element_run b (4 * g + i) 8 eb s
  have posA : (4 * (e : Int) + i) = ((4 * e + i : Nat) : Int) :=
    (Int.ofNat_add_ofNat (4 * e) i)
  have posB : (4 * (g : Int) + i) = ((4 * g + i : Nat) : Int) :=
    (Int.ofNat_add_ofNat (4 * g) i)
  cases signed <;>
    simp only [innerBody, byteStep, byteVal, Bool.false_eq_true, ↓reduceIte, Bind.bind,
        EStateM.bind,
      Functor.map, EStateM.map, posA, posB, ra, rb, Sail.BitVec.castWidth_eq, pure, EStateM.pure]

private noncomputable def innerLoop {w v : Nat} (signed : Bool) (a : BitVec w) (b : BitVec v) (e g
    : Int)
    (x y : Int) : SailM Sum :=
  forIn (m := SailM) (RangeFold.bounds 4) (x, y, 0) (innerBody signed a b e g)

private theorem innerLoop_run {w v : Nat} (signed : Bool) (a : BitVec w) (b : BitVec v)
    (e g : Nat) (ha : (e + 1) * 32 ≤ w) (hb : (g + 1) * 32 ≤ v)
    (x y : Int) (s : State) :
    (do let result ← innerLoop signed a b e g x y
        pure result.2.2 : SailM Int) s = .ok (dot signed a b e g) s := by
  simp only [innerLoop, EStateM.bind, Bind.bind, v10RangeFoldRunN _ _ _ (innerBody_run signed a b
      e g ha hb),
    pure, EStateM.pure]
  exact congrArg (fun v => EStateM.Result.ok v s)
    (fold_project (List.range' 0 4) (fun v : Sum => v.2.2) (fun acc i => byteStep signed a b e g i
        acc)
      (fun acc i => acc + byteVal signed a (4 * e + i) * byteVal signed b (4 * g + i))
      (fun _ _ => rfl) (x, y, 0))

private noncomputable def laneModel (source : Source) (wide signed : Bool)
    (a : BitVec (dataSize wide)) (b : BitVec (source.width wide))
    (e : Int) (acc : BitVec (dataSize wide)) : SailM (BitVec (dataSize wide)) := do
  let x ← undefined_int_at (← PreSail.occLabel source.sites.1) ()
  let y ← undefined_int_at (← PreSail.occLabel source.sites.2) ()
  let product ← innerLoop signed a b e (source.groupAt e) x y
  let word ← Sail.BitVec.castWidth (m := 32) <$> Elem_read acc e 32
  Elem_set acc e 32 (Sail.BitVec.castWidth (BitVec.addInt word product.2.2))

def laneProg (source : Source) (wide signed : Bool) (a : BitVec (dataSize wide))
    (b : BitVec (source.width wide)) (e : Nat) (acc : BitVec (dataSize wide))
    (next : BitVec (dataSize wide) → Prog) : Prog :=
  .bump source.sites.1 (.bump source.sites.2 (next (update signed a b e (source.group e) acc)))

private theorem laneModel_run (source : Source) (wide signed : Bool) (a : BitVec (dataSize wide))
    (b : BitVec (source.width wide)) (e : Nat) (inside : e < lanes wide)
    (acc : BitVec (dataSize wide)) (m : BitVec (dataSize wide) → SailM Unit)
    (k : BitVec (dataSize wide) → Prog) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (next : ∀ v t, ReadyBtiStep.ExecutionConfig t.regs → m v t = (k v).run t) :
    EStateM.bind (laneModel source wide signed a b e acc) m s =
      (laneProg source wide signed a b e acc k).run s := by
  let out := bumpState source.sites.2 (bumpState source.sites.1 s)
  have cfgOut : ReadyBtiStep.ExecutionConfig out.regs := cfg
  have ha := lane_fit wide e inside
  have hb := group_fit source wide e inside
  simp only [laneModel, laneProg, Source.groupAt_nat, Bind.bind, EStateM.bind, prog_run_bump,
      occLabel_run,
    PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure,
        EStateM.pure]
  generalize hx : oracleChoiceSource.chooseAt _ (nextLabel source.sites.1 s) (bumpState
      source.sites.1 s).choiceState = x
  generalize hy : oracleChoiceSource.chooseAt _ (nextLabel source.sites.2 (bumpState
      source.sites.1 s)) out.choiceState = y
  have sum := innerLoop_run signed a b e (source.group e) ha hb x y out
  cases hn : innerLoop signed a b e (source.group e) x y out with
  | error err t =>
    simp only [Bind.bind, EStateM.bind, hn] at sum
    cases sum
  | ok v t =>
    simp only [Bind.bind, EStateM.bind, hn, pure, EStateM.pure, EStateM.Result.ok.injEq] at sum
    obtain ⟨total, sameState⟩ := sum
    subst t
    simp only [Functor.map, EStateM.map, element_run acc e 32 ha,
      Sail.BitVec.castWidth_eq, total, insert_run acc e 32 _ ha]
    exact next _ out cfgOut

noncomputable def laneProgram (source : Source) (wide signed : Bool) (d : Fin 32)
    (a : BitVec (dataSize wide)) (b : BitVec (source.width wide)) (seed : BitVec (dataSize wide))
        : Prog :=
  RangeTransfer.program (lanes wide) (laneProg source wide signed a b) seed
    (fun v => SimdReg.writeV d (fun _ => v))

private noncomputable def phase (source : Source) (wide signed : Bool) (d n m : Fin 32) : SailM
    Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← Sail.BitVec.castWidth (m := dataSize wide) <$> V_read n.val (dataSize wide)
  let b ← Sail.BitVec.castWidth (m := source.width wide) <$> V_read m.val (source.width wide)
  let seed ← Sail.BitVec.castWidth (m := dataSize wide) <$> V_read d.val (dataSize wide)
  let final ← RangeTransfer.model (lanes wide) (laneModel source wide signed a b) seed
  V_set d.val (dataSize wide) (Sail.BitVec.castWidth final)

private theorem model_eq (source : Source) (wide signed : Bool) (d n m : Fin 32) :
    model source wide signed d n m = phase source wide signed d n m := by
  cases source <;> cases signed <;>
    simp only [model, phase, execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp,
      execute_aarch64_instrs_vector_arithmetic_binary_element_dotp, laneModel, innerLoop, innerBody,
      Source.width, Source.groupAt, Source.sites, RangeTransfer.model, RangeFold.bounds,
          map_eq_pure_bind,
      bind_assoc, pure_bind, bind_pure, Sail.BitVec.castWidth_eq]
  all_goals delta innerBody
  all_goals
    try simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      show Sail.Int.toNatChecked ((Int.ofNat 32).ediv 4) = 8 from rfl,
      map_eq_pure_bind, pure_bind, bind_pure, bind_assoc, Sail.BitVec.castWidth_eq]
  all_goals rfl

noncomputable def program (source : Source) (wide signed : Bool) (d n m : Fin 32) : Prog :=
  checkAdvSimd (.peek (readV n (dataSize wide)) (fun a =>
    .peek (readV m (source.width wide)) (fun b =>
      .peek (readV d (dataSize wide)) (laneProgram source wide signed d a b))))

theorem model_run (source : Source) (wide signed : Bool) (d n m : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) : model source wide signed d n m s = (program
        source wide signed d n m).run s := by
  rw [model_eq, program, ← hSA.checkAdvSimd_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err t => simp only [phase, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked]
  | ok u t =>
    have kept := checkAdvSimd_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 checked
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [kept]
    simp only [phase, CheckFPAdvSIMDEnabled64, Bind.bind, EStateM.bind, checked, Functor.map,
        EStateM.map,
      readV_run n _ (dataSize_legal wide), readV_run m _ (source.legal wide),
      readV_run d _ (dataSize_legal wide), Sail.BitVec.castWidth_eq, prog_run_peek]
    change EStateM.bind (RangeTransfer.model (lanes wide)
      (laneModel source wide signed (readV n _ t.regs) (readV m _ t.regs)) (readV d _ t.regs))
      (fun v => V_set d.val (dataSize wide) v) t = _
    apply hRT.model_run (lanes wide) _ id _ (fun _ t => ReadyBtiStep.ExecutionConfig t.regs)
    · exact laneModel_run source wide signed _ _
    · exact cfgT
    · intro a t ready
      exact hSVS.writeV_run d (dataSize_legal wide) (fun _ => a) t ready





end DotProduct

namespace MixedDotProduct
set_option autoImplicit false
set_option maxRecDepth 1024

inductive Source where
  | uniform
  | indexed (unsignedA : Bool) (group : Fin 4)

abbrev Source.width (src : Source) (wide : Bool) : Nat :=
  match src with
  | .uniform => dataSize wide
  | .indexed _ _ => 128

def Source.group (src : Source) (e : Nat) : Nat :=
  match src with
  | .uniform => e
  | .indexed _ group => group.val

def Source.unsignedA (src : Source) : Bool :=
  match src with
  | .uniform => true
  | .indexed unsignedA _ => unsignedA

def Source.site (src : Source) : Nat :=
  match src with
  | .uniform => 5028
  | .indexed _ _ => 5012

def lane {w v : Nat} (src : Source) (a : BitVec w) (b : BitVec v) (e : Nat)
    (acc : BitVec 32) : BitVec 32 :=
  (List.range' 0 4).foldl
    (fun sum k => BitVec.addInt sum
      (extendedLane src.unsignedA (element a (4 * e + k) 8) *
        extendedLane (!src.unsignedA) (element b (4 * src.group e + k) 8))) acc

def laneValue (src : Source) (wide : Bool)
    (a c : BitVec (dataSize wide)) (b : BitVec (src.width wide)) (e : Nat) : BitVec 32 :=
  lane src a b e (element c e 32)

def result (src : Source) (wide : Bool)
    (a c : BitVec (dataSize wide)) (b : BitVec (src.width wide)) : BitVec (dataSize wide) :=
  (List.range' 0 (DotProduct.lanes wide)).foldl
    (fun out e => insert out e 32 (laneValue src wide a c b e)) 0

def value (src : Source) (wide : Bool) (d n m : Fin 32) (r : Regs) : BitVec (dataSize wide) :=
  result src wide (readV n (dataSize wide) r) (readV d (dataSize wide) r)
    (readV m (src.width wide) r)

noncomputable def model (src : Source) (wide : Bool) (d n m : Fin 32) : SailM Unit :=
  match src with
  | .uniform => execute_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot
      d.val (dataSize wide) (DotProduct.lanes wide) m.val n.val
  | .indexed unsignedA group =>
      execute_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp
      d.val (dataSize wide) (DotProduct.lanes wide) group.val m.val n.val unsignedA (!unsignedA)

set_option autoImplicit false
set_option maxRecDepth 1024

private theorem Source.legal (src : Source) (wide : Bool) : Width (src.width wide) := by
  cases src
  · exact dataSize_legal wide
  · exact dataSize_legal true

private theorem lanes_cover (wide : Bool) : DotProduct.lanes wide * 32 = dataSize wide := by
  cases wide <;> decide

private noncomputable def byteBody {w v : Nat} (src : Source) (a : BitVec w) (b : BitVec v)
    (e k : Int) (acc : BitVec 32) : SailM (ForInStep (BitVec 32)) := do
  let out ← match src with
    | .uniform => do
      let x ← Elem_read a (4 * e + k) 8
      let xv : Int := x.toNat
      let y ← Elem_read b (4 * e + k) 8
      let yv : Int := y.toInt
      pure (BitVec.addInt acc (xv * yv))
    | .indexed unsignedA group => do
      let x ← Elem_read a (4 * e + k) 8
      let xv ← asl_Int x unsignedA
      let y ← Elem_read b (4 * (group.val : Int) + k) 8
      let yv ← asl_Int y (!unsignedA)
      pure (BitVec.addInt acc (xv * yv))
  pure (.yield out)

private theorem byteBody_run {w v : Nat} (src : Source) (a : BitVec w) (b : BitVec v)
    (e : Nat) (ha : (e + 1) * 32 ≤ w) (hb : (src.group e + 1) * 32 ≤ v)
    (k : Nat) (hk : k < 4) (acc : BitVec 32) (s : State) :
    byteBody src a b e k acc s =
      .ok (.yield (BitVec.addInt acc
        (extendedLane src.unsignedA (element a (4 * e + k) 8) *
          extendedLane (!src.unsignedA) (element b (4 * src.group e + k) 8)))) s := by
  have ra := element_run a (4 * e + k) 8 (by omega) s
  have rb := element_run b (4 * src.group e + k) 8 (by omega) s
  have eqA : 4 * (e : Int) + k = ((4 * e + k : Nat) : Int) := Int.ofNat_add_ofNat (4 * e) k
  have eqB : 4 * (src.group e : Int) + k = ((4 * src.group e + k : Nat) : Int) :=
    Int.ofNat_add_ofNat (4 * src.group e) k
  cases src <;>
    simp only [Source.group] at rb eqB ⊢
  · simp only [byteBody, eqA, bind, EStateM.bind, ra, rb, Source.unsignedA,
      extendedLane, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
  · simp only [byteBody, eqA, eqB, bind, EStateM.bind, ra, rb, Source.unsignedA,
      extendedLane_run (by decide : 0 < 8), pure, EStateM.pure]

private noncomputable def byteLoop {w v : Nat} (src : Source) (a : BitVec w) (b : BitVec v)
    (e : Int) (acc : BitVec 32) : SailM (BitVec 32) :=
  EStateM.bind (forIn (m := SailM) (RangeFold.bounds 4) acc (byteBody src a b e)) pure

private theorem byteLoop_run {w v : Nat} (src : Source) (a : BitVec w) (b : BitVec v)
    (e : Nat) (ha : (e + 1) * 32 ≤ w) (hb : (src.group e + 1) * 32 ≤ v)
    (acc : BitVec 32) (s : State) :
    byteLoop src a b e acc s = .ok (lane src a b e acc) s := by
  simp only [byteLoop, EStateM.bind, v10RangeFoldRunN _ _ _ (byteBody_run src a b e ha hb),
    lane, pure, EStateM.pure]

private noncomputable def laneBody (src : Source) (wide : Bool)
    (a c : BitVec (dataSize wide)) (b : BitVec (src.width wide))
    (e : Int) (seed : BitVec (dataSize wide)) : SailM (ForInStep (BitVec (dataSize wide))) := do
  let out ← do
    let res ← Elem_read c e 32
    let res ← byteLoop src a b e res
    Elem_set seed e 32 res
  pure (.yield out)

private theorem laneBody_run (src : Source) (wide : Bool)
    (a c : BitVec (dataSize wide)) (b : BitVec (src.width wide))
    (e : Nat) (inside : e < DotProduct.lanes wide) (seed : BitVec (dataSize wide)) (s : State) :
    laneBody src wide a c b e seed s = .ok (.yield (insert seed e 32 (laneValue src wide a c b
        e))) s := by
  have fits : (e + 1) * 32 ≤ dataSize wide := by have := lanes_cover wide; omega
  have groupFits : (src.group e + 1) * 32 ≤ src.width wide := by
    cases src with
    | uniform => exact fits
    | indexed _ g =>
      change (g.val + 1) * 32 ≤ 128
      have := g.isLt
      omega
  simp only [laneBody, laneValue, bind, EStateM.bind, element_run c e 32 fits,
    byteLoop_run src a b e fits groupFits, insert_run seed e 32 _ fits, pure, EStateM.pure]

private noncomputable def laneLoop (src : Source) (wide : Bool)
    (a c : BitVec (dataSize wide)) (b : BitVec (src.width wide))
    (seed : BitVec (dataSize wide)) : SailM (BitVec (dataSize wide)) :=
  EStateM.bind (forIn (m := SailM) (RangeFold.bounds (DotProduct.lanes wide)) seed
    (laneBody src wide a c b)) pure

private theorem laneLoop_run (src : Source) (wide : Bool)
    (a c : BitVec (dataSize wide)) (b : BitVec (src.width wide))
    (seed : BitVec (dataSize wide)) (s : State) :
    laneLoop src wide a c b seed s = .ok (result src wide a c b) s := by
  simp only [laneLoop, EStateM.bind, v10RangeFoldRunN _ _ _ (laneBody_run src wide a c b),
    pure, EStateM.pure, result, insert_aligned _ _ _ (by decide : 0 < 32)]
  exact congrArg (fun x => EStateM.Result.ok x s)
    (fold_seed (laneValue src wide a c b) (by decide : 0 < 32) (lanes_cover wide) seed 0)


private noncomputable def readSource (src : Source) (wide : Bool) (m : Fin 32) :
    SailM (BitVec (src.width wide)) :=
  match src with
  | .uniform => Sail.BitVec.castWidth <$> V_read m.val (dataSize wide)
  | .indexed _ _ => V_read m.val 128

private noncomputable def phases (src : Source) (wide : Bool) (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← Sail.BitVec.castWidth <$> V_read n.val (dataSize wide)
  let b ← readSource src wide m
  let c ← Sail.BitVec.castWidth <$> V_read d.val (dataSize wide)
  let seed ← Sail.BitVec.castWidth <$> undefined_bitvector_at (← PreSail.occLabel src.site)
    (Sail.Int.toNatChecked (dataSize wide : Int))
  let out ← laneLoop src wide a c b seed
  V_set d.val (dataSize wide) (Sail.BitVec.castWidth out)

private noncomputable def uniformLoop (w elements : Nat) (operand1 operand2 operand3 result :
    BitVec w) : SailM (BitVec w) := (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Nat := (Sail.Int.toNatChecked ((elements -i 1)))
    (do
      let mut loop_vars := result
      for e in [loop_e_lower:loop_e_upper:1]i do
        let result := loop_vars
        loop_vars ← do
          let res ← (( do (Elem_read operand3 e 32) ) : SailM (BitVec 32) )
          let res ← (( do
            let loop_b_lower : Nat := 0
            let loop_b_upper : Nat := 3
            (do
              let mut loop_vars_1 := res
              for b in [loop_b_lower:loop_b_upper:1]i do
                let res := loop_vars_1
                loop_vars_1 ← do
                  let w__0 ← (( do (Elem_read operand1 ((4 *i e) +i b) 8) ) : SailM (BitVec 8) )
                  let element1 : Int := (BitVec.toNat w__0)
                  let w__1 ← (( do (Elem_read operand2 ((4 *i e) +i b) 8) ) : SailM (BitVec 8) )
                  let element2 : Int := (BitVec.toInt w__1)
                  let res : (BitVec 32) := (BitVec.addInt res (element1 *i element2))
                  (pure (res))
              (pure loop_vars_1)) ) : SailM (BitVec 32) )
          (Elem_set result e 32 res)
      (pure loop_vars)) ) : SailM (BitVec w))

private noncomputable def indexedLoop (w elements i : Nat) (op1_unsigned op2_unsigned : Bool)
    (operand1 : BitVec w)
    (operand2 : BitVec 128) (operand3 result : BitVec w) : SailM (BitVec w) := (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Nat := (Sail.Int.toNatChecked ((elements -i 1)))
    (do
      let mut loop_vars := result
      for e in [loop_e_lower:loop_e_upper:1]i do
        let result := loop_vars
        loop_vars ← do
          let res ← (( do (Elem_read operand3 e 32) ) : SailM (BitVec 32) )
          let res ← (( do
            let loop_b_lower : Nat := 0
            let loop_b_upper : Nat := 3
            (do
              let mut loop_vars_1 := res
              for b in [loop_b_lower:loop_b_upper:1]i do
                let res := loop_vars_1
                loop_vars_1 ← do
                  let w__0 ← (( do (Elem_read operand1 ((4 *i e) +i b) 8) ) : SailM (BitVec 8) )
                  let element1 ← (( do (asl_Int w__0 op1_unsigned) ) : SailM Int )
                  let w__1 ← (( do (Elem_read operand2 ((4 *i i) +i b) 8) ) : SailM (BitVec 8) )
                  let element2 ← (( do (asl_Int w__1 op2_unsigned) ) : SailM Int )
                  let res : (BitVec 32) := (BitVec.addInt res (element1 *i element2))
                  (pure (res))
              (pure loop_vars_1)) ) : SailM (BitVec 32) )
          (Elem_set result e 32 res)
      (pure loop_vars)) ) : SailM (BitVec w))

private theorem uniformLoop_eq (wide : Bool) (a b c seed : BitVec (dataSize wide)) :
    uniformLoop (dataSize wide) (DotProduct.lanes wide) a b c seed =
      laneLoop .uniform wide a c b seed := by
  cases wide <;> unfold uniformLoop laneLoop laneBody byteLoop byteBody RangeFold.bounds <;> rfl

private theorem indexedLoop_eq (wide unsignedA : Bool) (g : Fin 4)
    (a c seed : BitVec (dataSize wide)) (b : BitVec 128) :
    indexedLoop (dataSize wide) (DotProduct.lanes wide) g.val unsignedA (!unsignedA) a b c seed =
      laneLoop (.indexed unsignedA g) wide a c b seed := by
  cases wide <;> unfold indexedLoop laneLoop laneBody byteLoop byteBody RangeFold.bounds <;> rfl

private theorem model_eq (src : Source) (wide : Bool) (d n m : Fin 32) :
    model src wide d n m = phases src wide d n m := by
  cases src with
  | uniform =>
    let w := dataSize wide
    change (do
      CheckFPAdvSIMDEnabled64 ()
      let a ← Sail.BitVec.castWidth <$> V_read n.val w
      let b ← Sail.BitVec.castWidth <$> V_read m.val w
      let c ← Sail.BitVec.castWidth <$> V_read d.val w
      let seed ← Sail.BitVec.castWidth <$> undefined_bitvector_at (← PreSail.occLabel 5028)
        (Sail.Int.toNatChecked (w : Int))
      let out ← uniformLoop w (DotProduct.lanes wide) a b c seed
      V_set d.val w (Sail.BitVec.castWidth out) : SailM Unit) = _
    simp only [uniformLoop_eq, phases, readSource, Source.site, w] <;> rfl
  | indexed unsignedA group =>
    let w := dataSize wide
    change (do
      CheckFPAdvSIMDEnabled64 ()
      let a ← Sail.BitVec.castWidth <$> V_read n.val w
      let b ← V_read m.val 128
      let c ← Sail.BitVec.castWidth <$> V_read d.val w
      let seed ← Sail.BitVec.castWidth <$> undefined_bitvector_at (← PreSail.occLabel 5012)
        (Sail.Int.toNatChecked (w : Int))
      let out ← indexedLoop w (DotProduct.lanes wide) group.val unsignedA (!unsignedA) a b c seed
      V_set d.val w (Sail.BitVec.castWidth out) : SailM Unit) = _
    simp only [indexedLoop_eq, phases, readSource, Source.site, w] <;> rfl

theorem model_run (src : Source) (wide : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (model src wide d n m) [src.site] d (value src wide d n m) := by
  intro s
  rw [model_eq]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok op t =>
    have read (reg : Fin 32) := readV_run reg _ (dataSize_legal wide) t
    have read128 := readV_run m 128 (dataSize_legal true) t
    cases src <;>
      simp only [phases, readSource, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
        Functor.map, EStateM.map, read, read128, Sail.BitVec.castWidth_eq, Source.site,
        occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
        MonadStateOf.get, EStateM.get, pure, EStateM.pure, BtiStep.bumpsState,
        List.foldl, value, Source.width] <;>
      rw [laneLoop_run]

end MixedDotProduct

namespace MatrixMultiplyAccumulate
set_option autoImplicit false
set_option maxRecDepth 1024

def byteProduct (unsignedA unsignedB : Bool) (a b : BitVec 128) (row col k : Nat) : Int :=
  extendedLane unsignedA (element a (8 * row + k) 8) *
    extendedLane unsignedB (element b (8 * col + k) 8)

def dot (unsignedA unsignedB : Bool) (a b : BitVec 128) (row col : Nat)
    (initial : BitVec 32) : BitVec 32 :=
  (List.range' 0 8).foldl
    (fun sum k => BitVec.addInt sum (byteProduct unsignedA unsignedB a b row col k)) initial

def cell (unsignedA unsignedB : Bool) (a b c : BitVec 128) (i : Nat) : BitVec 32 :=
  dot unsignedA unsignedB a b (i / 2) (i % 2) (element c i 32)

def result (unsignedA unsignedB : Bool) (a b c : BitVec 128) : BitVec 128 :=
  (List.range' 0 4).foldl (fun out i => insert out i 32 (cell unsignedA unsignedB a b c i)) 0

/-- The seed, initial sum and initial product sites in MatMulAdd. -/
def sites : List Nat := [837, 838, 839]

def value (unsignedA unsignedB : Bool) (d m n : Fin 32) (r : Regs) : BitVec 128 :=
  result unsignedA unsignedB (readV n 128 r) (readV m 128 r) (readV d 128 r)

noncomputable def model (unsignedA unsignedB : Bool) (d m n : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla
    d.val m.val n.val unsignedA unsignedB

set_option autoImplicit false
set_option maxRecDepth 1024

private abbrev CellCarry := Int × BitVec 32
private abbrev MatrixCarry := Int × BitVec 128 × BitVec 32

private def dotStep (unsignedA unsignedB : Bool) (a b : BitVec 128) (row col : Nat)
    (carry : CellCarry) (k : Nat) : CellCarry :=
  let p := byteProduct unsignedA unsignedB a b row col k
  (p, BitVec.addInt carry.2 p)

private noncomputable def dotBody (op1_unsigned op2_unsigned : Bool)
    (op1 op2 : BitVec 128) (i j k : Int) (carry : CellCarry) : SailM (ForInStep CellCarry) := do
  let (_, sum) := carry
  let out ← do
    let w__1 ← Elem_read op1 (8 * i + k) 8
    let w__2 ← asl_Int w__1 op1_unsigned
    let w__3 ← Elem_read op2 (8 * j + k) 8
    let w__4 ← asl_Int w__3 op2_unsigned
    let prod : Int := w__2 * w__4
    let sum : BitVec 32 := BitVec.addInt sum prod
    pure (prod, sum)
  pure (.yield out)

private theorem dotBody_run (unsignedA unsignedB : Bool) (a b : BitVec 128) (row col : Nat)
    (rowBound : row < 2) (colBound : col < 2) (k : Nat) (laneBound : k < 8)
    (carry : CellCarry) (s : State) :
    dotBody unsignedA unsignedB a b row col k carry s =
      .ok (.yield (dotStep unsignedA unsignedB a b row col carry k)) s := by
  rcases carry with ⟨prior, sum⟩
  have ra := element_run a (8 * row + k) 8 (by omega) s
  have rb := element_run b (8 * col + k) 8 (by omega) s
  have rowIndex : 8 * (row : Int) + k = ((8 * row + k : Nat) : Int) :=
    Int.ofNat_add_ofNat (8 * row) k
  have colIndex : 8 * (col : Int) + k = ((8 * col + k : Nat) : Int) :=
    Int.ofNat_add_ofNat (8 * col) k
  simp only [dotBody, dotStep, byteProduct, rowIndex, colIndex, bind, EStateM.bind, ra, rb,
    extendedLane_run (by decide : 0 < 8), pure, EStateM.pure]

private noncomputable def dotLoop (unsignedA unsignedB : Bool) (a b : BitVec 128)
    (row col : Int) (initial : CellCarry) : SailM CellCarry :=
  EStateM.bind (forIn (m := SailM) (RangeFold.bounds 8) initial
    (dotBody unsignedA unsignedB a b row col)) pure

private theorem dotLoop_run (unsignedA unsignedB : Bool) (a b : BitVec 128) (row col : Nat)
    (rowBound : row < 2) (colBound : col < 2) (initial : CellCarry) (s : State) :
    dotLoop unsignedA unsignedB a b row col initial s =
      .ok ((List.range' 0 8).foldl (dotStep unsignedA unsignedB a b row col) initial) s := by
  simp only [dotLoop, v10RangeFoldRunN _ _ _ (dotBody_run unsignedA unsignedB a b row col rowBound
      colBound),
    EStateM.bind, pure, EStateM.pure]

private theorem fold_dot_snd (unsignedA unsignedB : Bool) (a b : BitVec 128) (row col : Nat)
    (initial : CellCarry) :
    ((List.range' 0 8).foldl (dotStep unsignedA unsignedB a b row col) initial).2 =
      dot unsignedA unsignedB a b row col initial.2 :=
  fold_project (List.range' 0 8) Prod.snd (dotStep unsignedA unsignedB a b row col)
    (fun sum k => BitVec.addInt sum (byteProduct unsignedA unsignedB a b row col k))
    (by intros; rfl) initial

private noncomputable def colBody (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (row col : Int) (carry : MatrixCarry) : SailM (ForInStep MatrixCarry) := do
  let (prod, result, _) := carry
  let out ← do
    let sum ← Elem_read c (2 * row + col) 32
    let (prod, sum) ← dotLoop unsignedA unsignedB a b row col (prod, sum)
    let result ← Elem_set result (2 * row + col) 32 sum
    pure (prod, result, sum)
  pure (.yield out)

private def colStep (unsignedA unsignedB : Bool) (a b c : BitVec 128) (row : Nat)
    (carry : MatrixCarry) (col : Nat) : MatrixCarry :=
  let i := 2 * row + col
  let accumulated := (List.range' 0 8).foldl (dotStep unsignedA unsignedB a b row col)
    (carry.1, element c i 32)
  (accumulated.1, insert carry.2.1 i 32 accumulated.2, accumulated.2)

private theorem colBody_run (unsignedA unsignedB : Bool) (a b c : BitVec 128) (row col : Nat)
    (rowBound : row < 2) (colBound : col < 2) (carry : MatrixCarry) (s : State) :
    colBody unsignedA unsignedB a b c row col carry s =
      .ok (.yield (colStep unsignedA unsignedB a b c row carry col)) s := by
  rcases carry with ⟨prior, seed, sum⟩
  have fits : (2 * row + col + 1) * 32 ≤ 128 := by omega
  have loc : 2 * (row : Int) + col = ((2 * row + col : Nat) : Int) :=
    Int.ofNat_add_ofNat (2 * row) col
  have read := element_run c (2 * row + col) 32 fits s
  have write (word : BitVec 32) := insert_run seed (2 * row + col) 32 word fits s
  simp only [colBody, colStep, loc, bind, EStateM.bind, read,
    dotLoop_run unsignedA unsignedB a b row col rowBound colBound, write, pure, EStateM.pure]

private noncomputable def colLoop (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (row : Int) (initial : MatrixCarry) : SailM MatrixCarry :=
  EStateM.bind (forIn (m := SailM) (RangeFold.bounds 2) initial
    (colBody unsignedA unsignedB a b c row)) pure

private def rowStep (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (carry : MatrixCarry) (row : Nat) : MatrixCarry :=
  (List.range' 0 2).foldl (colStep unsignedA unsignedB a b c row) carry

private theorem colLoop_run (unsignedA unsignedB : Bool) (a b c : BitVec 128) (row : Nat)
    (rowBound : row < 2) (initial : MatrixCarry) (s : State) :
    colLoop unsignedA unsignedB a b c row initial s =
      .ok (rowStep unsignedA unsignedB a b c initial row) s := by
  simp only [colLoop, rowStep, EStateM.bind,
    v10RangeFoldRunN _ _ _ (colBody_run unsignedA unsignedB a b c row · rowBound),
    pure, EStateM.pure]

private noncomputable def rowBody (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (row : Int) (carry : MatrixCarry) : SailM (ForInStep MatrixCarry) := do
  let out ← colLoop unsignedA unsignedB a b c row carry
  pure (.yield out)

private theorem rowBody_run (unsignedA unsignedB : Bool) (a b c : BitVec 128) (row : Nat)
    (rowBound : row < 2) (initial : MatrixCarry) (s : State) :
    rowBody unsignedA unsignedB a b c row initial s =
      .ok (.yield (rowStep unsignedA unsignedB a b c initial row)) s := by
  simp only [rowBody, bind, EStateM.bind, colLoop_run unsignedA unsignedB a b c row rowBound,
    pure, EStateM.pure]

private noncomputable def rowLoop (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (initial : MatrixCarry) : SailM MatrixCarry :=
  EStateM.bind (forIn (m := SailM) (RangeFold.bounds 2) initial
    (rowBody unsignedA unsignedB a b c)) pure

private theorem colStep_output (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (row col : Nat) (carry : MatrixCarry) :
    (colStep unsignedA unsignedB a b c row carry col).2.1 =
      insert carry.2.1 (2 * row + col) 32
        (dot unsignedA unsignedB a b row col (element c (2 * row + col) 32)) := by
  simp only [colStep, fold_dot_snd]

private theorem fold_matrix (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (initial : MatrixCarry) :
    ((List.range' 0 2).foldl (rowStep unsignedA unsignedB a b c) initial).2.1 =
      result unsignedA unsignedB a b c := by
  have seed :
      (List.range' 0 4).foldl
        (fun out i => insert out i 32 (cell unsignedA unsignedB a b c i)) initial.2.1 =
      result unsignedA unsignedB a b c := by
    simp only [result, insert_aligned _ _ _ (by decide : 0 < 32)]
    exact fold_seed (cell unsignedA unsignedB a b c) (by decide : 0 < 32)
      (by decide : 4 * 32 = 128) initial.2.1 0
  rw [← seed]
  simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil,
    rowStep, colStep_output]
  rfl

private theorem rowLoop_run (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (initial : MatrixCarry) (s : State) :
    (do let out ← rowLoop unsignedA unsignedB a b c initial; pure out.2.1 : SailM (BitVec 128)) s =
      .ok (result unsignedA unsignedB a b c) s := by
  simp only [rowLoop, bind, EStateM.bind, v10RangeFoldRunN _ _ _ (rowBody_run unsignedA unsignedB
      a b c),
    pure, EStateM.pure, fold_matrix]

private noncomputable def matPhases (unsignedA unsignedB : Bool) (a b c : BitVec 128) :
    SailM (BitVec 128) := do
  ArmFull.assert ((Sail.BitVec.length b) == 128) "sail-inputs/03-v8_base.sail:13330.20-13330.21"
  let seed ← Sail.BitVec.castWidth <$> undefined_bitvector_at (← PreSail.occLabel 837)
      (Sail.BitVec.length b)
  let sum ← undefined_bitvector_at (← PreSail.occLabel 838) 32
  let prod ← undefined_int_at (← PreSail.occLabel 839) ()
  let (_, out, _) ← rowLoop unsignedA unsignedB a b c (prod, seed, sum)
  pure (Sail.BitVec.castWidth out)

private theorem mat_eq (unsignedA unsignedB : Bool) (a b c : BitVec 128) :
    MatMulAdd c a b unsignedA unsignedB = matPhases unsignedA unsignedB a b c := by
  unfold MatMulAdd matPhases rowLoop rowBody colLoop colBody dotLoop dotBody RangeFold.bounds
  rfl

private theorem matrix_run (unsignedA unsignedB : Bool) (a b c : BitVec 128) (s : State) :
    MatMulAdd c a b unsignedA unsignedB s =
      .ok (result unsignedA unsignedB a b c) (BtiStep.bumpsState sites s) := by
  rw [mat_eq]
  simp only [matPhases, Sail.BitVec.length, beq_self_eq_true, ArmFull.assert, bind, EStateM.bind,
    Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at,
        PreSail.undefined_int_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    Sail.BitVec.castWidth_eq, sites, BtiStep.bumpsState, List.foldl]
  apply rowLoop_run


theorem model_run (unsignedA unsignedB : Bool) (d m n : Fin 32) :
    VectorResult.ResultEquation (model unsignedA unsignedB d m n) sites d
      (value unsignedA unsignedB d m n) := by
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp only [model, execute_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla,
      CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok op t =>
    have read (reg : Fin 32) := readV_run reg 128 (dataSize_legal true) t
    simp only [model, execute_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla,
      CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, read, matrix_run, value]

end MatrixMultiplyAccumulate

namespace IntegerReciprocalEstimate
set_option autoImplicit false

def sqrtArgument (a : Int) : Int :=
  if a < 256 then a * 2 + 1 else (Int.shiftl (Int.shiftr a 1) 1 + 1) * 2

def sqrtContinue (a b : Int) : Bool := decide (a * (b + 1) * (b + 1) < 268435456)

def sqrtWalk (a : Int) : Nat → Int → Int
  | 0, b => b
  | fuel + 1, b => if sqrtContinue a b then sqrtWalk a fuel (b + 1) else b

def sqrtEstimate (a : Int) : Int := (sqrtWalk (sqrtArgument a) 510 512 + 1) / 2

def recipEstimate (a : Int) : Int := (524288 / (a * 2 + 1) + 1) / 2

def estimateArg (operand : BitVec 32) : Int :=
  (Sail.BitVec.extractLsb operand 31 23).toNat

def shortInput (sqrt : Bool) (x : BitVec 32) : Bool :=
  decide (estimateArg x < if sqrt then 128 else 256)

def laneValue (sqrt : Bool) (x : BitVec 32) : BitVec 32 :=
  if shortInput sqrt x then Ones else
    let estimate := if sqrt then sqrtEstimate (estimateArg x) else recipEstimate (estimateArg x)
    integer_subrange estimate 8 0 +++ Zeros (n := 23)

def laneSites (sqrt : Bool) (x : BitVec 32) : List Nat :=
  if sqrt then [818, 819, 820] ++ if shortInput true x then [] else [815, 816]
  else [812, 813, 814] ++ if shortInput false x then [] else [811]

noncomputable def laneModel {real : Type} [SailReal real] (sqrt : Bool) (x : BitVec 32) :
    SailM (BitVec 32) :=
  if sqrt then UnsignedRSqrtEstimate (real := real) x else UnsignedRecipEstimate (real := real) x

set_option autoImplicit false

private theorem shift_even (a : Int) : Int.shiftl (Int.shiftr a 1) 1 = (a / 2) * 2 := by
  rfl

private theorem sqrtArgument_min (a : Int) (low : 128 ≤ a) : 257 ≤ sqrtArgument a := by
  unfold sqrtArgument
  split
  · omega
  · rw [shift_even]; omega

private theorem sqrtContinue_stop (a b : Int) (ha : 257 ≤ a) (hb : 1022 ≤ b) :
    sqrtContinue a b = false := by
  have mul : 257 * 1023 ≤ a * (b + 1) := Int.mul_le_mul ha (by omega) (by decide) (by omega)
  have final : 257 * 1023 * 1023 ≤ a * (b + 1) * (b + 1) :=
    Int.mul_le_mul mul (by omega) (by decide) (by
      exact Int.mul_nonneg (by omega) (by omega))
  simp only [sqrtContinue, decide_eq_false_iff_not]
  omega

private theorem sqrtWalk_spec (a : Int) (ha : 257 ≤ a) (spare : Nat) (hs : 0 < spare) :
    ∀ (fuel : Nat) (b : Int), 512 ≤ b → b ≤ 1022 → 1022 ≤ b + fuel →
      512 ≤ sqrtWalk a fuel b ∧ sqrtWalk a fuel b ≤ 1022 ∧
        sailWhileFuelM (m := SailM) (spare + fuel) (fun x => pure (sqrtContinue a x)) b
          (fun x => pure (x + 1)) = pure (sqrtWalk a fuel b) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b low high reaches
    have stop := sqrtContinue_stop a b ha (by omega)
    cases spare with
    | zero => omega
    | succ k =>
      simp only [sqrtWalk, sailWhileFuelM, pure_bind, stop,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨low, high, trivial⟩
  | succ fuel ih =>
    intro b low high reaches
    rw [Nat.add_succ spare fuel]
    cases step : sqrtContinue a b
    · simp only [sqrtWalk, sailWhileFuelM, pure_bind, step, Bool.false_eq_true, ↓reduceIte]
      exact ⟨low, high, trivial⟩
    · have below : b < 1022 := by
        by_cases before : b < 1022
        · exact before
        · rw [sqrtContinue_stop a b ha (by omega)] at step
          contradiction
      have h := ih (b + 1) (by omega) (by omega) (by omega)
      simpa only [sqrtWalk, sailWhileFuelM, pure_bind, step, ↓reduceIte] using h

private theorem sqrtEstimate_bounds (a : Int) (ha : 128 ≤ a) :
    256 ≤ sqrtEstimate a ∧ sqrtEstimate a < 512 := by
  have h := sqrtWalk_spec (sqrtArgument a) (sqrtArgument_min a ha) 1048066 (by decide)
    510 512 (by decide) (by decide) (by decide)
  unfold sqrtEstimate
  omega

private theorem recipEstimate_bounds (a : Int) (ha : 256 ≤ a) (hb : a < 512) :
    256 ≤ recipEstimate a ∧ recipEstimate a < 512 := by
  unfold recipEstimate
  have denom : 0 < a * 2 + 1 := by omega
  have low : 511 ≤ 524288 / (a * 2 + 1) := by
    apply (Int.le_ediv_iff_mul_le denom).2
    omega
  have high : 524288 / (a * 2 + 1) < 1023 := by
    apply (Int.ediv_lt_iff_lt_mul denom).2
    omega
  omega

private theorem fdiv_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fdiv_int a b = a / b := by
  have an : ¬ a < 0 := by omega
  have bn : ¬ b < 0 := by omega
  simp [fdiv_int, an, bn, Int.tdiv_eq_ediv_of_nonneg ha]

private theorem recipEstimate_run {real : Type} [SailReal real] (a : Int) (ha : 256 ≤ a) (hb : a <
    512) (s : State) :
    RecipEstimate (real := real) a false s = .ok (recipEstimate a) (bumpState 811 s) := by
  have bounds := recipEstimate_bounds a ha hb
  simp only [RecipEstimate, Bool.not_false, ↓reduceIte, ArmFull.assert, PreSail.assert, bind,
      EStateM.bind,
    occLabel_run, PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
    EStateM.get, pure, EStateM.pure, decide_eq_true ha, decide_eq_true hb, Bool.true_and]
  have e : fdiv_int (fdiv_int (2 ^ (19 : Int)) (a * 2 + 1) + 1) 2 = recipEstimate a := by
    change fdiv_int (fdiv_int 524288 (a * 2 + 1) + 1) 2 = recipEstimate a
    rw [fdiv_nonneg 524288 _ (by decide) (by omega), fdiv_nonneg _ 2 (by
      have nonnegative := Int.ediv_nonneg (a := 524288) (b := a * 2 + 1) (by decide) (by omega)
      omega) (by decide)]
    rfl
  rw [e]
  simp [bounds.1, bounds.2, EStateM.pure]

private theorem sqrtEstimate_run {real : Type} [SailReal real] (a : Int)
    (ha : 128 ≤ a) (hb : a < 512) (s : State) :
    RecipSqrtEstimate (real := real) a false s =
      .ok (sqrtEstimate a) (bumpState 816 (bumpState 815 s)) := by
  let norm := sqrtArgument a
  let b := sqrtWalk norm 510 512
  have walk := sqrtWalk_spec norm (sqrtArgument_min a ha) 1048066 (by decide)
    510 512 (by decide) (by decide) (by decide)
  have walked : sailWhileFuelM (m := SailM) 1048576
      (fun x : Int => EStateM.pure (norm * (x + 1) * (x + 1) <b (2 ^ (28 : Int))))
      512 (fun x => EStateM.pure (x + 1)) = EStateM.pure b := walk.2.2
  have final : fdiv_int (b + 1) 2 = sqrtEstimate a :=
    fdiv_nonneg _ _ (by have := walk.1; change 512 ≤ b at this; omega) (by decide)
  have range := sqrtEstimate_bounds a ha
  have branch : (if (a <b 256) then a * 2 + 1 else (Int.shiftl (Int.shiftr a 1) 1 + 1) * 2) = norm
      := by
    simp [norm, sqrtArgument]
  simp only [RecipSqrtEstimate, Bool.not_false, ↓reduceIte, ArmFull.assert, PreSail.assert, bind,
      EStateM.bind,
    occLabel_run, PreSail.undefined_bool_at, PreSail.undefined_int_at, PreSail.chooseAt, get,
        getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure, decide_eq_true ha, decide_eq_true hb,
        Bool.true_and]
  rw [branch, walked]
  simp [final, range.1, range.2, EStateM.pure]

private theorem estimateArg_eq (x : BitVec 32) : estimateArg x = (x.toNat / 8388608 : Nat) := by
  change (((x.toNat >>> 23) % 512 : Nat) : Int) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  have h := x.isLt
  change x.toNat < 4294967296 at h
  omega

private theorem estimateArg_lt (x : BitVec 32) : estimateArg x < 512 := by
  rw [estimateArg_eq]
  have h := x.isLt
  change x.toNat < 4294967296 at h
  omega

private theorem recipGuard (x : BitVec 32) :
    ((BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access x 31])) == 0#1) =
      decide (estimateArg x < 256) := by
  have bit : Sail.BitVec.access x 31 = BitVec.ofBool (x.getLsbD 31) := rfl
  rw [bit, BitVec.getLsbD_succ_last, estimateArg_eq]
  by_cases h : 2147483648 ≤ x.toNat
  · have range : ¬ ((x.toNat / 8388608 : Nat) : Int) < 256 := by omega
    rw [decide_eq_true (show (2 : Nat) ^ 31 ≤ x.toNat from h), decide_eq_false range]
    rfl
  · have range : ((x.toNat / 8388608 : Nat) : Int) < 256 := by omega
    rw [decide_eq_false (show ¬ (2 : Nat) ^ 31 ≤ x.toNat from h), decide_eq_true range]
    rfl

private theorem sqrtGuard (x : BitVec 32) :
    ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb x 31 30)) == 0#2) =
      decide (estimateArg x < 128) := by
  rw [estimateArg_eq]
  have zeroCheck : (Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb x 31 30) == 0#2) =
      decide ((x.toNat >>> 30) % 4 = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    rfl
  rw [zeroCheck, Nat.shiftRight_eq_div_pow]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have h := x.isLt
  change x.toNat < 4294967296 at h
  change x.toNat / 1073741824 % 4 = 0 ↔ ((x.toNat / 8388608 : Nat) : Int) < 128
  omega

theorem laneModel_run {real : Type} [SailReal real] (sqrt : Bool) (x : BitVec 32) (s : State) :
    laneModel (real := real) sqrt x s =
      .ok (laneValue sqrt x) (BtiStep.bumpsState (laneSites sqrt x) s) := by
  have high := estimateArg_lt x
  have widthValid : ((32 : Nat) == 32) = true := rfl
  have rawRecip :
      ((BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access x
        (Sail.Int.toNatChecked (↑(32 : Nat) - 1))])) == 0#1) = decide (estimateArg x < 256) :=
    recipGuard x
  have rawSqrt :
      ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb x
        (Sail.Int.toNatChecked (↑(32 : Nat) - 1)) (Sail.Int.toNatChecked (↑(32 : Nat) - 2)))) ==
            0#2) =
        decide (estimateArg x < 128) := sqrtGuard x
  have arg : ((Sail.BitVec.extractLsb x 31 23).toNat : Int) = estimateArg x := rfl
  cases sqrt
  · by_cases low : estimateArg x < 256
    · simp only [laneModel, Bool.false_eq_true, ↓reduceIte, UnsignedRecipEstimate,
        Sail.BitVec.length,
        ArmFull.assert, PreSail.assert, widthValid, bind, EStateM.bind, Functor.map, EStateM.map,
        occLabel_run, PreSail.undefined_int_at, PreSail.undefined_bool_at,
            PreSail.undefined_bitvector_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
        rawRecip, laneValue, laneSites, shortInput, decide_eq_true low, List.append_nil,
        BtiStep.bumpsState, List.foldl, Sail.BitVec.castWidth_eq] <;> rfl
    · have run (t : State) := recipEstimate_run (real := real) (estimateArg x) (by omega) high t
      simp only [laneModel, Bool.false_eq_true, ↓reduceIte, UnsignedRecipEstimate,
          Sail.BitVec.length,
        ArmFull.assert, PreSail.assert, widthValid, bind, EStateM.bind, Functor.map, EStateM.map,
        occLabel_run, PreSail.undefined_int_at, PreSail.undefined_bool_at,
            PreSail.undefined_bitvector_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
        rawRecip, laneValue, laneSites, shortInput, decide_eq_false low,
        BtiStep.bumpsState, List.foldl, Sail.BitVec.castWidth_eq, arg, run] <;> rfl
  · by_cases low : estimateArg x < 128
    · simp only [laneModel, Bool.false_eq_true, ↓reduceIte, UnsignedRSqrtEstimate,
        Sail.BitVec.length,
        ArmFull.assert, PreSail.assert, widthValid, bind, EStateM.bind, Functor.map, EStateM.map,
        occLabel_run, PreSail.undefined_int_at, PreSail.undefined_bool_at,
            PreSail.undefined_bitvector_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
        rawSqrt, laneValue, laneSites, shortInput, decide_eq_true low, List.append_nil,
        BtiStep.bumpsState, List.foldl, Sail.BitVec.castWidth_eq] <;> rfl
    · have run (t : State) := sqrtEstimate_run (real := real) (estimateArg x) (by omega) high t
      simp only [laneModel, Bool.false_eq_true, ↓reduceIte, UnsignedRSqrtEstimate,
          Sail.BitVec.length,
        ArmFull.assert, PreSail.assert, widthValid, bind, EStateM.bind, Functor.map, EStateM.map,
        occLabel_run, PreSail.undefined_int_at, PreSail.undefined_bool_at,
            PreSail.undefined_bitvector_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
        rawSqrt, laneValue, laneSites, shortInput, decide_eq_false low,
        BtiStep.bumpsState, List.foldl, Sail.BitVec.castWidth_eq, arg, run] <;> rfl

end IntegerReciprocalEstimate

namespace IntegerReciprocalVector
open IntegerReciprocalEstimate
set_option autoImplicit false
set_option maxRecDepth 1024

def seedSite (sqrt : Bool) : Nat := if sqrt then 5026 else 5024
def firstLaneSite (sqrt : Bool) : Nat := if sqrt then 5027 else 5025

noncomputable def model {real : Type} [SailReal real] (sqrt wide : Bool)
    (d n : Fin 32) : SailM Unit :=
  if sqrt then execute_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int
    (real := real) d.val (dataSize wide) (DotProduct.lanes wide : Int) n.val
  else execute_aarch64_instrs_vector_arithmetic_unary_special_recip_int
    (real := real) d.val (dataSize wide) (DotProduct.lanes wide : Int) n.val

open IntegerReciprocalEstimate
set_option autoImplicit false
set_option maxRecDepth 1024

private theorem lane_fits (wide : Bool) (e : Nat) (inside : e < DotProduct.lanes wide) :
    (e + 1) * 32 ≤ dataSize wide := by
  cases wide <;> simp only [DotProduct.lanes, dataSize, Bool.false_eq_true, ↓reduceIte]
      at inside ⊢ <;> omega

private abbrev Carry (w : Nat) := BitVec 32 × BitVec w

private noncomputable def laneStep {real : Type} [SailReal real] {w : Nat} (sqrt : Bool)
    (op : BitVec w) (e : Int) (acc : Carry w) : SailM (Carry w) := do
  let lane ← Elem_read op e 32
  let value ← laneModel (real := real) sqrt lane
  let out ← Elem_set acc.2 e 32 value
  pure (lane, out)

def laneProg {w : Nat} (sqrt : Bool) (op : BitVec w) (e : Nat) (acc : BitVec w)
    (k : BitVec w → Prog) : Prog :=
  let x := element op e 32
  BtiStep.bumps (laneSites sqrt x) (k (insert acc e 32 (laneValue sqrt x)))

private theorem laneStep_run {real : Type} [SailReal real] (sqrt wide : Bool)
    (op : BitVec (dataSize wide)) (e : Nat) (inside : e < DotProduct.lanes wide)
    (acc : Carry (dataSize wide)) (m : Carry (dataSize wide) → SailM Unit)
    (k : BitVec (dataSize wide) → Prog) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (next : ∀ a t, ReadyBtiStep.ExecutionConfig t.regs → m a t = (k a.2).run t) :
    EStateM.bind (laneStep (real := real) sqrt op e acc) m s = (laneProg sqrt op e acc.2 k).run s
        := by
  have fits := lane_fits wide e inside
  let t := BtiStep.bumpsState (laneSites sqrt (element op e 32)) s
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by
    change ReadyBtiStep.ExecutionConfig (BtiStep.bumpsState _ s).regs
    rw [bumpsState_regs]
    exact cfg
  simp only [laneStep, laneProg, bind, EStateM.bind, element_run op e 32 fits,
    laneModel_run, insert_run acc.2 e 32 _ fits, run_bumps, pure, EStateM.pure]
  exact next _ t cfgT

def loopProg (sqrt wide : Bool) (d : Fin 32) (op seed : BitVec (dataSize wide)) : Prog :=
  RangeTransfer.program (DotProduct.lanes wide) (laneProg sqrt op) seed
    (fun x => SimdReg.writeV d (fun _ => x))

private theorem loop_run {real : Type} [SailReal real] (sqrt wide : Bool) (d : Fin 32)
    (op seed : BitVec (dataSize wide)) (first : BitVec 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    EStateM.bind (RangeTransfer.model (DotProduct.lanes wide) (laneStep (real := real) sqrt op)
        (first, seed))
      (fun acc => V_set d.val (dataSize wide) acc.2) s =
      (loopProg sqrt wide d op seed).run s := by
  unfold loopProg
  apply hRT.model_run _ _ Prod.snd _ (fun _ t => ReadyBtiStep.ExecutionConfig t.regs)
  · exact laneStep_run (real := real) sqrt wide op
  · exact cfg
  · intro a t ready
    exact hSVS.writeV_run d (dataSize_legal wide) (fun _ => a.2) t ready

def program (sqrt wide : Bool) (d n : Fin 32) : Prog :=
  checkAdvSimd (.peek (readV n (dataSize wide)) fun op =>
    .choose (seedSite sqrt) (.bits (dataSize wide)) fun seed =>
      .bump (firstLaneSite sqrt) (loopProg sqrt wide d op seed))

private noncomputable def phases {real : Type} [SailReal real] (sqrt wide : Bool)
    (d n : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let op ← Sail.BitVec.castWidth (m := dataSize wide) <$> V_read n.val (dataSize wide)
  let seed ← Sail.BitVec.castWidth (m := dataSize wide) <$> undefined_bitvector_at (←
      PreSail.occLabel (seedSite sqrt))
    (Sail.Int.toNatChecked (dataSize wide : Int))
  let first ← undefined_bitvector_at (← PreSail.occLabel (firstLaneSite sqrt)) 32
  let acc ← RangeTransfer.model (DotProduct.lanes wide) (laneStep (real := real) sqrt op) (first,
      seed)
  V_set d.val (dataSize wide) (Sail.BitVec.castWidth acc.2)

private theorem model_eq {real : Type} [SailReal real] (sqrt wide : Bool) (d n : Fin 32) :
    model (real := real) sqrt wide d n = phases (real := real) sqrt wide d n := by
  cases sqrt <;> cases wide <;>
    simp only [model, phases, execute_aarch64_instrs_vector_arithmetic_unary_special_recip_int,
      execute_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int, RangeTransfer.model,
      laneStep, laneModel, RangeFold.bounds, dataSize, DotProduct.lanes, seedSite, firstLaneSite,
      Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure,
      Sail.BitVec.castWidth_eq] <;> rfl

theorem model_run {real : Type} [SailReal real] (sqrt wide : Bool) (d n : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    model (real := real) sqrt wide d n s = (program sqrt wide d n).run s := by
  rw [model_eq, program, ← hSA.checkAdvSimd_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok u t =>
    have kept := checkAdvSimd_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 checked
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [kept]
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, readV_run n _ (dataSize_legal wide), Sail.BitVec.castWidth_eq,
      occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, prog_run_peek, prog_run_choose,
      Undef.run, prog_run_bump]
    cases wide <;> exact loop_run (real := real) sqrt _ d _ _ _ _ cfgT



end IntegerReciprocalVector

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithDotKernel
