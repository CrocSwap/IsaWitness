/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.BranchNoMEWitness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.PacAuthKeyLiveness
import all IsaWitness.Chip.GB10.PacAuthLiveness
import all IsaWitness.Chip.GB10.HintPacOutcome
import all IsaWitness.Std.Forms.System.PacHint
import all IsaWitness.Std.Forms.System.PaciaHint
import all IsaWitness.Std.Forms.System.PacibHint
import all IsaWitness.Std.Forms.System.XpacHint
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePac
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePac
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.LeakKey
public import Sail.AbstractRealRat

/-! Concrete GB10 VHE reached-safe state-pair samples for all five PAC hint
certificates (`Autia`, `Autib`, `PaciaHint` / `PACIASP`, `PacibHint` / `PACIBSP`,
and `XpacHint` / `XPACLRI`), proved symbolically without kernel QARMA reduction. -/

namespace IsaWitness.Chip.GB10

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Forms.System
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.Chip IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 400000

private def pacPrivateByte : Nat := 0x80000400

private noncomputable def pacEntryState (see : Int) (value : BitVec 8) : IsaWitness.Std.State :=
  let s := vheWitness see
  { s with mem := s.mem.insert pacPrivateByte value }

private theorem pacLow (see : Int) :
    LowEq (· = pacPrivateByte) (pacEntryState see 0#8) (pacEntryState see 1#8) := by
  refine ⟨(lowEq_refl (· = pacPrivateByte) (pacEntryState see 0#8)).regs, ?_, rfl⟩
  intro pa outside
  have away : (pacPrivateByte == pa) = false := beq_eq_false_iff_ne.mpr (Ne.symm outside)
  simp only [pacEntryState, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, away,
    Bool.false_eq_true, ite_false]

private theorem pacMemNeq (see : Int) :
    (pacEntryState see 0#8).mem.get? pacPrivateByte ≠ (pacEntryState see 1#8).mem.get? pacPrivateByte := by
  simp only [pacEntryState, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
    beq_self_eq_true, ↓reduceIte]
  decide

private theorem pacReadyNoFloor (form : Form) (see : Int) (value : BitVec 8)
    (hlt : see < form.seeIndex) (hfloor : form.seeFloor = none) :
    UserReady form (pacEntryState see value) := by
  have base : UserReady form (vheWitness see) :=
    (gb10_discharges_L1 (vheWitnessMatches see) (vheWitnessMairReady see)).userReady
      form rfl rfl hlt (by intro _ f; rw [hfloor] at f; cases f)
  cases base
  constructor <;> assumption

private theorem pacReadyWithFloor (form : Form) (see : Int) (value : BitVec 8)
    (hlt : see < form.seeIndex) (hge : ∀ fl, form.seeFloor = some fl → fl ≤ see) :
    UserReady form (pacEntryState see value) := by
  have base : UserReady form (vheWitness see) :=
    (gb10_discharges_L1 (vheWitnessMatches see) (vheWitnessMairReady see)).userReady
      form rfl rfl hlt hge
  cases base
  constructor <;> assumption

private theorem btiOnCtx {Fields : Type} {c : Case Fields} (hctx : c.ctx = [.feature .FEAT_BTI true])
    (see : Int) (value : BitVec 8) :
    c.ctx.Holds (pacEntryState see value).regs := by
  intro atom present
  rw [hctx] at present
  have eq : atom = .feature .FEAT_BTI true := List.mem_singleton.mp present
  subst atom
  rfl

private theorem vhe_enIA_zero : _get_SCTLR_EL2_Type_EnIA vheSctlr = 0#1 := by decide
private theorem vhe_enIB_zero : _get_SCTLR_EL2_Type_EnIB vheSctlr = 0#1 := by decide

private theorem myUserCtxCongr {s t : State} (h : Debug.UserCtx s) (heq : t.regs = s.regs) :
    Debug.UserCtx t := by
  cases h; constructor <;> simpa only [heq]

private theorem vhe_base_user (see : Int) (hlo : 104 ≤ see ∨ see = -1) (hhi : see < 1033) :
    Debug.UserCtx (vheWitness see) := by
  have cfg := gb10_discharges_L1 (vheWitnessMatches see) (vheWitnessMairReady see)
  rcases hlo with h104 | rfl
  · have ur := cfg.userReady XpacHint.form rfl rfl hhi (by intro fl h; cases h; exact h104)
    exact ⟨ur.el0, ur.aarch64, ur.noAArch32Above, ur.securityEncoding, ur.aa64el0,
      (by change (0 : Int) ≤ 6 ∧ (6 : Int) ≤ 31; decide)⟩
  · have ur := cfg.userReady Autia.form rfl rfl (by decide) (by intro _ h; cases h)
    exact ⟨ur.el0, ur.aarch64, ur.noAArch32Above, ur.securityEncoding, ur.aa64el0,
      (by change (0 : Int) ≤ 6 ∧ (6 : Int) ≤ 31; decide)⟩

private theorem vhe_base_ns (see : Int) : NonSecureCycle (vheWitness see).regs := by
  refine ⟨by change featureAt (vheWitness see).regs .FEAT_RME = false; rfl,
    by change featureAt (vheWitness see).regs .FEAT_EL3 = true; rfl,
    by change _get_SCR_EL3_Type_NS 0x30501#64 = 1#1; decide⟩

private theorem matches_mod_see_btc (see : Int) (see' : Int) (btc : Bool) :
    MatchesChipCensus gb10
      (Register.BTypeCompatible.set btc (Register.SEE.set see' (vheWitness see).regs)) := by
  refine ⟨witnessPe, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro bits h; cases h; change (⟨0xffffffffffffffff#64, 0x410fd871#64⟩ : RegisterBits 64).holds 0x410fd871#64; decide
  · intro bits h; cases h; change (⟨0xffffffffffffffff#64, 1#64⟩ : RegisterBits 64).holds 1#64; decide
  · intro f v h; change witnessCore.implemented f = some v at h
    change featureAt (vheWitness see).regs f = v; rw [witnessFeature, h]; rfl
  · intro n h; cases h; rfl
  · intro n h; cases h
  · intro n h; cases h; rfl
  · intro counts h; cases h; exact ⟨6, by simp, rfl⟩
  · intro counts h; cases h; exact ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
  · intro bs h; cases h; rfl

private theorem shape_mod_see_btc (s : State) (see see' : Int) (btc : Bool)
    (hregs : s.regs = Register.BTypeCompatible.set btc (Register.SEE.set see' (vheWitness see).regs)) :
    VheWitnessShape s where
  hardware := by rw [hregs]; exact matches_mod_see_btc see see' btc
  hcr := by rw [hregs]; rfl
  tcr := by rw [hregs]; change vheTcrMask.holds vheTcr; decide
  sctlr := by rw [hregs]; change vheSctlrMask.holds vheSctlr; decide
  mair := by rw [hregs]; rfl
  scr := by
    rw [hregs]
    intro bits given; cases given
    change (⟨0x4000000000040403#64, 0x401#64⟩ : RegisterBits 64).holds 0x30501#64; decide

private theorem user_mod_see_btc (s : State) (see see' : Int) (btc : Bool)
    (hlo : 104 ≤ see ∨ see = -1) (hhi : see < 1033)
    (hregs : s.regs = Register.BTypeCompatible.set btc (Register.SEE.set see' (vheWitness see).regs)) :
    Debug.UserCtx s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := vhe_base_user see hlo hhi
  exact ⟨by rw [hregs]; exact h1, by rw [hregs]; exact h2,
    by rw [hregs]; exact h3, by rw [hregs]; exact h4,
    by rw [hregs]; exact h5, by rw [hregs]; exact h6⟩

private theorem ns_mod_see_btc (s : State) (see see' : Int) (btc : Bool)
    (hregs : s.regs = Register.BTypeCompatible.set btc (Register.SEE.set see' (vheWitness see).regs)) :
    NonSecureCycle s.regs := by
  rw [hregs]; exact vhe_base_ns see

private theorem setBtc_self (r : Regs) : Register.BTypeCompatible.set r.BTypeCompatible r = r := by
  cases r; rfl

private theorem btiFault_of_btype0 (s : State) (h : s.regs.PSTATE.BTYPE = 0#2) :
    btiFault s = false := by
  simp [btiFault, h]

private theorem prepareSP_btype0 (rest : Prog) (s : State) (hb : s.regs.PSTATE.BTYPE = 0#2) :
    (PacAddHint.prepareSP rest).run s =
      rest.run { bumpState 1346 s with regs := Register.BTypeCompatible.set false s.regs } := by
  unfold PacAddHint.prepareSP
  simp only [Prog.run_bump, Prog.run_test]
  have hb' : (bumpState 1346 s).regs.PSTATE.BTYPE = 0#2 := hb
  simp only [hb', BitVec.reduceBEq, Bool.false_eq_true, Bool.or_false, ↓reduceIte,
    Prog.run_peek, Prog.run_setRegs]
  rfl

private theorem authKey_disabled_ok (keyA : Bool) (ptr modifier : BitVec 64)
    (s : State) (user : Debug.UserCtx s) (shape : VheWitnessShape s) (ns : NonSecureCycle s.regs)
    (hdis : (if keyA then _get_SCTLR_EL2_Type_EnIA (Register.SCTLR_EL2.get s.regs)
             else _get_SCTLR_EL2_Type_EnIB (Register.SCTLR_EL2.get s.regs)) = 0#1) :
    ∃ t, (if keyA then AuthIA ptr modifier false else AuthIB ptr modifier false) s = .ok ptr t ∧
      t.regs = s.regs := by
  cases keyA
  · simp only [Bool.false_eq_true, ↓reduceIte] at hdis ⊢
    rw [authIB_factor]
    obtain ⟨_, drawA⟩ := boolDraw_ok 1328 s
    obtain ⟨_, drawB⟩ := boolDraw_ok 1329 (bumpState 1328 s)
    obtain ⟨_, drawC⟩ := bitDraw_ok 1330 1 (bumpState 1329 (bumpState 1328 s))
    let c := bumpState 1330 (bumpState 1329 (bumpState 1328 s))
    have cRegs : c.regs = s.regs := rfl
    obtain ⟨after, controls, regs⟩ := pacEl0Controls_run _get_SCTLR_EL1_Type_EnIB _get_SCTLR_EL2_Type_EnIB c
      (myUserCtxCongr user cRegs) (sameVheShape shape cRegs) (cRegs.symm ▸ ns)
    refine ⟨after, ?_, regs.trans cRegs⟩
    change (do let l ← ArmFull.occLabel 1328; undefined_bool_at l () : SailM Bool) _ = .ok _ _ at drawA
    change (do let l ← ArmFull.occLabel 1329; undefined_bool_at l () : SailM Bool) _ = .ok _ _ at drawB
    change (do let l ← ArmFull.occLabel 1330; undefined_bitvector_at l 1 : SailM (BitVec 1)) _ = .ok _ _ at drawC
    unfold authFromControls
    rw [Regime.bind_okS drawA, Regime.bind_okS drawB, Regime.bind_okS drawC,
      readBind, readBind, readBind, Std.pstate_get, cRegs, user.el0, keyControls_el0,
      Regime.bind_okS controls]
    unfold keyContinue
    rw [cRegs, hdis]
    rfl
  · simp only [↓reduceIte] at hdis ⊢
    rw [authIA_factor]
    obtain ⟨_, drawA⟩ := boolDraw_ok 1323 s
    obtain ⟨_, drawB⟩ := boolDraw_ok 1324 (bumpState 1323 s)
    obtain ⟨_, drawC⟩ := bitDraw_ok 1325 1 (bumpState 1324 (bumpState 1323 s))
    let c := bumpState 1325 (bumpState 1324 (bumpState 1323 s))
    have cRegs : c.regs = s.regs := rfl
    obtain ⟨after, controls, regs⟩ := pacEl0Controls_run _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA c
      (myUserCtxCongr user cRegs) (sameVheShape shape cRegs) (cRegs.symm ▸ ns)
    refine ⟨after, ?_, regs.trans cRegs⟩
    change (do let l ← ArmFull.occLabel 1323; undefined_bool_at l () : SailM Bool) _ = .ok _ _ at drawA
    change (do let l ← ArmFull.occLabel 1324; undefined_bool_at l () : SailM Bool) _ = .ok _ _ at drawB
    change (do let l ← ArmFull.occLabel 1325; undefined_bitvector_at l 1 : SailM (BitVec 1)) _ = .ok _ _ at drawC
    unfold authFromControls
    rw [Regime.bind_okS drawA, Regime.bind_okS drawB, Regime.bind_okS drawC,
      readBind, readBind, readBind, Std.pstate_get, cRegs, user.el0, keyControls_el0,
      Regime.bind_okS controls]
    unfold keyContinue
    rw [cRegs, hdis]
    rfl

private theorem addPacKey_disabled_ok (keyA : Bool) (ptr modifier : BitVec 64)
    (s : State) (user : Debug.UserCtx s) (shape : VheWitnessShape s) (ns : NonSecureCycle s.regs)
    (hdis : (if keyA then _get_SCTLR_EL2_Type_EnIA (Register.SCTLR_EL2.get s.regs)
             else _get_SCTLR_EL2_Type_EnIB (Register.SCTLR_EL2.get s.regs)) = 0#1) :
    ∃ t, (if keyA then AddPACIA ptr modifier else AddPACIB ptr modifier) s = .ok ptr t ∧
      t.regs = s.regs := by
  cases keyA
  · simp only [Bool.false_eq_true, ↓reduceIte] at hdis ⊢
    obtain ⟨_, drawA⟩ := boolDraw_ok 1304 s
    obtain ⟨_, drawB⟩ := boolDraw_ok 1305 (bumpState 1304 s)
    obtain ⟨_, drawC⟩ := bitDraw_ok 1306 1 (bumpState 1305 (bumpState 1304 s))
    let c := bumpState 1306 (bumpState 1305 (bumpState 1304 s))
    have cRegs : c.regs = s.regs := rfl
    obtain ⟨after, controls, regs⟩ := pacEl0Controls_run _get_SCTLR_EL1_Type_EnIB _get_SCTLR_EL2_Type_EnIB c
      (myUserCtxCongr user cRegs) (sameVheShape shape cRegs) (cRegs.symm ▸ ns)
    refine ⟨after, ?_, regs.trans cRegs⟩
    change (do let l ← ArmFull.occLabel 1304; undefined_bool_at l () : SailM Bool) _ = .ok _ _ at drawA
    change (do let l ← ArmFull.occLabel 1305; undefined_bool_at l () : SailM Bool) _ = .ok _ _ at drawB
    change (do let l ← ArmFull.occLabel 1306; undefined_bitvector_at l 1 : SailM (BitVec 1)) _ = .ok _ _ at drawC
    unfold AddPACIB
    rw [Regime.bind_okS drawA, Regime.bind_okS drawB, Regime.bind_okS drawC,
      readBind, readBind, readBind, Std.pstate_get, cRegs, user.el0]
    change ((pacEl0Controls _get_SCTLR_EL1_Type_EnIB _get_SCTLR_EL2_Type_EnIB) >>= _) c = _
    rw [Regime.bind_okS controls]
    dsimp only
    rw [cRegs, hdis]
    rfl
  · simp only [↓reduceIte] at hdis ⊢
    obtain ⟨_, drawA⟩ := boolDraw_ok 1299 s
    obtain ⟨_, drawB⟩ := boolDraw_ok 1300 (bumpState 1299 s)
    obtain ⟨_, drawC⟩ := bitDraw_ok 1301 1 (bumpState 1300 (bumpState 1299 s))
    let c := bumpState 1301 (bumpState 1300 (bumpState 1299 s))
    have cRegs : c.regs = s.regs := rfl
    obtain ⟨after, controls, regs⟩ := pacEl0Controls_run _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA c
      (myUserCtxCongr user cRegs) (sameVheShape shape cRegs) (cRegs.symm ▸ ns)
    refine ⟨after, ?_, regs.trans cRegs⟩
    change (do let l ← ArmFull.occLabel 1299; undefined_bool_at l () : SailM Bool) _ = .ok _ _ at drawA
    change (do let l ← ArmFull.occLabel 1300; undefined_bool_at l () : SailM Bool) _ = .ok _ _ at drawB
    change (do let l ← ArmFull.occLabel 1301; undefined_bitvector_at l 1 : SailM (BitVec 1)) _ = .ok _ _ at drawC
    unfold AddPACIA
    rw [Regime.bind_okS drawA, Regime.bind_okS drawB, Regime.bind_okS drawC,
      readBind, readBind, readBind, Std.pstate_get, cRegs, user.el0]
    change ((pacEl0Controls _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA) >>= _) c = _
    rw [Regime.bind_okS controls]
    dsimp only
    rw [cRegs, hdis]
    rfl

-- Abstract symbolic step runners (never unfold `vheWitness` inside `Prog.run`!)
private theorem pacHint_run_of (keyA : Bool) (see : Int) (s0 : State)
    (hb : s0.regs.PSTATE.BTYPE = 0#2)
    (hp : featureAt s0.regs .FEAT_PAuth = true)
    (hcall : ∃ t, (if keyA then AuthIA (PacHint.target .zero s0.regs) (PacHint.modifier .zero s0.regs) false
                   else AuthIB (PacHint.target .zero s0.regs) (PacHint.modifier .zero s0.regs) false)
                   { s0 with regs := Register.SEE.set see s0.regs } =
                   .ok (PacHint.target .zero s0.regs) t ∧ t.regs = Register.SEE.set see s0.regs) :
    ∃ t, (BtiStep.decodePrefix see [] (EodCases.eodW true (PacHint.program keyA .zero))).run s0 = .ok () t ∧
      t.regs._PC = s0.regs._PC := by
  obtain ⟨t, hauth, hregs⟩ := hcall
  refine ⟨{ t with regs := PacHint.output (PacHint.destination .zero) (PacHint.target .zero s0.regs) t.regs }, ?_, ?_⟩
  · simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs]
    have hbti : btiFault { s0 with regs := Register.SEE.set see s0.regs } = false :=
      btiFault_of_btype0 _ hb
    have hpauth : featureAt (Register.SEE.set see s0.regs) .FEAT_PAuth = true := hp
    cases keyA
    · simp only [Bool.false_eq_true, ↓reduceIte] at hauth
      simp only [EodCases.eodW, Prog.run_test, hbti, Bool.false_eq_true, ↓reduceIte,
        PacHint.program, hpauth, PacHint.enabled, Prog.run_peek, Prog.run_call, Call.run,
        PacOp.run, PacHint.key]
      have hauth' : _ = EStateM.Result.ok (PacHint.target .zero s0.regs) t := hauth
      first | (rw [show PacHint.target .zero (Register.SEE.set see s0.regs) = PacHint.target .zero s0.regs from rfl, show PacHint.modifier .zero (Register.SEE.set see s0.regs) = PacHint.modifier .zero s0.regs from rfl, hauth']; rfl)
    · simp only [↓reduceIte] at hauth
      simp only [EodCases.eodW, Prog.run_test, hbti, Bool.false_eq_true, ↓reduceIte,
        PacHint.program, hpauth, PacHint.enabled, Prog.run_peek, Prog.run_call, Call.run,
        PacOp.run, PacHint.key]
      have hauth' : _ = EStateM.Result.ok (PacHint.target .zero s0.regs) t := hauth
      first | (rw [show PacHint.target .zero (Register.SEE.set see s0.regs) = PacHint.target .zero s0.regs from rfl, show PacHint.modifier .zero (Register.SEE.set see s0.regs) = PacHint.modifier .zero s0.regs from rfl, hauth']; rfl)
  · change t.regs._PC = s0.regs._PC; rw [hregs]; rfl

private theorem pacAddHint_run_of (keyA : Bool) (see : Int) (s0 : State)
    (hb : s0.regs.PSTATE.BTYPE = 0#2)
    (hp : featureAt s0.regs .FEAT_PAuth = true)
    (hcall : ∃ t, (if keyA then AddPACIA (Forms.AddSubShift.rd64 30#5 s0.regs) s0.regs.SP_EL0
                   else AddPACIB (Forms.AddSubShift.rd64 30#5 s0.regs) s0.regs.SP_EL0)
                   { bumpState 1346 { s0 with regs := Register.SEE.set see s0.regs } with
                     regs := Register.BTypeCompatible.set false (Register.SEE.set see s0.regs) } =
                   .ok (Forms.AddSubShift.rd64 30#5 s0.regs) t ∧
                   t.regs = Register.BTypeCompatible.set false (Register.SEE.set see s0.regs)) :
    ∃ t, (BtiStep.decodePrefix see [] (PacAddHint.prepareSP
      (EodCases.eodW true (PacAddHint.executeProg (fun p m => .add (if keyA then .ia else .ib) p m) .sp)))).run s0 = .ok () t ∧
      t.regs._PC = s0.regs._PC := by
  obtain ⟨t, hadd, hregs⟩ := hcall
  refine ⟨{ t with regs := Forms.AddSubShift.writeX64 30#5 (Forms.AddSubShift.rd64 30#5 s0.regs) t.regs }, ?_, ?_⟩
  · simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs]
    rw [prepareSP_btype0 _ { s0 with regs := Register.SEE.set see s0.regs } hb]
    have hbti : btiFault { bumpState 1346 { s0 with regs := Register.SEE.set see s0.regs } with
        regs := Register.BTypeCompatible.set false (Register.SEE.set see s0.regs) } = false :=
      btiFault_of_btype0 _ hb
    have hpauth : featureAt (Register.BTypeCompatible.set false (Register.SEE.set see s0.regs)) .FEAT_PAuth = true := hp
    cases keyA
    · simp only [Bool.false_eq_true, ↓reduceIte] at hadd ⊢
      simp only [EodCases.eodW, Prog.run_test, hbti, Bool.false_eq_true, ↓reduceIte,
        PacAddHint.executeProg, hpauth, Forms.IntegerPac.RegisterPac.output, LdstKit.setX,
        PacHint.destination, PacHint.stack, Prog.run_peek, Prog.run_call, Call.run, PacOp.run]
      rw [show Forms.AddSubShift.rd64 30#5 (Register.BTypeCompatible.set false (Register.SEE.set see s0.regs)) = Forms.AddSubShift.rd64 30#5 s0.regs from rfl, show (Register.BTypeCompatible.set false (Register.SEE.set see s0.regs)).SP_EL0 = s0.regs.SP_EL0 from rfl, hadd]; rfl
    · simp only [↓reduceIte] at hadd ⊢
      simp only [EodCases.eodW, Prog.run_test, hbti, Bool.false_eq_true, ↓reduceIte,
        PacAddHint.executeProg, hpauth, Forms.IntegerPac.RegisterPac.output, LdstKit.setX,
        PacHint.destination, PacHint.stack, Prog.run_peek, Prog.run_call, Call.run, PacOp.run]
      rw [show Forms.AddSubShift.rd64 30#5 (Register.BTypeCompatible.set false (Register.SEE.set see s0.regs)) = Forms.AddSubShift.rd64 30#5 s0.regs from rfl, show (Register.BTypeCompatible.set false (Register.SEE.set see s0.regs)).SP_EL0 = s0.regs.SP_EL0 from rfl, hadd]; rfl
  · change (Forms.AddSubShift.writeX64 30#5 _ t.regs)._PC = s0.regs._PC
    have hpc : (Forms.AddSubShift.writeX64 30#5 (Forms.AddSubShift.rd64 30#5 s0.regs) t.regs)._PC = t.regs._PC := rfl
    rw [hpc, hregs]; rfl

private theorem xpacHint_run_of (s0 : State)
    (hb : s0.regs.PSTATE.BTYPE = 0#2)
    (hp : featureAt s0.regs .FEAT_PAuth = true)
    (hcall : ∃ v t, Strip (Forms.AddSubShift.rd64 30#5 s0.regs) false
                   { s0 with regs := Register.SEE.set 1033 s0.regs } = .ok v t ∧
                   t.regs = Register.SEE.set 1033 s0.regs) :
    ∃ t, (BtiStep.decodePrefix 1033 [] (EodCases.eodW true (XpacHint.exec.prog ()))).run s0 = .ok () t ∧
      t.regs._PC = s0.regs._PC := by
  obtain ⟨v, t, hstrip, hregs⟩ := hcall
  refine ⟨{ t with regs := Forms.AddSubShift.writeX64 30#5 v t.regs }, ?_, ?_⟩
  · simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs]
    have hbti : btiFault { s0 with regs := Register.SEE.set 1033 s0.regs } = false :=
      btiFault_of_btype0 _ hb
    have hpauth : featureAt (Register.SEE.set 1033 s0.regs) .FEAT_PAuth = true := hp
    simp only [EodCases.eodW, Prog.run_test, hbti, Bool.false_eq_true, ↓reduceIte,
      XpacHint.exec, hpauth, XpacHint.resultProg, Forms.IntegerPac.RegisterPac.output, LdstKit.setX,
      Prog.run_peek, Prog.run_call, Call.run, PacOp.run]
    rw [show Forms.AddSubShift.rd64 30#5 (Register.SEE.set 1033 s0.regs) = Forms.AddSubShift.rd64 30#5 s0.regs from rfl, hstrip]; rfl
  · change (Forms.AddSubShift.writeX64 30#5 _ t.regs)._PC = s0.regs._PC
    have hpc : (Forms.AddSubShift.writeX64 30#5 v t.regs)._PC = t.regs._PC := rfl
    rw [hpc, hregs]; rfl

-- 1. AUTIA (AUTIAZ: link = 1, second = 0)
private def autiaFields : Autia.witness.spec.Fields := ⟨1#1, 0#1⟩
private noncomputable def autiaCase : Case Autia.witness.spec.Fields :=
  Autia.witness.spec.cases[1]'(by decide +kernel)

private theorem autiaUndefSafe : ProgUndefSafe (autiaCase.prog Rat autiaFields) := by
  change ProgUndefSafe (BtiStep.decodePrefix Autia.form.seeIndex [] (EodCases.eodW true (PacHint.program true .zero)))
  simp [BtiStep.decodePrefix, BtiStep.bumps, EodCases.eodW, EodCases.bteCall,
    PacHint.program, PacHint.enabled, ProgUndefSafe]

private theorem autiaRun (value : BitVec 8) :
    ∃ t, (autiaCase.prog Rat autiaFields).run (pacEntryState (-1) value) = .ok () t ∧
      t.regs._PC = (vheWitness (-1)).regs._PC := by
  have hprog : autiaCase.prog Rat autiaFields = BtiStep.decodePrefix Autia.form.seeIndex [] (EodCases.eodW true (PacHint.program true .zero)) := rfl
  rw [hprog]
  let s1 : State := { pacEntryState (-1) value with regs := Register.SEE.set Autia.form.seeIndex (pacEntryState (-1) value).regs }
  have hregs1 : s1.regs = Register.BTypeCompatible.set (vheWitness (-1)).regs.BTypeCompatible
      (Register.SEE.set Autia.form.seeIndex (vheWitness (-1)).regs) := (setBtc_self _).symm
  exact pacHint_run_of true Autia.form.seeIndex (pacEntryState (-1) value) rfl
    (by change featureAt (vheWitness (-1)).regs .FEAT_PAuth = true; rw [witnessFeature]; rfl)
    (authKey_disabled_ok true _ _ s1
      (user_mod_see_btc s1 (-1) Autia.form.seeIndex _ (Or.inr rfl) (by decide) hregs1)
      (shape_mod_see_btc s1 (-1) Autia.form.seeIndex _ hregs1)
      (ns_mod_see_btc s1 (-1) Autia.form.seeIndex _ hregs1) vhe_enIA_zero)

/-- Concrete GB10 VHE reached-safe state-pair witness for `AUTIA` (`AUTIAZ`). -/
public theorem autia_pair_sample :
    ∃ c ∈ Autia.witness.spec.cases, ∃ (x : Autia.witness.spec.Fields) (s t a b : IsaWitness.Std.State),
      UserReady Autia.form s ∧ UserReady Autia.form t ∧ c.ctx.Holds s.regs ∧ c.ctx.Holds t.regs ∧
      PublicPointerOperand (autiaPointer x) s t ∧
      s.mem.get? 0x80000400 ≠ t.mem.get? 0x80000400 ∧
      ProgSafeOn (· = s) (c.prog Rat x) ∧ ProgSafeOn (· = t) (c.prog Rat x) ∧
      LowEq (· = 0x80000400) s t ∧
      (c.prog Rat x).run s = .ok () a ∧ (c.prog Rat x).run t = .ok () b ∧
      a.regs._PC = b.regs._PC := by
  obtain ⟨a, ha, hpca⟩ := autiaRun 0#8
  obtain ⟨b, hb, hpcb⟩ := autiaRun 1#8
  exact ⟨autiaCase, List.getElem_mem (n := 1) _, autiaFields,
    pacEntryState (-1) 0#8, pacEntryState (-1) 1#8, a, b,
    pacReadyNoFloor _ (-1) _ (by decide) rfl, pacReadyNoFloor _ (-1) _ (by decide) rfl,
    btiOnCtx rfl (-1) _, btiOnCtx rfl (-1) _, rfl, pacMemNeq (-1),
    ProgSafeOn.of_ok autiaUndefSafe ha, ProgSafeOn.of_ok autiaUndefSafe hb,
    pacLow (-1), ha, hb, hpca.trans hpcb.symm⟩

-- 2. AUTIB (AUTIBZ: link = 1, second = 0)
private def autibFields : Autib.witness.spec.Fields := ⟨1#1, 0#1⟩
private noncomputable def autibCase : Case Autib.witness.spec.Fields :=
  Autib.witness.spec.cases[1]'(by decide +kernel)

private theorem autibUndefSafe : ProgUndefSafe (autibCase.prog Rat autibFields) := by
  change ProgUndefSafe (BtiStep.decodePrefix Autib.form.seeIndex [] (EodCases.eodW true (PacHint.program false .zero)))
  simp [BtiStep.decodePrefix, BtiStep.bumps, EodCases.eodW, EodCases.bteCall,
    PacHint.program, PacHint.enabled, ProgUndefSafe]

private theorem autibRun (value : BitVec 8) :
    ∃ t, (autibCase.prog Rat autibFields).run (pacEntryState (-1) value) = .ok () t ∧
      t.regs._PC = (vheWitness (-1)).regs._PC := by
  have hprog : autibCase.prog Rat autibFields = BtiStep.decodePrefix Autib.form.seeIndex [] (EodCases.eodW true (PacHint.program false .zero)) := rfl
  rw [hprog]
  let s1 : State := { pacEntryState (-1) value with regs := Register.SEE.set Autib.form.seeIndex (pacEntryState (-1) value).regs }
  have hregs1 : s1.regs = Register.BTypeCompatible.set (vheWitness (-1)).regs.BTypeCompatible
      (Register.SEE.set Autib.form.seeIndex (vheWitness (-1)).regs) := (setBtc_self _).symm
  exact pacHint_run_of false Autib.form.seeIndex (pacEntryState (-1) value) rfl
    (by change featureAt (vheWitness (-1)).regs .FEAT_PAuth = true; rw [witnessFeature]; rfl)
    (authKey_disabled_ok false _ _ s1
      (user_mod_see_btc s1 (-1) Autib.form.seeIndex _ (Or.inr rfl) (by decide) hregs1)
      (shape_mod_see_btc s1 (-1) Autib.form.seeIndex _ hregs1)
      (ns_mod_see_btc s1 (-1) Autib.form.seeIndex _ hregs1) vhe_enIB_zero)

/-- Concrete GB10 VHE reached-safe state-pair witness for `AUTIB` (`AUTIBZ`). -/
public theorem autib_pair_sample :
    ∃ c ∈ Autib.witness.spec.cases, ∃ (x : Autib.witness.spec.Fields) (s t a b : IsaWitness.Std.State),
      UserReady Autib.form s ∧ UserReady Autib.form t ∧ c.ctx.Holds s.regs ∧ c.ctx.Holds t.regs ∧
      PublicPointerOperand (autibPointer x) s t ∧
      s.mem.get? 0x80000400 ≠ t.mem.get? 0x80000400 ∧
      ProgSafeOn (· = s) (c.prog Rat x) ∧ ProgSafeOn (· = t) (c.prog Rat x) ∧
      LowEq (· = 0x80000400) s t ∧
      (c.prog Rat x).run s = .ok () a ∧ (c.prog Rat x).run t = .ok () b ∧
      a.regs._PC = b.regs._PC := by
  obtain ⟨a, ha, hpca⟩ := autibRun 0#8
  obtain ⟨b, hb, hpcb⟩ := autibRun 1#8
  exact ⟨autibCase, List.getElem_mem (n := 1) _, autibFields,
    pacEntryState (-1) 0#8, pacEntryState (-1) 1#8, a, b,
    pacReadyNoFloor _ (-1) _ (by decide) rfl, pacReadyNoFloor _ (-1) _ (by decide) rfl,
    btiOnCtx rfl (-1) _, btiOnCtx rfl (-1) _, rfl, pacMemNeq (-1),
    ProgSafeOn.of_ok autibUndefSafe ha, ProgSafeOn.of_ok autibUndefSafe hb,
    pacLow (-1), ha, hb, hpca.trans hpcb.symm⟩

-- 3. PACIASP (PaciaHint: link = 1, second = 1)
private def paciaFields : PaciaHint.witness.spec.Fields := ⟨1#1, 1#1⟩
private noncomputable def paciaCase : Case PaciaHint.witness.spec.Fields :=
  PaciaHint.witness.spec.cases[1]'(by decide +kernel)

private theorem paciaUndefSafe : ProgUndefSafe (paciaCase.prog Rat paciaFields) := by
  change ProgUndefSafe (BtiStep.decodePrefix PaciaHint.form.seeIndex []
    (PacAddHint.prepareSP (EodCases.eodW true (PacAddHint.executeProg (fun p m => .add .ia p m) .sp))))
  simp [BtiStep.decodePrefix, BtiStep.bumps, EodCases.eodW, EodCases.bteCall,
    PacAddHint.prepareSP, PacAddHint.executeProg, Forms.IntegerPac.RegisterPac.output,
    LdstKit.setX, ProgUndefSafe]

private theorem paciaRun (value : BitVec 8) :
    ∃ t, (paciaCase.prog Rat paciaFields).run (pacEntryState 104 value) = .ok () t ∧
      t.regs._PC = (vheWitness 104).regs._PC := by
  have hprog : paciaCase.prog Rat paciaFields = BtiStep.decodePrefix PaciaHint.form.seeIndex []
      (PacAddHint.prepareSP (EodCases.eodW true (PacAddHint.executeProg (fun p m => .add (if true then .ia else .ib) p m) .sp))) := rfl
  rw [hprog]
  let s1 : State := { pacEntryState 104 value with regs := Register.SEE.set PaciaHint.form.seeIndex (pacEntryState 104 value).regs }
  let s2 : State := { bumpState 1346 s1 with regs := Register.BTypeCompatible.set false s1.regs }
  have hregs2 : s2.regs = Register.BTypeCompatible.set false
      (Register.SEE.set PaciaHint.form.seeIndex (vheWitness 104).regs) := rfl
  exact pacAddHint_run_of true PaciaHint.form.seeIndex (pacEntryState 104 value) rfl
    (by change featureAt (vheWitness 104).regs .FEAT_PAuth = true; rw [witnessFeature]; rfl)
    (addPacKey_disabled_ok true _ _ s2
      (user_mod_see_btc s2 104 PaciaHint.form.seeIndex false (Or.inl (by decide)) (by decide) hregs2)
      (shape_mod_see_btc s2 104 PaciaHint.form.seeIndex false hregs2)
      (ns_mod_see_btc s2 104 PaciaHint.form.seeIndex false hregs2) vhe_enIA_zero)

/-- Concrete GB10 VHE reached-safe state-pair witness for `PACIASP` (`PaciaHint`). -/
public theorem paciaHint_pair_sample :
    ∃ c ∈ PaciaHint.witness.spec.cases, ∃ (x : PaciaHint.witness.spec.Fields) (s t a b : IsaWitness.Std.State),
      UserReady PaciaHint.form s ∧ UserReady PaciaHint.form t ∧ c.ctx.Holds s.regs ∧ c.ctx.Holds t.regs ∧
      PublicPointerOperand (paciaHintPointer x) s t ∧
      s.mem.get? 0x80000400 ≠ t.mem.get? 0x80000400 ∧
      ProgSafeOn (· = s) (c.prog Rat x) ∧ ProgSafeOn (· = t) (c.prog Rat x) ∧
      LowEq (· = 0x80000400) s t ∧
      (c.prog Rat x).run s = .ok () a ∧ (c.prog Rat x).run t = .ok () b ∧
      a.regs._PC = b.regs._PC := by
  obtain ⟨a, ha, hpca⟩ := paciaRun 0#8
  obtain ⟨b, hb, hpcb⟩ := paciaRun 1#8
  exact ⟨paciaCase, List.getElem_mem (n := 1) _, paciaFields,
    pacEntryState 104 0#8, pacEntryState 104 1#8, a, b,
    pacReadyWithFloor _ 104 _ (by decide) (by intro fl h; cases h; decide),
    pacReadyWithFloor _ 104 _ (by decide) (by intro fl h; cases h; decide),
    btiOnCtx rfl 104 _, btiOnCtx rfl 104 _, rfl, pacMemNeq 104,
    ProgSafeOn.of_ok paciaUndefSafe ha, ProgSafeOn.of_ok paciaUndefSafe hb,
    pacLow 104, ha, hb, hpca.trans hpcb.symm⟩

-- 4. PACIBSP (PacibHint: link = 1, second = 1)
private def pacibFields : PacibHint.witness.spec.Fields := ⟨1#1, 1#1⟩
private noncomputable def pacibCase : Case PacibHint.witness.spec.Fields :=
  PacibHint.witness.spec.cases[1]'(by decide +kernel)

private theorem pacibUndefSafe : ProgUndefSafe (pacibCase.prog Rat pacibFields) := by
  change ProgUndefSafe (BtiStep.decodePrefix PacibHint.form.seeIndex []
    (PacAddHint.prepareSP (EodCases.eodW true (PacAddHint.executeProg (fun p m => .add .ib p m) .sp))))
  simp [BtiStep.decodePrefix, BtiStep.bumps, EodCases.eodW, EodCases.bteCall,
    PacAddHint.prepareSP, PacAddHint.executeProg, Forms.IntegerPac.RegisterPac.output,
    LdstKit.setX, ProgUndefSafe]

private theorem pacibRun (value : BitVec 8) :
    ∃ t, (pacibCase.prog Rat pacibFields).run (pacEntryState 104 value) = .ok () t ∧
      t.regs._PC = (vheWitness 104).regs._PC := by
  have hprog : pacibCase.prog Rat pacibFields = BtiStep.decodePrefix PacibHint.form.seeIndex []
      (PacAddHint.prepareSP (EodCases.eodW true (PacAddHint.executeProg (fun p m => .add (if false then .ia else .ib) p m) .sp))) := rfl
  rw [hprog]
  let s1 : State := { pacEntryState 104 value with regs := Register.SEE.set PacibHint.form.seeIndex (pacEntryState 104 value).regs }
  let s2 : State := { bumpState 1346 s1 with regs := Register.BTypeCompatible.set false s1.regs }
  have hregs2 : s2.regs = Register.BTypeCompatible.set false
      (Register.SEE.set PacibHint.form.seeIndex (vheWitness 104).regs) := rfl
  exact pacAddHint_run_of false PacibHint.form.seeIndex (pacEntryState 104 value) rfl
    (by change featureAt (vheWitness 104).regs .FEAT_PAuth = true; rw [witnessFeature]; rfl)
    (addPacKey_disabled_ok false _ _ s2
      (user_mod_see_btc s2 104 PacibHint.form.seeIndex false (Or.inl (by decide)) (by decide) hregs2)
      (shape_mod_see_btc s2 104 PacibHint.form.seeIndex false hregs2)
      (ns_mod_see_btc s2 104 PacibHint.form.seeIndex false hregs2) vhe_enIB_zero)

/-- Concrete GB10 VHE reached-safe state-pair witness for `PACIBSP` (`PacibHint`). -/
public theorem pacibHint_pair_sample :
    ∃ c ∈ PacibHint.witness.spec.cases, ∃ (x : PacibHint.witness.spec.Fields) (s t a b : IsaWitness.Std.State),
      UserReady PacibHint.form s ∧ UserReady PacibHint.form t ∧ c.ctx.Holds s.regs ∧ c.ctx.Holds t.regs ∧
      PublicPointerOperand (pacibHintPointer x) s t ∧
      s.mem.get? 0x80000400 ≠ t.mem.get? 0x80000400 ∧
      ProgSafeOn (· = s) (c.prog Rat x) ∧ ProgSafeOn (· = t) (c.prog Rat x) ∧
      LowEq (· = 0x80000400) s t ∧
      (c.prog Rat x).run s = .ok () a ∧ (c.prog Rat x).run t = .ok () b ∧
      a.regs._PC = b.regs._PC := by
  obtain ⟨a, ha, hpca⟩ := pacibRun 0#8
  obtain ⟨b, hb, hpcb⟩ := pacibRun 1#8
  exact ⟨pacibCase, List.getElem_mem (n := 1) _, pacibFields,
    pacEntryState 104 0#8, pacEntryState 104 1#8, a, b,
    pacReadyWithFloor _ 104 _ (by decide) (by intro fl h; cases h; decide),
    pacReadyWithFloor _ 104 _ (by decide) (by intro fl h; cases h; decide),
    btiOnCtx rfl 104 _, btiOnCtx rfl 104 _, rfl, pacMemNeq 104,
    ProgSafeOn.of_ok pacibUndefSafe ha, ProgSafeOn.of_ok pacibUndefSafe hb,
    pacLow 104, ha, hb, hpca.trans hpcb.symm⟩

-- 5. XPACLRI (XpacHint: ())
private noncomputable def xpacCase : Case XpacHint.witness.spec.Fields :=
  XpacHint.witness.spec.cases[1]'(by decide +kernel)

private theorem xpacUndefSafe : ProgUndefSafe (xpacCase.prog Rat ()) := by
  change ProgUndefSafe (BtiStep.decodePrefix 1033 [] (EodCases.eodW true (XpacHint.exec.prog ())))
  simp [BtiStep.decodePrefix, BtiStep.bumps, EodCases.eodW, EodCases.bteCall,
    XpacHint.exec, XpacHint.resultProg, Forms.IntegerPac.RegisterPac.output, LdstKit.setX, ProgUndefSafe]

private theorem xpacRun (value : BitVec 8) :
    ∃ t, (xpacCase.prog Rat ()).run (pacEntryState 104 value) = .ok () t ∧
      t.regs._PC = (vheWitness 104).regs._PC := by
  have hprog : xpacCase.prog Rat () = BtiStep.decodePrefix 1033 [] (EodCases.eodW true (XpacHint.exec.prog ())) := rfl
  rw [hprog]
  let s1 : State := { pacEntryState 104 value with regs := Register.SEE.set 1033 (pacEntryState 104 value).regs }
  have hregs1 : s1.regs = Register.BTypeCompatible.set (vheWitness 104).regs.BTypeCompatible
      (Register.SEE.set 1033 (vheWitness 104).regs) := (setBtc_self _).symm
  have hcfg : ReadyBtiStep.ExecutionConfig s1.regs :=
    ReadyBtiStep.preparedConfig (pacReadyWithFloor XpacHint.form 104 value (by decide) (by intro fl h; cases h; decide)) 1033 []
  have hshape : VheWitnessShape s1 := shape_mod_see_btc s1 104 1033 _ hregs1
  have huser : Debug.UserCtx s1 := user_mod_see_btc s1 104 1033 _ (Or.inl (by decide)) (by decide) hregs1
  have hns : NonSecureCycle s1.regs := ns_mod_see_btc s1 104 1033 _ hregs1
  have ht1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s1.regs) := vheWitnessTcrT1sz 104
  have hbot : RegsBottom48 s1.regs := fun top st same => by
    have hu : Debug.UserCtx st := myUserCtxCongr huser same
    have hs : VheWitnessShape st := sameVheShape hshape same
    have ht : vheKernelTcrT1sz.holds (Register.TCR_EL2.get st.regs) := same.symm ▸ ht1sz
    have hn : NonSecureCycle st.regs := same.symm ▸ hns
    obtain ⟨u, h1, h2⟩ := gb10_bottomPACBit_48 top st hu hs ht hn
    exact ⟨u, h1, h2.trans same⟩
  exact xpacHint_run_of (pacEntryState 104 value) rfl
    (by change featureAt (vheWitness 104).regs .FEAT_PAuth = true; rw [witnessFeature]; rfl)
    (stripInstr_returns (Forms.AddSubShift.rd64 30#5 s1.regs) s1 hcfg hbot)

/-- Concrete GB10 VHE reached-safe state-pair witness for `XPACLRI` (`XpacHint`). -/
public theorem xpacHint_pair_sample :
    ∃ c ∈ XpacHint.witness.spec.cases, ∃ (x : XpacHint.witness.spec.Fields) (s t a b : IsaWitness.Std.State),
      UserReady XpacHint.form s ∧ UserReady XpacHint.form t ∧ c.ctx.Holds s.regs ∧ c.ctx.Holds t.regs ∧
      PublicPointerOperand (xpacHintPointer x) s t ∧
      s.mem.get? 0x80000400 ≠ t.mem.get? 0x80000400 ∧
      ProgSafeOn (· = s) (c.prog Rat x) ∧ ProgSafeOn (· = t) (c.prog Rat x) ∧
      LowEq (· = 0x80000400) s t ∧
      (c.prog Rat x).run s = .ok () a ∧ (c.prog Rat x).run t = .ok () b ∧
      a.regs._PC = b.regs._PC := by
  obtain ⟨a, ha, hpca⟩ := xpacRun 0#8
  obtain ⟨b, hb, hpcb⟩ := xpacRun 1#8
  exact ⟨xpacCase, List.getElem_mem (n := 1) _, (),
    pacEntryState 104 0#8, pacEntryState 104 1#8, a, b,
    pacReadyWithFloor _ 104 _ (by decide) (by intro fl h; cases h; decide),
    pacReadyWithFloor _ 104 _ (by decide) (by intro fl h; cases h; decide),
    btiOnCtx rfl 104 _, btiOnCtx rfl 104 _, rfl, pacMemNeq 104,
    ProgSafeOn.of_ok xpacUndefSafe ha, ProgSafeOn.of_ok xpacUndefSafe hb,
    pacLow 104, ha, hb, hpca.trans hpcb.symm⟩


end IsaWitness.Chip.GB10
