"""Adds the Ph1.4 pair families (ldpPost, ldpB, stpPre, stpOff) and the ReadReadyViewTc family
(rrT) to ldstu.tpl.json. Run once per template change; the template is the generator's input."""
import json, sys
P = sys.argv[1]
t = json.load(open(P))
load = t["load"]
a = load.index("section Closed\nattribute [local instance]")
b = load.index("\n\n", a)
ATTR = load[a + len("section Closed\n"):b]          # the local-instance block
v = t["view"]
INST = v[v.index("    ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),"):
         v.index("      ∃ (canon : InventoryWitnesses) (u : State)")]
INSTPF = v[v.index("  exact ⟨modelFacts_ForArch,"):v.index("_, @S@.stS, c, acc, H,")]

COMMON = r'''
/-- The pair word `@ASM@`. -/
abbrev pW : BitVec 32 := @WORD@#32

/-- The SEE index of the pair form. -/
abbrev seeP : Int := @FORMNS@.form.seeIndex

section Closed
@ATTR@

/-- `NextWordFacts` at `@S@.stS` (as `@A@.@START@`). -/
private theorem nextP : NextWordFacts IsaWitness.Release.Export.L6Retry.fullInventory
    (seeReset @S@.stS) @B0@#8 @B1@#8 @B2@#8 @B3@#8 := by
  rw [@S@.seeReset_stS]
  exact
    { hcfg := @S@.cfg0
      hal := by rw [@S@.pc]; decide
      hcode := @A@.@CODE@
      hcls := by
        rw [@A@.@HW@]
        exact ⟨@FORMNS@.form, @A@.@CLS@,
          by decide +kernel⟩
      hldxp := by rw [@A@.@HW@]; decide +kernel
      himp := by rw [@A@.@HW@]; decide +kernel
      hesb := by rw [@A@.@HW@]; decide +kernel
      h357 := by
        rw [@A@.@HW@]
        exact ⟨by decide +kernel, (fun h => by cases h), (fun h => by cases h)⟩
      hretry := by
        rw [@A@.@HW@]; intro f0 f h0 hab
        rw [@A@.@CLS@] at h0; cases h0
        have above : (match classifyFormAbove seeP pW with
          | some g => (IsaWitness.Release.Export.L6Retry.fullInventory g).isSome
          | none => true) = true := by decide +kernel
        rw [hab] at above; exact above }

/-- The line's site: the entry state. -/
abbrev siteE : Nat → State → Prop := fun _ u => u = @S@.stS

/-- The line's register predicate: the entry registers. -/
abbrev regsE : Nat → Vector (BitVec 64) 31 → Prop := fun _ g => g = @S@.stS.regs.gpr

private theorem readyP {real : Type} [SailReal real] [SailReal.Laws real] :
    Ready I0 hI0 (real := real) IsaWitness.Release.Export.L6Retry.fullInventory (fun _ => pW)
      siteE 0 (seeReset @S@.stS) := by
  obtain ⟨c, acc, sF, B⟩ := @A@.@START@ real
  rw [← @A@.@HW@] at B
  exact LineCert.ready_of_start I0 hI0 _ _ _ 0 @S@.stS B @A@.@HW@ nextP
    @S@.seeReset_stS (by rw [@S@.seeReset_stS]; exact @S@.btypeNext)
    (by rw [@S@.seeReset_stS]; exact @S@.btype)

private theorem hcanon0 : ∀ f W, IsaWitness.Release.Export.L6Retry.fullInventory f = some W →
    (IsaWitness.Forms.Export.Inventory.canon I0 hI0) f = some W := fun f W h => by
  rw [SvebM1b.canon_eq_full I0 hI0]; exact h

@SITEPROOF@

private theorem armP {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ k, k < 1 → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0)
        IsaWitness.Release.Export.L6Retry.fullInventory u c0 acc →
      siteE k u →
      IsaWitness.Release.Export.CardCycle.FormRunOkAt real
        IsaWitness.Release.Export.L6Retry.fullInventory u pW := by
  intro k _ u c0 acc H hs
  subst hs
  exact LineCert.@ARM@ I0 hI0 _ s4F hcanon0 H pW @A@.@CLS@ @A@.fieldsP
    (by decide +kernel) @ARMFLAGS@ (siteP H)

private theorem quietP : QuietPend @S@.stS.regs := by
  unfold QuietPend; decide +kernel

private theorem houtP : ¬ SvebM1b.InLine @PC@#64 1 0#64 := by
  rintro ⟨k, hk, h⟩
  obtain rfl : k = 0 := by omega
  revert h; decide

/-- **A user cycle at `@S@.stS`** (progress at the one-word line). -/
private theorem cycP {real : Type} [SailReal real] [SailReal.Laws real] :
    ∃ t, UserCycle real IsaWitness.Release.Export.L6Retry.fullInventory @S@.stS t :=
  LineCert.progress I0 hI0 _ (fun _ => pW) 1 siteE regsE @PC@#64 0#64
    (fun _ => True) /- frame -/ houtP
    armP (fun k hk => by obtain rfl : k = 0 := (by omega); decide +kernel) @PC@#64 @S@.stS
    ⟨0, by decide, by decide⟩ @S@.pc (Or.inl ⟨0, by decide, by decide, rfl, readyP⟩) quietP

end Closed

section Pub
attribute [local instance] missingSysValid

/-- **D2189 joint witness of `LineCert.@ARM@`**: `@ASM@` at `@S@.stS`. -/
theorem w_@ARM@ : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (IsaWitness.ModelIface.Step.S3Undef.Facts ∧
      IsaWitness.ModelIface.Arch.S3ProfileOff.Facts ∧ IsaWitness.ModelIface.Step.StepFacts ∧
      ∃ (inv : InventoryWitnesses), IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
      @ARMSTOREI@(∀ (f : Form) (W : FormWitness f), inv f = some W →
        IsaWitness.Forms.Export.Inventory.canon I hI f = some W) ∧
      ∃ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc ∧
      ∃ (w : BitVec 32), classifyForm w = some @FORMNS@.form ∧
      ∃ (x : @FORMNS@.Fields), @FORMNS@.encode x = w ∧ x.sf = 1#1 ∧
      @ARMHYPS@) :=
  fun {real} _ _ => by
    obtain ⟨c, acc, sF, B⟩ := @A@.@START@ real
    have H := B.H
    rw [@S@.seeReset_stS, ← SvebM1b.canon_eq_full I0 hI0] at H
    exact ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts ⟨step_S3Undef,
      arch_S3ProfileOff, step_StepFacts, IsaWitness.Release.Export.L6Retry.fullInventory, s4F,
      @ARMSTOREP@hcanon0, @S@.stS, c, acc, H, pW, @A@.@CLS@, @A@.fieldsP, by decide +kernel,
      by decide +kernel, @ARMFLAGSP@siteP H⟩⟩

/-- **D2189 joint witness of `LineCert.@STEP@`**: the one-word line `[@ASM@]` at
`@S@.stS` (`Site`: the entry state) and its user cycle. -/
theorem w_@STEP@ : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (IsaWitness.ModelIface.Step.S3Undef.Facts ∧
      IsaWitness.ModelIface.Arch.S3ProfileOff.Facts ∧ IsaWitness.ModelIface.Step.StepFacts ∧
      ∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32) (Site : Nat → State → Prop),
      IsaWitness.Std.ArchFacts.CfgAtControlLocal ∧ IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
      IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.PrimNoSee ∧
      IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.CanonSeeClean
        (IsaWitness.Forms.Export.Inventory.canon I hI) ∧
      (∀ (f : Form) (W : FormWitness f), IsaWitness.Forms.Export.Inventory.canon I hI f = some W →
        ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe) ∧
      @STEPSTOREI@∃ (k : Nat) (x : @FORMNS@.Fields) @STEPVALS@(s t : State),
      classifyForm (words k) = some @FORMNS@.form ∧ @FORMNS@.encode x = words k ∧
      x.sf = 1#1 ∧ @STEPHYPS@ ∧
      Ready I hI (real := real) inv words Site k (seeReset s) ∧ UserCycle real inv s t) :=
  fun {real} _ _ => by
    obtain ⟨t, hc⟩ := cycP (real := real)
    obtain ⟨c, acc, sF, B⟩ := @A@.@START@ real
    have H := B.H
    rw [@S@.seeReset_stS] at H
    exact ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts ⟨step_S3Undef,
      arch_S3ProfileOff, step_StepFacts, IsaWitness.Release.Export.L6Retry.fullInventory,
      fun _ => pW, siteE, cclF, s4F, pnsF,
      IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0,
      IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real, @STEPSTOREP@0, @A@.fieldsP,
      @STEPVALSP@@S@.stS, t, @A@.@CLS@, by decide +kernel, by decide +kernel, @STEPFLAGSP@
      fun u hu => hu ▸ siteP H, readyP, hc⟩⟩
@EXTRA@
end Pub
'''

LDP_SITE = r'''/-- The 16 bytes at the pair VA hold `@VALNAME@`, `@VALNAME2@`. -/
private theorem page16 : ∀ i, i < 16 →
    @S@.pageByte (@DLO@ + i) = (SvebM1b.pair16 @S@.@VALNAME@ @S@.@VALNAME2@).extractLsb' (8 * i) 8 := by
  decide +kernel

private theorem vaD (i : Nat) :
    @DLO@#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (@DLO@ + i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem baseD : @VAEXPR@ = @DLO@#64 := by decide +kernel

/-- **The pair view at `@S@.stS`**: the 16 bytes read hold `@VALNAME@`, `@VALNAME2@`. -/
private theorem viewP :
    LineCert.LdpView (@VAEXPR@) @S@.@VALNAME@ @S@.@VALNAME2@ @S@.stS :=
  ⟨@S@.readDescDisjoint,
    fun i hi => by
      rw [baseD, vaD]
      exact (@S@.readByte (@DLO@ + i) (by omega)).1.trans (congrArg some (page16 i hi)),
    fun i hi => by rw [baseD, vaD]; exact @S@.normalLeaf (@DLO@ + i) (by omega),
    by rw [baseD]; decide⟩

private theorem hspA : @A@.fieldsP.Rn.toNat = 31 →
    (@S@.stS.regs.SP_EL0 != ArmFull.Functions.Align_bits @S@.stS.regs.SP_EL0 16) = false :=
  fun _ => by decide +kernel

/-- **The pair-load site at `@S@.stS`**, for any `S3HypFullG` there (`@VIEWLEM@`). -/
private theorem siteP {canon inv : InventoryWitnesses} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypFullG canon inv @S@.stS c acc) :
    LineCert.@SITE@ pW @A@.fieldsP @S@.@VALNAME@ @S@.@VALNAME2@ @S@.stS :=
  LineCert.@VIEWLEM@ (inv := inv) cclF s4F @A@.fieldsP _ _ pW H @S@.btype hspA viewP'''

def ldp_extra(viewlem, vaexpr_x):
    return r'''
section View
attribute [local instance] missingSysValid

/-- `S3HypFullG` at `@S@.stS`: `@A@.@START@` at the witness-only `D2049.RatCarrier`. -/
private theorem hypV : ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG IsaWitness.Release.Export.L6Retry.fullInventory
      IsaWitness.Release.Export.L6Retry.fullInventory @S@.stS c acc := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  haveI := IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, B⟩ := @A@.@START@ Rat
  have H := B.H
  rw [@S@.seeReset_stS] at H
  exact ⟨c, acc, H⟩

/-- **D2189 joint witness of `LineCert.''' + viewlem + r'''`**: the pair view at `@S@.stS`. -/
theorem w_''' + viewlem + r''' :
''' + INST + r'''      ∃ (canon : InventoryWitnesses) (u : State) (c : Translate.Cfg) (acc : AccessDescriptor)
        (x : @FORMNS@.Fields) (lo hi : BitVec 64) (_ : BitVec 32),
      S3HypFullG canon inv u c acc ∧ u.regs.PSTATE.BTYPE = 0#2 ∧
      (x.Rn.toNat = 31 →
        (u.regs.SP_EL0 != ArmFull.Functions.Align_bits u.regs.SP_EL0 16) = false) ∧
      LineCert.LdpView (''' + vaexpr_x + r''') lo hi u := by
  obtain ⟨c, acc, H⟩ := hypV
''' + INSTPF + r'''_, @S@.stS, c, acc, @A@.fieldsP,
    @S@.@VALNAME@, @S@.@VALNAME2@, pW, H, @S@.btype, hspA, viewP⟩

end View
'''

RRP = r'''
section ReadyT
@ATTR@

/-- An instruction cycle whose fetch returns `(A64, w)` reaches the execution of `w` (as
`S3HypFullGBundles.reach_of_detail`). -/
private theorem reachT {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {u t sF : State} {w : BitVec 32} (hcyc : InstrCycle real inv u t)
    (hf : __FetchInstr u.regs._PC u = .ok (.__A64, w) sF) :
    ∃ sF' sX drawn, ReachExec u sF' sX drawn w := by
  obtain ⟨-, out, noExc, -⟩ := hcyc
  cases out with
  | instr w' sFetch sX sExec sMid d c hform hfetch hexec hmid hend hel =>
    rw [hf] at hfetch
    cases hfetch
    obtain ⟨sF', drawn, r⟩ := hexec
    exact ⟨sF', sX, drawn, r⟩
  | exc cls h => exact absurd h (noExc cls)

/-- **D2189 joint witness of `ReadReadyViewTc.@RRLEM@`**: the @RRN@ bytes at `@RRVA@` of
`@S@.stS`, at a reach state of its word. -/
theorem w_@RRLEM@ : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
    IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
    IsaWitness.ModelIface.Step.S3ExecSet.Facts ∧ IsaWitness.ModelIface.Step.S3ExecChain.Facts ∧
    IsaWitness.ModelIface.Step.S3MemHelpers.Facts ∧
    IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts ∧
    IsaWitness.ModelIface.Arch.S3Straddle.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts ∧
    IsaWitness.ModelIface.Step.S3Undef.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts ∧
    IsaWitness.Std.ArchFacts.CfgAtControlLocal ∧ IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
    ∃ (canon inv : InventoryWitnesses) (s sF s0 st : State) (c : Translate.Cfg)
      (acc : AccessDescriptor) (drawn : ArmFull.__InstrEnc × BitVec 32) (w : BitVec 32)
      (see : Int),
    S3HypFullG canon inv s c acc ∧ ReachExec s sF s0 drawn w ∧
    IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint s ∧
    st.regs = ArmFull.Register.SEE.set see s0.regs ∧ st.mem = s0.mem ∧
    ∃ (va : BitVec 64), (∀ i < @RRN@, (Translate.el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome) ∧
      (∀ i < @RRN@, IsaWitness.Release.Export.ReadReadyView.NormalLeaf st (va + BitVec.ofNat 64 i)) ∧
      va.toNat + @RRN@ ≤ 2 ^ 55 := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  haveI := IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨t, hc⟩ := @RRCYC@ (real := Rat)
  obtain ⟨c, acc, sF, B⟩ := @A@.@START@ Rat
  obtain ⟨sF', sX, drawn, r⟩ := reachT hc B.hfetch
  have H := B.H
  rw [@S@.seeReset_stS] at H r
  exact ⟨modelFacts_ForArch, arch_S3Fetch, modelFacts_Kit_Memory_Security, arch_ArchFacts_Translate,
    arch_ArchFacts_Translate_PropsWalk, arch_ArchFacts_Fetch_FetchWord, step_S3ExecSet,
    step_S3ExecChain, step_S3MemHelpers, modelFacts_Add_PairReads,
    arch_ArchFacts_Fetch_FetchTransport, inferInstance, arch_ArchFacts_Exception_RestoreAlg,
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts,
    step_S3Undef, arch_ArchFacts_Translate_L2_TopAddr, arch_ArchFacts_Translate_L2_TopFull,
    arch_ArchFacts_Translate_L2_TopFrame, arch_ArchFacts_Translate_WpDet,
    arch_ArchFacts_Translate_L2_Loop, arch_ArchFacts_Translate_L2_Pre,
    arch_ArchFacts_Translate_L2_AFDB, arch_ArchFacts_Translate_L2_Igp,
    arch_ArchFacts_Translate_L2_S1Top, arch_ArchFacts_Translate_L2_Tail,
    arch_ArchFacts_Fetch_FetchControl, cclF, s4F, _, _, @S@.stS, sF', sX,
    { sX with regs := ArmFull.Register.SEE.set 0 sX.regs }, c, acc, drawn, _, 0, H, r,
    @S@.readDescDisjoint, rfl, rfl, @RRVA@#64,
    fun i hi => by rw [@RRVAL@]; exact (@S@.readByte (@RRVA@ + i) (by omega)).1 ▸ rfl,
    fun i hi => by
      rw [@RRVAL@]
      exact SvebLeafFlags.normalLeaf_site cclF s4F H r
        (st := { sX with regs := ArmFull.Register.SEE.set 0 sX.regs }) (see := 0) rfl rfl
        (@S@.normalLeaf (@RRVA@ + i) (by omega)),
    by decide⟩
@RRACC@
end ReadyT
'''

ACC = r'''
/-- **D2189 joint witness of `ReadReadyViewTc.accScope_accGPR0T`**: the registers of
`@S@.stS` are non-secure without TME. -/
theorem w_accScope_accGPR0T : ∃ (_ : Bool) (_ : AccessDescriptor) (r : Regs),
    IsaWitness.Std.Mem.security0 r = SecurityState.SS_NonSecure ∧
    IsaWitness.Std.Mem.tmeFlag r = false := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  haveI := IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, B⟩ := @A@.@START@ Rat
  exact ⟨false, acc, @S@.stS.regs, rfl, by decide +kernel⟩
'''

def ldp_family(form_site, view, arm, step, vaexpr, vaexpr_x, armflags, armhyps, armflagsp,
               stephyps, stepflagsp, extra):
    s = COMMON.replace("@ATTR@", ATTR).replace("@SITEPROOF@", LDP_SITE)
    s = s.replace("@EXTRA@", extra.replace("@ATTR@", ATTR))
    rep = {"@SITE@": form_site, "@VIEWLEM@": view, "@ARM@": arm, "@STEP@": step,
           "@VAEXPR@": vaexpr, "@ARMFLAGS@": armflags, "@ARMHYPS@": armhyps,
           "@ARMFLAGSP@": armflagsp, "@STEPHYPS@": stephyps, "@STEPFLAGSP@": stepflagsp,
           "@ARMSTOREI@": "", "@ARMSTOREP@": "", "@STEPSTOREI@": "", "@STEPSTOREP@": "",
           "@STEPVALS@": "(lo hi : BitVec 64) ", "@STEPVALSP@": "@S@.@VALNAME@, @S@.@VALNAME2@, "}
    for k, v in rep.items():
        s = s.replace(k, v)
    return s

# ldpPost
t["ldpPost"] = ldp_family(
    "siteLdpPost", "siteLdpPost_of_view", "armLdpPost", "ldpPostStep",
    "KitLdpPost.baseVal @A@.fieldsP.Rn @S@.stS.regs", "KitLdpPost.baseVal x.Rn u.regs",
    "(by decide +kernel) (by decide +kernel) (by decide +kernel)\n    @S@.@VALNAME@ @S@.@VALNAME2@",
    "@FORMNS@.ovWB x = false ∧ @FORMNS@.ovLDP x = false ∧\n"
    "      ∃ (lo hi : BitVec 64), LineCert.siteLdpPost w x lo hi u",
    "by decide +kernel, by decide +kernel, @S@.@VALNAME@, @S@.@VALNAME2@, ",
    "@FORMNS@.ovWB x = false ∧ @FORMNS@.ovLDP x = false ∧\n"
    "      x.Rt.toNat ≠ 31 ∧ x.Rt2.toNat ≠ 31 ∧\n"
    "      (∀ u, Site k u → LineCert.siteLdpPost (words k) x lo hi u)",
    "by decide +kernel, by decide +kernel, by decide, by decide,",
    ldp_extra("siteLdpPost_of_view", "KitLdpPost.baseVal x.Rn u.regs") +
    RRP.replace("@RRLEM@", "ldp_readReadyT").replace("@RRN@", "16").replace("@RRVA@", "@DLO@")
       .replace("@RRVAL@", "vaD").replace("@RRCYC@", "cycP").replace("@RRACC@", ""))
# ldpB (LDP offset, base SP)
t["ldpB"] = ldp_family(
    "siteLdpB", "siteLdpB_of_view", "armLdpB", "ldpStepB",
    "KitLdpPost.baseVal @A@.fieldsP.Rn @S@.stS.regs + @FORMNS@.offset @A@.fieldsP",
    "KitLdpPost.baseVal x.Rn u.regs + @FORMNS@.offset x",
    "(by decide +kernel) (by decide +kernel)\n    @S@.@VALNAME@ @S@.@VALNAME2@",
    "@FORMNS@.ovLDP x = false ∧\n"
    "      ∃ (lo hi : BitVec 64), LineCert.siteLdpB w x lo hi u",
    "by decide +kernel, @S@.@VALNAME@, @S@.@VALNAME2@, ",
    "@FORMNS@.ovLDP x = false ∧\n"
    "      x.Rt.toNat ≠ 31 ∧ x.Rt2.toNat ≠ 31 ∧\n"
    "      (∀ u, Site k u → LineCert.siteLdpB (words k) x lo hi u)",
    "by decide +kernel, by decide, by decide,",
    ldp_extra("siteLdpB_of_view", "KitLdpPost.baseVal x.Rn u.regs + @FORMNS@.offset x"))
t["rrT"] = RRP.replace("@ATTR@", ATTR).replace("@RRLEM@", "ldr_readReadyT").replace("@RRN@", "8").replace("@RRVA@", "@VA@") \
    .replace("@RRVAL@", "vaB").replace("@RRCYC@", "cycL").replace("@RRACC@", ACC)
json.dump(t, open(P, "w"), indent=0)
for k in ("ldpPost", "ldpB", "rrT"):
    for i, l in enumerate(t[k].split("\n"), 1):
        L = l.replace("@S@", "SynLdpPost").replace("@VALNAME@", "loV").replace("@VALNAME2@", "hiV") \
             .replace("@FORMNS@", "IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset") \
             .replace("@A@", "SynLdpPostArm").replace("@START@", "startP").replace("@DLO@", "336")
        if len(L) > 100:
            print("LONG", k, i, len(L), L[:90])
print("ok")

# ---- Ph1.4 stores (stpPre at `sp`, stpOff at `x0`): the hand arm's `hready` (IscStoreSp /
# IscStpArms) generalised over the `S3HypFullG`, plus `bigEnd` from `site_mem`.
st = t["store"]
a = st.index("section ClosedW\nattribute [local instance]")
b = st.index("\n\n", a)
SATTR = st[a + len("section ClosedW\n"):b]
STP_SITE = r'''open IsaWitness.Std.Translate IsaWitness.Std.UserView in
/-- **The pair-store site at `@S@.stS`**, for any `S3HypFullG` there (the 16 bytes at VA
`@WVA@` EL0-writable, `store_writeReady`). -/
private theorem siteP {canon inv : InventoryWitnesses} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypFullG canon inv @S@.stS c acc) :
    LineCert.@SITE@ pW @A@.fieldsP @S@.stS := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  rintro s0 ⟨sF, drawn, reach⟩
  have hIn : IsaWitness.Std.Translate.InScope @S@.stS @S@.stS.regs._PC acc c := by
    cases H.tr <;> assumption
  have hnu := @A@.@HNU@ hIn.cfg H.hacc
  obtain ⟨-, -, -, hbe, hlse⟩ := SvebM1b.site_mem seeP H reach
  have hsp0 : s0.regs.SP_EL0 = @S@.stS.regs.SP_EL0 :=
    (IsaWitness.Std.SveV1.prefixView s4F (SvebM1b.reachFetchHyp H) reach).2.2.2.1
  refine ⟨SvebM1b.site_bti s4F _ H reach @S@.btype, fun _ => ?_, hlse, hbe, ?_⟩
  · unfold IsaWitness.Forms.Impl.LdstKit.spBad
    have hsee : (ArmFull.Register.SEE.set seeP s0.regs).SP_EL0 = s0.regs.SP_EL0 := rfl
    rw [hsee, hsp0]
    have h0 : (@S@.stS.regs.SP_EL0 !=
        ArmFull.Functions.Align_bits @S@.stS.regs.SP_EL0 16) = false := by decide +kernel
    rw [h0, Bool.and_false]
  intro st D hr hm
  obtain ⟨-, -, hg⟩ := SvebM1b.site_view cclF s4F H reach @S@.readDescDisjoint hr hm
  have hva : KitLdpPost.baseVal @A@.fieldsP.Rn st.regs + @FORMNS@.offset @A@.fieldsP =
      @WVA@#64 := by
    rw [KitLdpPost.baseVal_congr _ hg (by rw [hr]; exact hsp0)]
    decide +kernel
  have hd : IsaWitness.Forms.Impl.LdstKit.pbytes2 64 = 16 := rfl
  rw [hva, hd]
  exact ⟨WriteReadyView.store_writeReady cclF s4F H reach hnu hr hm @A@.@WRITABLE@ (by decide)
    (.inr (.inr (.inr (.inr rfl)))) (fun _ => .inr rfl) (by decide) _ D, by decide,
    by unfold IsaWitness.Std.Mem.Store.inQuantity16; decide +kernel⟩'''
SI = ("IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts ∧\n"
      "      IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts ∧\n      ")
SP = "arch_ArchFacts_Open_Translate_IgpCongr, inferInstance, "

def stp_family(site, arm, step):
    s = COMMON.replace("@ATTR@", SATTR).replace("@SITEPROOF@", STP_SITE).replace("@EXTRA@", "")
    rep = {"@SITE@": site, "@ARM@": arm, "@STEP@": step,
           "@ARMFLAGS@": "(by decide +kernel) (by decide +kernel)", "@ARMHYPS@": "@FORMNS@.ovST x = false ∧ LineCert.%s w x u" % site,
           "@ARMFLAGSP@": "by decide +kernel, ",
           "@STEPHYPS@": "@FORMNS@.ovST x = false ∧\n      (∀ u, Site k u → LineCert.%s (words k) x u)" % site,
           "@STEPFLAGSP@": "by decide +kernel,",
           "@ARMSTOREI@": SI, "@ARMSTOREP@": SP, "@STEPSTOREI@": SI, "@STEPSTOREP@": SP,
           "@STEPVALS@": "", "@STEPVALSP@": ""}
    for k, v in rep.items():
        s = s.replace(k, v)
    return s

t["stpPre"] = stp_family("siteStpPre", "armStpPre", "stpPreStep")
t["stpOff"] = stp_family("siteStpOff", "armStpOff", "stpOffStep")
json.dump(t, open(P, "w"), indent=0)
for k in ("stpPre", "stpOff"):
    assert "@ATTR@" not in t[k] and "@SITEPROOF@" not in t[k]
print("stp ok")
