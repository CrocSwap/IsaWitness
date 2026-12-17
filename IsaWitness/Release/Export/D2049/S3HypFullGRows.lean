/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.S3HypFullGBundles
public import IsaWitness.Release.Export.D2049.RatCarrier
public import IsaWitness.Release.TwoRun.MemReadProof
@[expose] public noncomputable section
set_option autoImplicit false

/-!
# `Release.Export.D2049.S3HypFullGRows`: D2049 joint witnesses at `IscSealWitness.stS`

Joint witnesses (D2189 generated types) for sve-b's S3-level claims with no top-level `real`
binder: each holds at `IscSealWitness.stS` (the S3 start bundle's `S3HypFullG` and the reach of
`ldp x8, x9, [x0, #8]` from `S3HypFullGBundles.stSBundle`), with the closed model's fact
classes. The reach comes through a user cycle, so it is taken at the WITNESS-ONLY real carrier
`D2049.RatCarrier` (no claim is stated at it).
-/
namespace IsaWitness.Release.Export.D2049.S3HypFullGRows
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.IscSealWitness IsaWitness.Export
open IsaWitness.Release.Export.S3HypFullGBundles

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

/-- The SEE-retry view of a state (SEE := 0). -/
private def seeSt (x : State) : State := { x with regs := ArmFull.Register.SEE.set 0 x.regs }

/-- A state's memory under `stS`'s registers. -/
private def regSt (x : State) : State := { x with regs := stS.regs }

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- D2049 joint witness of `IsaWitness.Release.Export.SvebM1b.site_mem` at `IscSealWitness.stS`. -/
theorem site_mem_witness :
    And IsaWitness.ModelIface.ModelFacts.ForArch (And
    IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts (And
    IsaWitness.ModelIface.Step.S3Undef.Facts (Exists fun {canon} => Exists fun {inv} => Exists
    fun {s} => Exists fun {sF} => Exists fun {s0 : IsaWitness.Std.State} => Exists fun {c} =>
    Exists fun {acc} => Exists fun {drawn} => Exists fun {w} => Exists fun (see : Int) => And
    (IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv s c acc) (IsaWitness.Std.Cycle.ReachExec s
    sF s0 drawn w)))) := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  haveI := IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, hcyc, -, r⟩ := stSBundle Rat
  have H := B.H
  rw [seeReset_stS] at H r
  exact ⟨inferInstance, inferInstance, inferInstance, _, _, stS, sF', sX, c, acc, drawn, _, 0, H, r⟩

/-- D2049 joint witness of `IsaWitness.Release.Export.SvebM1b.site_bti` at `IscSealWitness.stS`. -/
theorem site_bti_witness :
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] => And
    IsaWitness.ModelIface.Arch.S3Fetch.Facts (And
    IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts (And
    IsaWitness.ModelIface.Step.S3ExecSet.Facts (And IsaWitness.ModelIface.Step.S3ExecChain.Facts
    (And IsaWitness.ModelIface.Step.S3MemHelpers.Facts (And
    IsaWitness.Std.Cycle.s4_fetchInstr_stmt (Exists fun {canon} => Exists fun {inv} => Exists fun
    {s} => Exists fun {sF} => Exists fun {s0 : IsaWitness.Std.State} => Exists fun {c} => Exists
    fun {acc} => Exists fun {drawn} => Exists fun {w} => Exists fun (see : Int) => And
    (IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv s c acc) (And
    (IsaWitness.Std.Cycle.ReachExec s sF s0 drawn w) (Eq s.regs.PSTATE.BTYPE (BitVec.ofNat 2
    0)))))))))))) := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  haveI := IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, hcyc, -, r⟩ := stSBundle Rat
  have H := B.H
  rw [seeReset_stS] at H r
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, S4.s4_fetchInstr, _, _, stS, sF', sX, c, acc,
    drawn, _, 0, H, r, btype⟩

/-- D2049 joint witness of `IsaWitness.Release.Export.SvebM1b.site_view` at `IscSealWitness.stS`. -/
theorem site_view_witness :
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] => And
    IsaWitness.ModelIface.Arch.S3Fetch.Facts (And
    IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts (And
    IsaWitness.ModelIface.Step.S3ExecSet.Facts (And IsaWitness.ModelIface.Step.S3ExecChain.Facts
    (And IsaWitness.ModelIface.Step.S3MemHelpers.Facts (And
    IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts (And
    IsaWitness.ModelIface.Arch.S3Straddle.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts (And
    IsaWitness.ModelIface.Step.S3Undef.Facts (And IsaWitness.Std.ArchFacts.CfgAtControlLocal (And
    IsaWitness.Std.Cycle.s4_fetchInstr_stmt (Exists fun {canon} => Exists fun {inv} => Exists fun
    {s} => Exists fun {sF} => Exists fun {s0 : IsaWitness.Std.State} => Exists fun {st :
    IsaWitness.Std.State} => Exists fun {c} => Exists fun {acc} => Exists fun {drawn} => Exists
    fun {w} => Exists fun {see : Int} => And (IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv s c
    acc) (And (IsaWitness.Std.Cycle.ReachExec s sF s0 drawn w) (And
    (IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint s) (And (Eq st.regs (ArmFull.Register.SEE.set
    see s0.regs)) (Eq st.mem s0.mem)))))))))))))))))))) := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  haveI := IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, hcyc, -, r⟩ := stSBundle Rat
  have H := B.H
  rw [seeReset_stS] at H r
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, C2.cfgAtControlLocal, S4.s4_fetchInstr, _, _, stS,
    sF', sX, seeSt sX, c, acc, drawn, _, 0, H, r, readDescDisjoint, rfl, rfl⟩

/-- D2049 joint witness of `IsaWitness.Release.Export.SvebM1b.reach_regs` at `IscSealWitness.stS`.
    -/
theorem reach_regs_witness :
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] => And
    IsaWitness.ModelIface.Arch.S3Fetch.Facts (And
    IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts (And
    IsaWitness.ModelIface.Step.S3ExecSet.Facts (And IsaWitness.ModelIface.Step.S3ExecChain.Facts
    (And IsaWitness.ModelIface.Step.S3MemHelpers.Facts (Exists fun {canon} => Exists fun {inv} =>
    Exists fun {s} => Exists fun {sF} => Exists fun {s0 : IsaWitness.Std.State} => Exists fun {c}
    => Exists fun {acc} => Exists fun {drawn} => Exists fun {w} => And
    IsaWitness.Std.Cycle.s4_fetchInstr_stmt (And (IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv
    s c acc) (IsaWitness.Std.Cycle.ReachExec s sF s0 drawn w)))))))))) := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  haveI := IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, hcyc, -, r⟩ := stSBundle Rat
  have H := B.H
  rw [seeReset_stS] at H r
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, _, _, stS, sF', sX, c, acc, drawn, _,
    S4.s4_fetchInstr, H, r⟩

/-- D2049 joint witness of `IsaWitness.Release.Export.SvebM1b.reach_el0ReadByte` at
    `IscSealWitness.stS`. -/
theorem reach_el0ReadByte_witness :
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] => And
    IsaWitness.ModelIface.Arch.S3Fetch.Facts (And
    IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts (And
    IsaWitness.ModelIface.Step.S3ExecSet.Facts (And IsaWitness.ModelIface.Step.S3ExecChain.Facts
    (And IsaWitness.ModelIface.Step.S3MemHelpers.Facts (And
    IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts (And
    IsaWitness.ModelIface.Arch.S3Straddle.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts (And
    IsaWitness.Std.ArchFacts.CfgAtControlLocal (And IsaWitness.Std.Cycle.s4_fetchInstr_stmt
    (Exists fun {canon} => Exists fun {inv} => Exists fun {s} => Exists fun {sF} => Exists fun
    {s0 : IsaWitness.Std.State} => Exists fun {c} => Exists fun {acc} => Exists fun {drawn} =>
    Exists fun {w} => And (IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv s c acc) (And
    (IsaWitness.Std.Cycle.ReachExec s sF s0 drawn w)
    (IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint s))))))))))))))))) := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  haveI := IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, hcyc, -, r⟩ := stSBundle Rat
  have H := B.H
  rw [seeReset_stS] at H r
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, C2.cfgAtControlLocal, S4.s4_fetchInstr, _, _, stS, sF', sX, c,
    acc, drawn, _, H, r, readDescDisjoint⟩

/-- D2049 joint witness of `IsaWitness.Release.Export.SvebM1b.cycle_el0ReadByte` at
    `IscSealWitness.stS`. -/
theorem cycle_el0ReadByte_witness :
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] => And
    IsaWitness.ModelIface.Arch.S3Fetch.Facts (And
    IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts (And
    IsaWitness.ModelIface.Step.S3ExecSet.Facts (And IsaWitness.ModelIface.Step.S3ExecChain.Facts
    (And IsaWitness.ModelIface.Step.S3MemHelpers.Facts (And
    IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts (And
    IsaWitness.ModelIface.Arch.S3Straddle.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts (And
    IsaWitness.Std.ArchFacts.CfgAtControlLocal (And IsaWitness.Std.Cycle.s4_fetchInstr_stmt
    (Exists fun {canon} => Exists fun {inv} => Exists fun {s} => Exists fun {sF} => Exists fun
    {s0 : IsaWitness.Std.State} => Exists fun {t : IsaWitness.Std.State} => Exists fun {c} =>
    Exists fun {acc} => Exists fun {drawn} => Exists fun {w} => And
    (IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv s c acc) (And
    (IsaWitness.Std.Cycle.ReachExec s sF s0 drawn w) (And (Eq t.mem s0.mem) (And (∀ (q : BitVec
    64), Eq (IsaWitness.Std.Translate.cfgAt t q) (IsaWitness.Std.Translate.cfgAt s q))
    (IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint s))))))))))))))))))) := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  haveI := IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, hcyc, -, r⟩ := stSBundle Rat
  have H := B.H
  rw [seeReset_stS] at H r
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, C2.cfgAtControlLocal, S4.s4_fetchInstr, _, _, stS, sF', sX,
    regSt sX, c, acc, drawn, _, H, r, rfl, fun q => IsaWitness.Release.TwoRun.cfgAt_eq_of_regs_eq
    (s := stS) (t := regSt sX) rfl q, readDescDisjoint⟩

/-- D2049 joint witness of `IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site` at
    `IscSealWitness.stS`. -/
theorem normalLeaf_site_witness :
    Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] => And
    IsaWitness.ModelIface.Arch.S3Fetch.Facts (And
    IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts (And
    IsaWitness.ModelIface.Step.S3ExecSet.Facts (And IsaWitness.ModelIface.Step.S3ExecChain.Facts
    (And IsaWitness.ModelIface.Step.S3MemHelpers.Facts (And
    IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts (And
    IsaWitness.ModelIface.Arch.S3Straddle.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts (And
    IsaWitness.ModelIface.Step.S3Undef.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts (And
    IsaWitness.Std.ArchFacts.CfgAtControlLocal (And IsaWitness.Std.Cycle.s4_fetchInstr_stmt
    (Exists fun {canon} => Exists fun {inv} => Exists fun {s} => Exists fun {sF} => Exists fun
    {s0 : IsaWitness.Std.State} => Exists fun {st : IsaWitness.Std.State} => Exists fun {c} =>
    Exists fun {acc} => Exists fun {drawn} => Exists fun {w} => Exists fun {see : Int} => And
    (IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv s c acc) (And
    (IsaWitness.Std.Cycle.ReachExec s sF s0 drawn w) (And (Eq st.regs (ArmFull.Register.SEE.set
    see s0.regs)) (And (Eq st.mem s0.mem) (Exists fun {x : BitVec 64} =>
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf s x))))))))))))))))))))) := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  haveI := IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, hcyc, -, r⟩ := stSBundle Rat
  have H := B.H
  rw [seeReset_stS] at H r
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, C2.cfgAtControlLocal,
    S4.s4_fetchInstr, _, _, stS, sF', sX, seeSt sX, c, acc, drawn, _, 0, H, r, rfl, rfl, _,
    normalLeaf 0 (by omega)⟩

/-- D2049 joint witness of `IsaWitness.Release.Export.SvebM1b.hti_of_s3` at `IscSealWitness.stS`. -/
theorem hti_of_s3_witness :
    And IsaWitness.ModelIface.Step.StepFacts (Exists fun
    [IsaWitness.ModelIface.ModelFacts.ForArch] => And IsaWitness.ModelIface.Arch.S3Fetch.Facts
    (And IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts (And
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts (And
    IsaWitness.ModelIface.Step.S3ExecSet.Facts (And IsaWitness.ModelIface.Step.S3ExecChain.Facts
    (And IsaWitness.ModelIface.Step.S3MemHelpers.Facts (And
    IsaWitness.Std.Cycle.s4_fetchInstr_stmt (Exists fun {canon} => Exists fun {inv} => Exists fun
    {s} => Exists fun {c} => Exists fun {acc} => And (IsaWitness.Std.Cycle.Proof.S3HypFullG canon
    inv s c acc) (Exists fun w => Exists fun sF => Exists fun sX => Exists fun drawn =>
    IsaWitness.Std.Cycle.ReachExec s sF sX drawn w))))))))))) := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  haveI := IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, hcyc, -, r⟩ := stSBundle Rat
  have H := B.H
  rw [seeReset_stS] at H r
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, S4.s4_fetchInstr, _, _, stS, c, acc,
    H, _, sF', sX, drawn, r⟩
end IsaWitness.Release.Export.D2049.S3HypFullGRows
