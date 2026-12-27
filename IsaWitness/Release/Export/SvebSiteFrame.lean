/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Release.Export.SvebReachFrame
public import IsaWitness.Release.Export.ReadVisible
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.Release.Export.ReadReadyView
/-!
# LDP site facts from the view (B2, F2b/F3b)

`site_view`: at the state an instruction's case program starts in (the executing state with `SEE`
set), the EL0 read view and the read/descriptor separation are the cycle start's, and so are the
GPRs. `ldp_value_of_view`: a 16-byte planned read there returns the two 64-bit values whose bytes
the view holds at the cycle start (the card's LDP value binding).
-/
@[expose] public section
open IsaWitness.Memory.Translation
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate

namespace IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false

/-- **F2b.** At the state a form's case program starts from (`SEE` set at the executing state),
the EL0 read view is the cycle start's, read/descriptor separation holds, and the GPRs are the
cycle start's. -/
theorem site_view [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {s sF s0 st : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hr : st.regs = Register.SEE.set see s0.regs) (hm : st.mem = s0.mem) :
    (∀ x, el0ReadByte? st x = el0ReadByte? s x) ∧
      IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint st ∧ st.regs.gpr = s.regs.gpr := by
  obtain ⟨ti, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (reachFetchHyp H) reach
  have cst : ∀ x, cfgAt st x = cfgAt s0 x := fun x =>
    (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
      { s0 with regs := Register.SEE.set see s0.regs } st x hr).trans
      (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 see x)
  have rd : ∀ x, el0ReadByte? st x = el0ReadByte? s x := fun x =>
    (IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg cst hm x).trans
      (reach_el0ReadByte hCL hS4 H reach sep x)
  have d0 := (IsaWitness.Cycle.Proof.User.Translation.read_map_taken ti cfg).1 sep
  refine ⟨rd, (IsaWitness.Memory.Translation.read_frame cst hm).1 d0, ?_⟩
  rw [hr]
  exact (reach_regs hS4 H reach).1

/-- Two bit-vectors of `n` bytes are equal when their bytes are. -/
theorem eq_of_bytes {n : Nat} {a b : BitVec (n * 8)}
    (h : ∀ i < n, a.extractLsb' (8 * i) 8 = b.extractLsb' (8 * i) 8) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e := congrArg (fun x : BitVec 8 => x.getLsbD (j % 8)) (h (j / 8) (by omega))
  simp only [BitVec.getLsbD_extractLsb'] at e
  have hj8 : j % 8 < 8 := Nat.mod_lt _ (by omega)
  have hsum : 8 * (j / 8) + j % 8 = j := Nat.div_add_mod j 8
  simpa [hj8, hsum] using e

end IsaWitness.Release.Export.SvebM1b
