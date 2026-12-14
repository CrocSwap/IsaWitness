module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.CallArgs.LoadStoreRules

/-! Consolidated `callArgs_ok` for `LoadStore` chunk 4 (D906 cheap shape). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Kit.CallArgs.Rules IsaWitness.Forms.Kit.CallArgs.Walk
open IsaWitness.Forms.Kit.CallArgs.Mem
public section

theorem Forms.LoadStore.St64bv.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.St64bv.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ordered.LDAPRH.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ordered.LDAPRH.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdpOffset.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdpOffset.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.StpPre.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.StpPre.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.LDADDB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.LDADDB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdrsbImmU.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdrsbImmU.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ordered.STLRB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ordered.STLRB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdrImmPost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdrImmPost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.PrfmLit.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.PrfmLit.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.SWPP.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.SWPP.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.StrbImmPre.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.StrbImmPre.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.LDSMIN.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.LDSMIN.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ordered.LDLARH.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ordered.LDLARH.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ordered.LDAPR_WB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ordered.LDAPR_WB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ldtrsh.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ldtrsh.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ordered.LDAPURSB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ordered.LDAPURSB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdrbImmPost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdrbImmPost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.LDEORB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.LDEORB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.LDUMINB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.LDUMINB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ldur.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ldur.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ordered.STLR.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ordered.STLR.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ld64b.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ld64b.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.St64bv0.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.St64bv0.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Sttrb.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Sttrb.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.St64b.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.St64b.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

end
end IsaWitness.Forms.Impl
