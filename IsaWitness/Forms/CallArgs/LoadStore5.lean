module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.CallArgs.LoadStoreRules

/-! Consolidated `callArgs_ok` for `LoadStore` chunk 5 (D906 cheap shape). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Kit.CallArgs.Rules IsaWitness.Forms.Kit.CallArgs.Walk
open IsaWitness.Forms.Kit.CallArgs.Mem
public section

theorem Forms.LoadStore.StrbImmPost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.StrbImmPost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Exclusive.STXRH.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Exclusive.STXRH.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Exclusive.LDXRB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Exclusive.LDXRB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ordered.LDARH.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ordered.LDARH.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.LDSET.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.LDSET.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdrshImmU.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdrshImmU.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.StrbImmU.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.StrbImmU.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Exclusive.STLXRH.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Exclusive.STLXRH.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ordered.LDAPUR.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ordered.LDAPUR.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Exclusive.LDXR.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Exclusive.LDXR.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.LDSETH.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.LDSETH.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdrLit.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdrLit.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Exclusive.STXRB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Exclusive.STXRB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Exclusive.STLXR.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Exclusive.STLXR.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.StrImmPost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.StrImmPost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.LDSMAXB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.LDSMAXB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Exclusive.LDAXRB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Exclusive.LDAXRB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.StrhImmPost.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.StrhImmPost.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ordered.LDLARB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ordered.LDLARB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.LDSETB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.LDSETB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdrswImmU.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdrswImmU.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdrhImmPre.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdrhImmPre.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.LDCLRP.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.LDCLRP.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.PrfmReg.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.PrfmReg.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.LDADD.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.LDADD.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

end
end IsaWitness.Forms.Impl
