module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.CallArgs.LoadStoreRules

/-! Consolidated `callArgs_ok` for `LoadStore` chunk 1 (D906 cheap shape). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Kit.CallArgs.Rules IsaWitness.Forms.Kit.CallArgs.Walk
open IsaWitness.Forms.Kit.CallArgs.Mem
public section

theorem Forms.LoadStore.Atomic.LDUMAXH.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.LDUMAXH.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ldursb.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ldursb.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.LDUMINH.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.LDUMINH.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdrsbReg.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdrsbReg.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.CAS.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.CAS.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.StrhImmU.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.StrhImmU.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdrReg.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdrReg.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.LDCLRH.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.LDCLRH.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.StpOffset.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.StpOffset.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Exclusive.LDAXP.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Exclusive.LDAXP.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdrshImmPre.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdrshImmPre.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ordered.STLR_WB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ordered.STLR_WB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Sturh.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Sturh.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdrbReg.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdrbReg.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Exclusive.STXR.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Exclusive.STXR.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ldra.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ldra.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.LDCLRB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.LDCLRB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Atomic.LDCLR.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Atomic.LDCLR.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdpPre.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdpPre.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ordered.STLURB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ordered.STLURB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ordered.LDAPURB.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ordered.LDAPURB.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdrswImmPre.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdrswImmPre.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ordered.LDAPURH.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ordered.LDAPURH.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.Ordered.STLUR.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.Ordered.STLUR.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdpswPre.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdpswPre.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.LoadStore.LdrhReg.callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    Forms.LoadStore.LdrhReg.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

end
end IsaWitness.Forms.Impl
