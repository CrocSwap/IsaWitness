module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Choices.Table

/-! Consolidated `choices_ok` for LoadStore chunk 2 (D924). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.PrfmImm.choices_ok :
    Forms.LoadStore.PrfmImm.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.PrfmImm.data.choices) := by
  ch_walk

theorem Forms.LoadStore.StrbImmPost.choices_ok :
    Forms.LoadStore.StrbImmPost.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.StrbImmPost.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Ordered.LDAR.choices_ok :
    Forms.LoadStore.Ordered.LDAR.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Ordered.LDAR.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Exclusive.STXRH.choices_ok :
    Forms.LoadStore.Exclusive.STXRH.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Exclusive.STXRH.data.choices) := by
  ch_walk

theorem Forms.LoadStore.LdrsbImmPost.choices_ok :
    Forms.LoadStore.LdrsbImmPost.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.LdrsbImmPost.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Exclusive.LDXRB.choices_ok :
    Forms.LoadStore.Exclusive.LDXRB.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Exclusive.LDXRB.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Sttr.choices_ok :
    Forms.LoadStore.Sttr.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Sttr.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Ordered.LDARH.choices_ok :
    Forms.LoadStore.Ordered.LDARH.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Ordered.LDARH.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Ordered.LDARB.choices_ok :
    Forms.LoadStore.Ordered.LDARB.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Ordered.LDARB.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Atomic.LDSET.choices_ok :
    Forms.LoadStore.Atomic.LDSET.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Atomic.LDSET.data.choices) := by
  ch_walk

theorem Forms.LoadStore.StpPost.choices_ok :
    Forms.LoadStore.StpPost.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.StpPost.data.choices) := by
  ch_walk

theorem Forms.LoadStore.LdrshImmU.choices_ok :
    Forms.LoadStore.LdrshImmU.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.LdrshImmU.data.choices) := by
  ch_walk

theorem Forms.LoadStore.LdrhImmPost.choices_ok :
    Forms.LoadStore.LdrhImmPost.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.LdrhImmPost.data.choices) := by
  ch_walk

theorem Forms.LoadStore.StrbImmU.choices_ok :
    Forms.LoadStore.StrbImmU.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.StrbImmU.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Atomic.LDSMINH.choices_ok :
    Forms.LoadStore.Atomic.LDSMINH.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Atomic.LDSMINH.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Exclusive.STLXRH.choices_ok :
    Forms.LoadStore.Exclusive.STLXRH.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Exclusive.STLXRH.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Prfum.choices_ok :
    Forms.LoadStore.Prfum.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Prfum.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Ordered.LDAPUR.choices_ok :
    Forms.LoadStore.Ordered.LDAPUR.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Ordered.LDAPUR.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Exclusive.LDXRH.choices_ok :
    Forms.LoadStore.Exclusive.LDXRH.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Exclusive.LDXRH.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Exclusive.LDXR.choices_ok :
    Forms.LoadStore.Exclusive.LDXR.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Exclusive.LDXR.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Exclusive.STLXRB.choices_ok :
    Forms.LoadStore.Exclusive.STLXRB.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Exclusive.STLXRB.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Atomic.LDSETH.choices_ok :
    Forms.LoadStore.Atomic.LDSETH.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Atomic.LDSETH.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Atomic.LDSMAX.choices_ok :
    Forms.LoadStore.Atomic.LDSMAX.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Atomic.LDSMAX.data.choices) := by
  ch_walk

theorem Forms.LoadStore.LdrLit.choices_ok :
    Forms.LoadStore.LdrLit.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.LdrLit.data.choices) := by
  ch_walk

theorem Forms.LoadStore.LdrswReg.choices_ok :
    Forms.LoadStore.LdrswReg.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.LdrswReg.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Exclusive.STXRB.choices_ok :
    Forms.LoadStore.Exclusive.STXRB.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Exclusive.STXRB.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Exclusive.STXP.choices_ok :
    Forms.LoadStore.Exclusive.STXP.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Exclusive.STXP.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Exclusive.STLXR.choices_ok :
    Forms.LoadStore.Exclusive.STLXR.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Exclusive.STLXR.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Atomic.SWPH.choices_ok :
    Forms.LoadStore.Atomic.SWPH.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Atomic.SWPH.data.choices) := by
  ch_walk

theorem Forms.LoadStore.StrImmPost.choices_ok :
    Forms.LoadStore.StrImmPost.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.StrImmPost.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Atomic.LDSMINB.choices_ok :
    Forms.LoadStore.Atomic.LDSMINB.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Atomic.LDSMINB.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Atomic.LDSMAXB.choices_ok :
    Forms.LoadStore.Atomic.LDSMAXB.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Atomic.LDSMAXB.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Sttrh.choices_ok :
    Forms.LoadStore.Sttrh.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Sttrh.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Exclusive.LDAXRB.choices_ok :
    Forms.LoadStore.Exclusive.LDAXRB.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Exclusive.LDAXRB.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Ordered.STLLR.choices_ok :
    Forms.LoadStore.Ordered.STLLR.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Ordered.STLLR.data.choices) := by
  ch_walk

theorem Forms.LoadStore.StrhImmPost.choices_ok :
    Forms.LoadStore.StrhImmPost.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.StrhImmPost.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Exclusive.STLXP.choices_ok :
    Forms.LoadStore.Exclusive.STLXP.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Exclusive.STLXP.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Ordered.LDLARB.choices_ok :
    Forms.LoadStore.Ordered.LDLARB.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Ordered.LDLARB.data.choices) := by
  ch_walk

theorem Forms.LoadStore.LdrhImmU.choices_ok :
    Forms.LoadStore.LdrhImmU.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.LdrhImmU.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Atomic.LDSETB.choices_ok :
    Forms.LoadStore.Atomic.LDSETB.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Atomic.LDSETB.data.choices) := by
  ch_walk

theorem Forms.LoadStore.LdpPost.choices_ok :
    Forms.LoadStore.LdpPost.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.LdpPost.data.choices) := by
  ch_walk

theorem Forms.LoadStore.LdrswImmU.choices_ok :
    Forms.LoadStore.LdrswImmU.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.LdrswImmU.data.choices) := by
  ch_walk

theorem Forms.LoadStore.StrReg.choices_ok :
    Forms.LoadStore.StrReg.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.StrReg.data.choices) := by
  ch_walk

theorem Forms.LoadStore.LdrhImmPre.choices_ok :
    Forms.LoadStore.LdrhImmPre.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.LdrhImmPre.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Atomic.CASB.choices_ok :
    Forms.LoadStore.Atomic.CASB.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Atomic.CASB.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Atomic.LDCLRP.choices_ok :
    Forms.LoadStore.Atomic.LDCLRP.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Atomic.LDCLRP.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Ordered.STLLRB.choices_ok :
    Forms.LoadStore.Ordered.STLLRB.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Ordered.STLLRB.data.choices) := by
  ch_walk

theorem Forms.LoadStore.PrfmReg.choices_ok :
    Forms.LoadStore.PrfmReg.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.PrfmReg.data.choices) := by
  ch_walk

theorem Forms.LoadStore.LdrswImmPost.choices_ok :
    Forms.LoadStore.LdrswImmPost.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.LdrswImmPost.data.choices) := by
  ch_walk

theorem Forms.LoadStore.Atomic.LDADD.choices_ok :
    Forms.LoadStore.Atomic.LDADD.data.AllProgs
      (·.ChoiceSites Forms.LoadStore.Atomic.LDADD.data.choices) := by
  ch_walk

end
end IsaWitness.Forms.Impl
