/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsWalk
import IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic.AtomicStoreByte
public import IsaWitness.Release.Export.TwoRunCallNodes
public import IsaWitness.ModelIface.Step.Export.UserFaultConfig
public import IsaWitness.ModelIface.Arch.Export.C3
public import IsaWitness.ModelIface.Arch.Export.UserAttrs
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunActionFrame
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000
attribute [local instance] stepSupplier

open IsaWitness.ModelIface.Step.Export.PairRetrySupply
open IsaWitness.Std.Cycle.Proof

variable {s t : State} {c : Translate.Cfg} {va : BitVec 64} {acc : AccessDescriptor}
  {pa n : Nat}

open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk

/-- A successful aligned data translation is unique. A permission fault
may still set AF, but cannot choose an independent dirty-state update. -/
private theorem alternatives {a : Access} {alt : Alt}
    (aligned : a.aligned = true) (data : a.fetch = false)
    (chosen : alt ∈ (translate c (memOf s) a va).alts) :
    ((∃ p attrs ng gp, alt.outcome = .ok p attrs ng gp) →
      (translate c (memOf s) a va).alts = [alt]) ∧
    (∀ u, alt.update = some u → ∃ db, (db = true → c.dbmWritable u.old.toNat = true) ∧
      leafUpdate u.addr u.old c.ha db = some u) := by
  have facts : Facts (hMF := inferInstance) := inferInstance
  have build {u : LeafUpdate} {addr : Nat} {d : BitVec 64} {db : Bool}
      (allow : db = true → c.dbmWritable d.toNat = true)
      (leaf : leafUpdate addr d c.ha db = some u) :
      ∃ b, (b = true → c.dbmWritable u.old.toNat = true) ∧
        leafUpdate u.addr u.old c.ha b = some u := by
    obtain ⟨addrEq,oldEq⟩ :=
      IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsWalk.leafUpdate_source leaf
    rw [addrEq,oldEq]
    exact ⟨db,allow,leaf⟩
  rcases facts.translate_cases c (memOf s) a va with
    hc | ⟨hc,r,k,l,hw⟩ | ⟨hc,r,l,p,d,tbl,hw⟩
  · rw [facts.translate_noleaf _ _ _ _ hc, List.mem_singleton] at chosen
    subst alt; exact ⟨fun ⟨_,_,_,_,ok⟩ => (by cases ok), fun _ eq => by cases eq⟩
  · rw [facts.translate_walkErr _ _ _ _ hc hw, List.mem_singleton] at chosen
    subst alt; exact ⟨fun ⟨_,_,_,_,ok⟩ => (by cases ok), fun _ eq => by cases eq⟩
  obtain ⟨al,pf,idv,afw,dbw,hal,_,hid,haf,hdb,walk⟩ :=
    facts.translate_ok_shape _ _ _ _ hc hw
  have na : al = false := by simp [hal,aligned]
  have nd : idv = false := by simp [hid,data]
  rw [walk] at chosen
  simp only [na,nd,Bool.false_eq_true,ite_false] at chosen
  split at chosen
  · have no := facts.fAlts_outcome chosen
    refine ⟨fun ⟨_,_,_,_,ok⟩ => (by rw [ok] at no; cases no), ?_⟩
    intro u eq
    unfold fAlts at chosen
    obtain ⟨af,ha,hm⟩ := List.mem_flatMap.mp chosen
    change alt ∈ [false].map _ at hm
    rw [List.map_cons,List.map_nil,List.mem_singleton] at hm
    subst alt
    change leafUpdate p d af false = some u at eq
    cases af
    · simp [leafUpdate] at eq
    · have enabled : c.ha = true := by
        cases en : c.ha
        · simp [haf,en] at ha
        · rfl
      exact build (db := false) (addr := p) (d := d) (by simp) (by rw [enabled]; exact eq)
  · rw [List.mem_singleton] at chosen
    rename_i off
    refine ⟨fun _ => by simp only [walk,na,nd,Bool.false_eq_true,ite_false,off,chosen],?_⟩
    intro u eq
    subst alt
    exact build (addr := p) (d := d) (db := dbw)
      (fun e => (by rw [hdb] at e; simp only [Bool.and_eq_true] at e; exact e.1)) eq

/-- The descriptor effect of one access, excluding only the actual
completed store bytes. Read and abort frames have an empty exclusion. -/
structure ActionFrame (s t : State) (c : Translate.Cfg) (va : BitVec 64)
    (acc : AccessDescriptor) (pa n : Nat) : Prop where
  control : ∀ v, cfgAt t v = cfgAt s v
  plan : ∃ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
    (∀ u ∈ alt.update.toList,
      u.addr ∈ (translate c (memOf s) (accessOf acc true) va).reads) ∧
    ∀ {v cfg}, cfgAt s v = some cfg →
      ValidUpdates (memOf s) cfg alt.update.toList ∧
      ∀ x, (∀ i < n, pa + i ≠ x) →
        memOf t x = applyUs cfg.ee (memOf s) alt.update.toList x

private theorem action {alt : Alt}
    (cfg : cfgAt s va = some c) (data : (acc.acctype == .AccessType_IFETCH) = false)
    (chosen : alt ∈ (translate c (memOf s) (accessOf acc true) va).alts)
    (control : ∀ v, cfgAt t v = cfgAt s v)
    (bytes : ∀ x, (∀ i < n, pa + i ≠ x) →
      t.mem[x]? = (applyUpdate c.ee s.mem alt.update)[x]?) :
    ActionFrame s t c va acc pa n := by
  refine ⟨control,alt,chosen,?_,?_⟩
  · intro u hu
    have eq : alt.update = some u := by simpa using hu
    exact (IsaWitness.Export.C3.walkUpdateIsFlags _ _ _ _ _ _ chosen eq).2.1
  intro v c' hv
  obtain ⟨_,ee,ha,hd⟩ := IsaWitness.Export.C3.cfgAtSharedWalkControls _ _ _ _ _ cfg hv
  have same : ∀ x, (∀ i < n, pa + i ≠ x) →
      memOf t x = (applyUpdate c.ee s.mem alt.update).getD x 0 := by
    intro x hx
    unfold memOf
    simp only [Std.ExtHashMap.getD_eq_getD_getElem?, bytes x hx]
  cases eq : alt.update with
  | none =>
    rw [eq] at same
    exact ⟨by simp [ValidUpdates],same⟩
  | some u =>
    rw [eq] at same
    obtain ⟨al,_,old,_⟩ := IsaWitness.Export.C3.walkUpdateIsFlags _ _ _ _ _ _ chosen eq
    obtain ⟨db,allow,leaf⟩ := (alternatives rfl data chosen).2 u eq
    refine ⟨⟨?_,by simp⟩,?_⟩
    · intro item inside
      have e : item = u := by simpa using inside
      subst item
      rw [← ee,← ha]
      exact ⟨al,old,db,by unfold Cfg.dbmWritable; rw [← ha,← hd]; exact allow,leaf⟩
    · intro x hx
      rw [same x hx,← ee]
      exact congrFun (IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.memOf_applyUpdate
        (hMF := inferInstance) c.ee s.mem u) x

private theorem controlOfRegs (regs : t.regs = s.regs) : ∀ v, cfgAt t v = cfgAt s v :=
  fun v => IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
    (hMF := inferInstance) s t v regs

theorem readFrame {value : BitVec (n * 8)}
    (cfg : cfgAt s va = some c) (data : (acc.acctype == .AccessType_IFETCH) = false)
    (post : ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee n value t) :
    ActionFrame s t c va acc 0 0 := by
  obtain ⟨alt,chosen,_,_,_,_,_,regs,mem,_⟩ := post
  exact action cfg data chosen (controlOfRegs regs) (by intros; rw [mem])

theorem successPA {alt : Alt} {attrs ng gp}
    (data : (acc.acctype == .AccessType_IFETCH) = false)
    (chosen : alt ∈ (translate c (memOf s) (accessOf acc true) va).alts)
    (ok : alt.outcome = .ok pa attrs ng gp) :
    (okResult (translate c (memOf s) (accessOf acc true) va)).map Prod.fst = some pa := by
  have one := (alternatives rfl data chosen).1 ⟨_,_,_,_,ok⟩
  rw [okResult,one]
  cases alt; simp only at ok; simp [ok]

/-- The excluded span starts at the successful translation's physical address. -/
theorem pairFrame {value : BitVec (8 * n)}
    (cfg : cfgAt s va = some c) (data : (acc.acctype == .AccessType_IFETCH) = false)
    (post : PairPost s (translate c (memOf s) (accessOf acc true) va) c.ee n value t) :
    ∃ pa, (okResult (translate c (memOf s) (accessOf acc true) va)).map Prod.fst = some pa ∧
      ActionFrame s t c va acc pa n := by
  obtain ⟨alt,chosen,p,a,g,b,ok,regs,mem,_⟩ := post
  refine ⟨p,?_,action cfg data chosen (controlOfRegs regs) ?_⟩
  · exact successPA data chosen ok
  · intro x hx
    rw [mem]
    exact IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.storeBytes_getElem?_out
      (hMF := inferInstance) _ p value x hx

/-- The excluded span starts at the successful translation's physical address. -/
theorem storeFrame {value : BitVec (8 * n)}
    (cfg : cfgAt s va = some c) (data : (acc.acctype == .AccessType_IFETCH) = false)
    (post : StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n value t) :
    ∃ pa, (okResult (translate c (memOf s) (accessOf acc true) va)).map Prod.fst = some pa ∧
      ActionFrame s t c va acc pa n := by
  apply pairFrame cfg data (value := value)
  obtain ⟨alt,chosen,p,a,g,b,ok,regs,mem,_,_,rest⟩ := post
  exact ⟨alt,chosen,p,a,g,b,ok,regs,mem,rest⟩

/-- Physical byte frame for the paired store, including addresses with
no user mapping. Only the data span and selected leaf may change. -/
theorem pairPost_physFrame {r : Result} {ee : Bool} {v : BitVec (8 * n)}
    (post : PairPost s r ee n v t) :
    ∃ alt ∈ r.alts, ∃ p a g b, alt.outcome = .ok p a g b ∧ t.regs = s.regs ∧
      (∀ j < n, t.mem.get? (p + j) = some (v.extractLsb' (8 * j) 8)) ∧
      (∀ q : Nat, ¬ (p ≤ q ∧ q < p + n) →
        (∀ lu, alt.update = some lu → ¬ (lu.addr ≤ q ∧ q < lu.addr + 8)) →
        t.mem.get? q = s.mem.get? q) := by
  obtain ⟨alt,chosen,p,a,g,b,ok,regs,mem,_⟩ := post
  refine ⟨alt,chosen,p,a,g,b,ok,regs,?_,?_⟩
  · intro j hj
    rw [mem]
    exact IsaWitness.Release.Instruction.Atomic.storeBytes_get_inside _ p v j hj
  · intro q outside descriptor
    rw [mem, Std.ExtHashMap.get?_eq_getElem?,
      IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.storeBytes_getElem?_out
        (hMF := inferInstance) _ p v q (by intro i hi; omega),
      ← Std.ExtHashMap.get?_eq_getElem?]
    cases eq : alt.update with
    | none => rfl
    | some u =>
      have away := descriptor u eq
      exact IsaWitness.Export.C3.updateBytesFrame _ _ _ _ (by omega)

/-- A fault reaches the exception entry with no store span. Any AF
update chosen by the walk is retained, including on permission faults. -/
theorem abortFrame {final : State}
    (ready : CycleExecReady s ∧ ExecFrame s.regs) (scope : InScope s va acc c)
    (host : c.regime = .Regime_EL20) (data : (acc.acctype == .AccessType_IFETCH) = false)
    (abort : DataAbortWitness s c acc true va final) :
    ActionFrame s final c va acc 0 0 := by
  obtain ⟨fault,before,alt,chosen,_,kind,access,regs,mem,run⟩ := abort
  obtain ⟨_,same,_,bytes,ctl⟩ :=
    Leak.AtEL.dataAbort_ready ready scope host data regs kind access
  rw [run] at same; cases same
  exact action scope.cfg data chosen ctl (by intros; rw [bytes,mem])

end IsaWitness.Release.Export.TwoRunActionFrame
end
