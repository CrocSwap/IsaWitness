/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSimdLoadPair
public import IsaWitness.Release.TwoRun.Simd.ReadSites
public import IsaWitness.Release.TwoRun.Simd.LoadOk
import IsaWitness.ModelIface.Core.Export.RealCarrier
import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedPair
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.SeeScope
import IsaWitness.ModelIface.Step.Export.UserEightRead
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.Export.TwoRunSimd
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Release.TwoRun.Simd
open IsaWitness.Forms.Impl.Forms.SimdFpImmediate.Ldur
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start config loadAcc loadScope load_leaf
  start_mem start_get lookup memory)
open IsaWitness.Release.Export.InstructionFacts.TwoRun.Load (accRegsOk_start)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
attribute [local instance] SveV1.stepSupplier

private noncomputable abbrev input := seen form.seeIndex start
private noncomputable abbrev atRead := readStart 0 input
private noncomputable abbrev desc := loadDescriptor 0 input

private theorem sameAccess : accessOf desc true = accessOf loadAcc true := by
  change (⟨false, true, false, true⟩ : Access) = _
  rfl

private theorem initialScope : InScope start 0#64 desc config where
  cfg := loadScope.cfg
  el0 := rfl
  nonsecure := accRegsOk_start.1
  kind := .inr (.inr rfl)
  plain := ⟨accRegsOk_start.2, rfl, rfl, rfl, rfl, rfl⟩
  s1on := loadScope.s1on
  execEL0 := loadScope.execEL0
  aarch64 := loadScope.aarch64
  aa64el0 := loadScope.aa64el0
  noA32 := loadScope.noA32
  curSS := by
    have eq : desc.ss = loadAcc.ss := accRegsOk_start.1
    rw [eq]
    exact loadScope.curSS
  noSPE := loadScope.noSPE
  debugQuiet := loadScope.debugQuiet
  descMem := by
    intro a ha
    rw [sameAccess] at ha
    exact loadScope.descMem a ha

private theorem readScope : InScope atRead 0#64 desc config ∧ MemPremises atRead := by
  obtain ⟨ks, hk⟩ := read_sites 0 input
  unfold atRead
  rw [hk]
  exact ⟨IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.SeeScope.inScope_decodePrefix form.seeIndex ks initialScope,
    IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.SeeScope.memPremises_decodePrefix form.seeIndex ks ldur_ready.el0 memory⟩

private theorem addr : loadAddress 0 0 input.regs = 0#64 := by decide +kernel

private theorem le : runVal (BigEndian desc.acctype) atRead = some false := by
  change runVal (BigEndian .AccessType_ASIMD) atRead = some false
  decide +kernel

private theorem sameMem : atRead.mem = start.mem := (read_frame 0 input).2

private theorem mapped_read :
    ∃ (v : BitVec 64) (t : State), loadRead 8 0 0 input atRead = .ok v t ∧
      t.regs = atRead.regs ∧ t.mem = start.mem ∧
      ∀ i < 8, start.mem.get? (0x20000 + i) = some (v.extractLsb' (8 * i) 8) := by
  have data : DataLoadAcc desc := ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl⟩
  have mem : memOf atRead = memOf start := by unfold memOf; rw [sameMem]
  have chunks : ∀ alt ∈ (translate config (memOf atRead) (accessOf desc true) 0#64).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 8, isMMIO (pa + i) = false) ∧
        pa + 8 ≤ 2 ^ 56 ∧ ∀ i < 8, ((applyUpdate config.ee atRead.mem alt.update).get?
          (pa + i)).isSome := by
    rw [mem, sameAccess, sameMem]
    intro alt ha
    obtain ⟨⟨a,g,p,ok⟩, hu⟩ := load_leaf ha
    refine ⟨_, _, _, _, ok, by decide +kernel, by decide, ?_⟩
    intro i hi
    rw [hu, applyUpdate, start_get]
    have backed : ∀ j : Fin 8, (lookup (0x20000 + j.val)).isSome := by decide +kernel
    exact backed ⟨i,hi⟩
  let h : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadRead2.Facts := inferInstance
  obtain ⟨v,t,run,alt,ha,pa,a,g,p,ok,hr,hm,vals,_⟩ :=
    h.memRead2_quantitySingle_run (n := 8) false readScope.1 data readScope.2 (by decide)
      (by unfold inQuantity16; decide) rfl le (fun _ => rfl) chunks
  change alt ∈ (translate config (memOf atRead) (accessOf desc true) 0#64).alts at ha
  rw [mem, sameAccess] at ha
  obtain ⟨⟨_,_,_,ho⟩,hu⟩ := load_leaf ha
  rw [ho] at ok
  cases ok
  rw [hu, applyUpdate, sameMem] at hm vals
  refine ⟨v, t, ?_, hr, hm, vals⟩
  unfold loadRead
  rw [addr]
  exact Leak.read_eight_ok run

/-- Execute LDUR D3, [X0] from the mapped synthetic state. The bytes loaded at
the translated address determine the full V3 result, including its zero top half. -/
theorem mapped_ldur {real : Type} [SailReal real] (pc : Int) :
    ∃ (v : BitVec 64) (t : State),
      (__DecodeA64 (real := real) pc (encode ⟨3, 0, 0, 0, 3⟩) : SailM Unit) start = .ok () t ∧
      (t.regs._Z[3]).extractLsb' 0 128 = v.zeroExtend 128 ∧
      ∀ i < 8, start.mem.get? (0x20000 + i) = some (v.extractLsb' (8 * i) 8) := by
  obtain ⟨v, t, hr, _, _, hv⟩ := mapped_read
  obtain ⟨u, hu, hz⟩ := ldur_ok (real := real) ⟨3, 0, 0, 0, 3⟩ pc .double
    (s := start) (t := t) (v := v) rfl ldur_ready ldur_enabled hr
  exact ⟨v, u, hu, hz, hv⟩

export _root_.IsaWitness.Release.TwoRun.Simd (read_sites read_frame write_lanes ldur_ok)

theorem w_ldur_ok :
    ∃ (real : Type) (_ : SailReal real) (x : Fields) (_ : Int)
      (w : IsaWitness.Forms.Impl.LdstKit.VectorTransferSize) (s t : State)
      (v : BitVec (w.bytes * 8)),
      IsaWitness.Forms.Impl.Forms.SimdFpUnsigned.transferSize x.high x.size = some w ∧
      UserReady form s ∧ LoadEnabled form.seeIndex x.rn s ∧
      loadRead w.bytes x.rn x.imm (seen form.seeIndex s)
        (readStart x.rn (seen form.seeIndex s)) = .ok v t := by
  obtain ⟨R, ⟨inst⟩⟩ := IsaWitness.ModelIface.Core.Export.realCarrier
  obtain ⟨v, t, hr, _⟩ := mapped_read
  exact ⟨R, inst, ⟨3, 0, 0, 0, 3⟩, 4096, .double, start, t, v, rfl,
    ldur_ready, ldur_enabled, hr⟩

end IsaWitness.Release.Export.TwoRunSimd
