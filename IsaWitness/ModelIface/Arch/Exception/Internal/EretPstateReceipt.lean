/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretIesb
public import IsaWitness.ModelIface.Arch.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretDebugStepFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.Only
public import IsaWitness.ModelIface.Arch.Exception.Internal.Trace
public import IsaWitness.ModelIface.Arch.Translate.Internal.Decode
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open ArmFull.Register ArmFull.Unpredictable
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Regime

namespace IsaWitness.Std.Exception.Iesb

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

-- The mode and flag actions follow SetPSTATEFromPSR__1, split at the PSTATE update boundaries.

omit hMF in
private def setReturnMode (spsr : BitVec 64) (illegal_psr_state : Bool) : SailM Unit := do
  let spsr_in := spsr
  if (illegal_psr_state : Bool)
  then
    (do
      let w__3 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__3 with IL := 1#1 }
      let w__4 ← (( do (HaveSSBSExt ()) ) : SailM Bool )
      if (w__4 : Bool)
      then
        (do
          let w__5 ← (( do readReg PSTATE ) : SailM ProcState )
          let w__6 ← (( do (__UNKNOWN_bit ()) ) : SailM (BitVec 1) )
          writeReg PSTATE { w__5 with SSBS := w__6 })
      else (pure (()))
      let w__7 ← (( do (HaveBTIExt ()) ) : SailM Bool )
      if (w__7 : Bool)
      then
        (do
          let w__8 ← (( do readReg PSTATE ) : SailM ProcState )
          let w__9 ← (( do (__UNKNOWN_bits 2) ) : SailM (BitVec 2) )
          writeReg PSTATE { w__8 with BTYPE := w__9 })
      else (pure (()))
      let w__10 ← (( do (HaveUAOExt ()) ) : SailM Bool )
      if (w__10 : Bool)
      then
        (do
          let w__11 ← (( do readReg PSTATE ) : SailM ProcState )
          let w__12 ← (( do (__UNKNOWN_bit ()) ) : SailM (BitVec 1) )
          writeReg PSTATE { w__11 with UAO := w__12 })
      else (pure (()))
      let w__13 ← (( do (HaveDITExt ()) ) : SailM Bool )
      if (w__13 : Bool)
      then
        (do
          let w__14 ← (( do readReg PSTATE ) : SailM ProcState )
          let w__15 ← (( do (__UNKNOWN_bit ()) ) : SailM (BitVec 1) )
          writeReg PSTATE { w__14 with DIT := w__15 })
      else (pure (()))
      let w__16 ← (( do (HaveMTEExt ()) ) : SailM Bool )
      if (w__16 : Bool)
      then
        (do
          let w__17 ← (( do readReg PSTATE ) : SailM ProcState )
          let w__18 ← (( do (__UNKNOWN_bit ()) ) : SailM (BitVec 1) )
          writeReg PSTATE { w__17 with TCO := w__18 })
      else (pure (())))
  else
    (do
      ArmFull.assert (20 <b (Sail.BitVec.length spsr_in))
          "sail-inputs/03-v8_base.sail:8861.34-8861.35"
      let w__19 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE
          { w__19 with IL := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access spsr 20)])) }
      if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access spsr 4)])) == 1#1) : Bool)
      then
        (do
          (AArch32_WriteMode (Sail.BitVec.extractLsb spsr 4 0))
          let w__20 ← (( do (HaveSSBSExt ()) ) : SailM Bool )
          if (w__20 : Bool)
          then
            (do
              ArmFull.assert (23 <b (Sail.BitVec.length spsr_in))
                  "sail-inputs/03-v8_base.sail:8866.42-8866.43"
              let w__21 ← (( do readReg PSTATE ) : SailM ProcState )
              writeReg PSTATE { w__21 with SSBS := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                    spsr 23)])) })
          else (pure (())))
      else
        (do
          let w__22 ← (( do readReg PSTATE ) : SailM ProcState )
          writeReg PSTATE { w__22 with nRW := 0#1 }
          let w__23 ← (( do readReg PSTATE ) : SailM ProcState )
          writeReg PSTATE { w__23 with EL := (Sail.BitVec.extractLsb spsr 3 2) }
          let w__24 ← (( do readReg PSTATE ) : SailM ProcState )
          writeReg PSTATE
              { w__24 with SP := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access spsr 0)])) }
          let w__25 ← (( do (HaveBTIExt ()) ) : SailM Bool )
          if (w__25 : Bool)
          then
            (do
              let w__26 ← (( do readReg PSTATE ) : SailM ProcState )
              writeReg PSTATE { w__26 with BTYPE := (Sail.BitVec.extractLsb spsr 11 10) })
          else (pure (()))
          let w__27 ← (( do (HaveSSBSExt ()) ) : SailM Bool )
          if (w__27 : Bool)
          then
            (do
              let w__28 ← (( do readReg PSTATE ) : SailM ProcState )
              writeReg PSTATE { w__28 with SSBS := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                    spsr 12)])) })
          else (pure (()))
          let w__29 ← (( do (HaveUAOExt ()) ) : SailM Bool )
          if (w__29 : Bool)
          then
            (do
              ArmFull.assert (23 <b (Sail.BitVec.length spsr_in))
                  "sail-inputs/03-v8_base.sail:8881.42-8881.43"
              let w__30 ← (( do readReg PSTATE ) : SailM ProcState )
              writeReg PSTATE { w__30 with UAO := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                    spsr 23)])) })
          else (pure (()))
          let w__31 ← (( do (HaveDITExt ()) ) : SailM Bool )
          if (w__31 : Bool)
          then
            (do
              ArmFull.assert (24 <b (Sail.BitVec.length spsr_in))
                  "sail-inputs/03-v8_base.sail:8885.42-8885.43"
              let w__32 ← (( do readReg PSTATE ) : SailM ProcState )
              writeReg PSTATE { w__32 with DIT := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                    spsr 24)])) })
          else (pure (()))
          let w__33 ← (( do (HaveMTEExt ()) ) : SailM Bool )
          if (w__33 : Bool)
          then
            (do
              ArmFull.assert (25 <b (Sail.BitVec.length spsr_in))
                  "sail-inputs/03-v8_base.sail:8889.42-8889.43"
              let w__34 ← (( do readReg PSTATE ) : SailM ProcState )
              writeReg PSTATE { w__34 with TCO := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                    spsr 25)])) })
          else (pure (()))
          let w__35 ← (( do (HaveGCS ()) ) : SailM Bool )
          if (w__35 : Bool)
          then
            (do
              ArmFull.assert (34 <b (Sail.BitVec.length spsr_in))
                  "sail-inputs/03-v8_base.sail:8893.42-8893.43"
              let w__36 ← (( do readReg PSTATE ) : SailM ProcState )
              writeReg PSTATE
                  { w__36 with EXLOCK := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                    spsr 34)])) })
          else (pure (()))))

omit hMF in
private def setFlagCommon (spsr_in : BitVec 64) : SailM Unit := do
  let spsr := spsr_in
  let split_vec := (Sail.BitVec.extractLsb spsr 31 28)
  let w__41 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__41 with N := (Sail.BitVec.extractLsb split_vec 3 3) }
  let w__42 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__42 with Z := (Sail.BitVec.extractLsb split_vec 2 2) }
  let w__43 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__43 with C := (Sail.BitVec.extractLsb split_vec 1 1) }
  let w__44 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__44 with V := (Sail.BitVec.extractLsb split_vec 0 0) }
  let w__45 ← (( do (HavePANExt ()) ) : SailM Bool )
  if (w__45 : Bool)
  then
    (do
      let w__46 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE
          { w__46 with PAN := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access spsr 22)])) })
  else (pure (()))

omit hMF in
private def setFlagA64 (spsr : BitVec 64) : SailM Unit := do
  let w__62 ← (( do (HaveFeatNMI ()) ) : SailM Bool )
  if (w__62 : Bool)
  then
    (do
      let w__63 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__63 with ALLINT := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
            spsr 13)])) })
  else (pure (()))
  let split_vec := (Sail.BitVec.extractLsb spsr 9 6)
  let w__64 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__64 with D := (Sail.BitVec.extractLsb split_vec 3 3) }
  let w__65 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__65 with A := (Sail.BitVec.extractLsb split_vec 2 2) }
  let w__66 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__66 with I := (Sail.BitVec.extractLsb split_vec 1 1) }
  let w__67 ← (( do readReg PSTATE ) : SailM ProcState )
  writeReg PSTATE { w__67 with F := (Sail.BitVec.extractLsb split_vec 0 0) }

omit hMF in
private def adjustFlagSpsr (spsr : BitVec 64) : SailM (BitVec 64) := do
  let spsr_in := spsr
  let w__39 ← (( do
    if ((← do
         let w__37 ← (( do readReg PSTATE ) : SailM ProcState )
         (pure (((w__37.IL == 1#1) : Bool)))) : Bool)
    then
      (do
        let w__38 ← (( do readReg PSTATE ) : SailM ProcState )
        (pure (((w__38.nRW == 1#1) : Bool))))
    else (pure false) ) : SailM Bool )
  let spsr ← (( do
    if (w__39 : Bool)
    then
      (do
        let w__40 ← (( do (ConstrainUnpredictableBool Unpredictable_ILZEROT) ) : SailM Bool )
        if (w__40 : Bool)
        then
          (do
            ArmFull.assert (5 <b (Sail.BitVec.length spsr_in))
                "sail-inputs/03-v8_base.sail:8901.37-8901.38"
            let spsr : (BitVec 64) := (BitVec.update spsr 5 (Bit 0#1))
            (pure (spsr)))
        else (pure (spsr)))
    else (pure (spsr)) ) : SailM (BitVec 64) )
  pure spsr

omit hMF in
private def setWidthFlags (spsr : BitVec 64) (from_aarch64 : Bool) : SailM Unit := do
  let w__47 ← (( do readReg PSTATE ) : SailM ProcState )
  if ((w__47.nRW == 1#1) : Bool)
  then
    (do
      let w__48 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE
          { w__48 with Q := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access spsr 27)])) }
      let w__49 ← (( do readReg PSTATE ) : SailM ProcState )
      let w__50 ← (( do (RestoredITBits spsr) ) : SailM (BitVec 8) )
      writeReg PSTATE { w__49 with IT := w__50 }
      writeReg ShouldAdvanceIT false
      let w__51 ← (( do (HaveDITExt ()) ) : SailM Bool )
      if (w__51 : Bool)
      then
        (do
          let w__52 ← (( do readReg PSTATE ) : SailM ProcState )
          let w__54 ← (( do
            (pure ((← do
                  (Restarting ())) || from_aarch64)) ) : SailM Bool )
          let w__55 : (BitVec 1) :=
            if (w__54 : Bool)
            then (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access spsr 24)]))
            else (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access spsr 21)]))
          writeReg PSTATE { w__52 with DIT := w__55 })
      else (pure (()))
      let w__56 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__56 with GE := (Sail.BitVec.extractLsb spsr 19 16) }
      let w__57 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE
          { w__57 with E := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access spsr 9)])) }
      let split_vec := (Sail.BitVec.extractLsb spsr 8 6)
      let w__58 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__58 with A := (Sail.BitVec.extractLsb split_vec 2 2) }
      let w__59 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__59 with I := (Sail.BitVec.extractLsb split_vec 1 1) }
      let w__60 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE { w__60 with F := (Sail.BitVec.extractLsb split_vec 0 0) }
      let w__61 ← (( do readReg PSTATE ) : SailM ProcState )
      writeReg PSTATE
          { w__61 with T := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access spsr 5)])) })
  else setFlagA64 spsr

omit hMF in
private def setReturnFlags (spsr : BitVec 64) (fromA64 : Bool) : SailM Unit := do
  let adjusted ← adjustFlagSpsr spsr
  setFlagCommon adjusted
  setWidthFlags adjusted fromA64

private theorem setPSR_split (spsr : BitVec 64) (illegal : Bool) :
    SetPSTATEFromPSR__1 spsr illegal = (do
      let currentA32 ← UsingAArch32 ()
      let p ← readReg PSTATE
      let ss ← DebugExceptionReturnSS spsr
      writeReg PSTATE { p with SS := ss }
      writeReg ShouldAdvanceSS false
      setReturnMode spsr illegal
      setReturnFlags spsr (!currentA32)) := by
  simp only [SetPSTATEFromPSR__1, setReturnMode, setReturnFlags, adjustFlagSpsr, setFlagCommon,
    setWidthFlags, setFlagA64, bind_assoc, pure_bind, ite_bind_eq]


-- Normalize each model register update before composing it with the next one.
omit hMF in
private def putPstate (update : ProcState → ProcState) : SailM Unit := do
  let p ← readReg PSTATE
  writeReg PSTATE (update p)

omit hMF in
private def putWhen (feature : Feature) (update : ProcState → ProcState) : SailM Unit := do
  if ← IsFeatureImplemented feature then putPstate update else pure ()

omit hMF in
def afterPstate (s : State) (update : ProcState → ProcState) : State :=
  { s with regs := { s.regs with PSTATE := update s.regs.PSTATE } }

omit hMF in
private def whenPstate (s : State) (feature : Feature) (update : ProcState → ProcState) :=
  afterPstate s (fun p => if featureAt s.regs feature then update p else p)

private theorem putPstate_run (s : State) (update : ProcState → ProcState) :
    putPstate update s = .ok () (afterPstate s update) := rfl

private theorem putWhen_run (s : State) (feature : Feature) (update : ProcState → ProcState) :
    putWhen feature update s = .ok () (whenPstate s feature update) := by
  unfold putWhen whenPstate
  rw [bind_okS (feature_run feature s)]
  cases h : featureAt s.regs feature <;> simp [putPstate_run, afterPstate, pure, EStateM.pure]

omit hMF in
private def sailBit (word : BitVec 64) (index : Nat) : BitVec 1 :=
  BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access word index])

omit hMF in
private def legalMode (spsr : BitVec 64) : SailM Unit := do
  putPstate (fun p => { p with IL := sailBit spsr 20 })
  putPstate (fun p => { p with nRW := 0#1 })
  putPstate (fun p => { p with EL := Sail.BitVec.extractLsb spsr 3 2 })
  putPstate (fun p => { p with SP := sailBit spsr 0 })
  putWhen .FEAT_BTI (fun p => { p with BTYPE := Sail.BitVec.extractLsb spsr 11 10 })
  putWhen .FEAT_SSBS (fun p => { p with SSBS := sailBit spsr 12 })
  putWhen .FEAT_UAO (fun p => { p with UAO := sailBit spsr 23 })
  putWhen .FEAT_DIT (fun p => { p with DIT := sailBit spsr 24 })
  putWhen .FEAT_MTE (fun p => { p with TCO := sailBit spsr 25 })
  putWhen .FEAT_GCS (fun p => { p with EXLOCK := sailBit spsr 34 })

private theorem setMode_legal (spsr : BitVec 64) (toA64 : spsr.getLsbD 4 = false) :
    setReturnMode spsr false = legalMode spsr := by
  have bit4 : sailBit spsr 4 = 0#1 := by
    unfold sailBit
    rw [IsaWitness.Std.Translate.Proof.bit_access _ _ (by decide), toA64]
    rfl
  have b4 : (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access spsr 4]) == 1#1) = false := by
    change (sailBit spsr 4 == 1#1) = false
    rw [bit4]
    rfl
  simp (config := { decide := true }) only [setReturnMode, legalMode, putPstate, putWhen, sailBit,
    HaveBTIExt, HaveSSBSExt, HaveUAOExt, HaveDITExt, HaveMTEExt, HaveGCS, b4,
    Sail.BitVec.length, ArmFull.assert, PreSail.assert, bind_assoc, pure_bind,
    ite_bind_eq, ite_true, ite_false, Bool.false_eq_true]

private theorem bind_putPstate {α : Type} (s : State) (update : ProcState → ProcState)
    (next : Unit → SailM α) : (putPstate update >>= next) s = next () (afterPstate s update) :=
  bind_okS (putPstate_run s update)

private theorem bind_putWhen {α : Type} (s : State) (feature : Feature) (update : ProcState →
    ProcState)
    (next : Unit → SailM α) : (putWhen feature update >>= next) s = next () (whenPstate s feature
        update) :=
  bind_okS (putWhen_run s feature update)

private theorem afterPstate_comp (s : State) (first second : ProcState → ProcState) :
    afterPstate (afterPstate s first) second = afterPstate s (fun p => second (first p)) := rfl

private theorem when_afterPstate (s : State) (first : ProcState → ProcState) (feature : Feature)
    (update : ProcState → ProcState) :
    whenPstate (afterPstate s first) feature update =
      afterPstate s (fun p => if featureAt s.regs feature then update (first p) else first p) := rfl

omit hMF in
private def tweakPstate (enabled : Bool) (p : ProcState) (update : ProcState → ProcState) :=
  if enabled then update p else p

private theorem tweakPstate_nrw (enabled : Bool) (p : ProcState) (update : ProcState → ProcState)
    (preserves : ∀ q, (update q).nRW = q.nRW) :
    (tweakPstate enabled p update).nRW = p.nRW := by
  cases enabled <;> simp [tweakPstate, preserves]

omit hMF in
private def legalPstate (spsr : BitVec 64) (r : Regs) : ProcState :=
  let p := { r.PSTATE with
    IL := sailBit spsr 20
    nRW := 0#1
    EL := Sail.BitVec.extractLsb spsr 3 2
    SP := sailBit spsr 0 }
  let p := tweakPstate (featureAt r .FEAT_BTI) p (fun p =>
      { p with BTYPE := Sail.BitVec.extractLsb spsr 11 10 })
  let p := tweakPstate (featureAt r .FEAT_SSBS) p (fun p => { p with SSBS := sailBit spsr 12 })
  let p := tweakPstate (featureAt r .FEAT_UAO) p (fun p => { p with UAO := sailBit spsr 23 })
  let p := tweakPstate (featureAt r .FEAT_DIT) p (fun p => { p with DIT := sailBit spsr 24 })
  let p := tweakPstate (featureAt r .FEAT_MTE) p (fun p => { p with TCO := sailBit spsr 25 })
  tweakPstate (featureAt r .FEAT_GCS) p (fun p => { p with EXLOCK := sailBit spsr 34 })

private theorem legalMode_run (spsr : BitVec 64) (s : State) :
    legalMode spsr s = .ok () (afterPstate s (fun _ => legalPstate spsr s.regs)) := by
  simp only [legalMode, bind_putPstate, bind_putWhen, putWhen_run, afterPstate_comp,
      when_afterPstate]
  rfl

omit hMF in
private def drawBits (n site : Nat) (s : State) : BitVec n :=
  oracleChoiceSource.chooseAt (.bitvector n) (nextLabel site s) (bumpState site s).choiceState

private theorem unknown_bit_run (s : State) :
    __UNKNOWN_bit () s = .ok (drawBits 1 11 s) (bumpState 11 s) := rfl

private theorem unknown_bits2_run (s : State) :
    __UNKNOWN_bits 2 s = .ok (drawBits 2 6 s) (bumpState 6 s) := rfl

omit hMF in
private def putDrawWhen {n : Nat} (feature : Feature) (draw : SailM (BitVec n))
    (update : ProcState → BitVec n → ProcState) : SailM Unit := do
  if ← IsFeatureImplemented feature then
    let p ← readReg PSTATE
    let value ← draw
    writeReg PSTATE (update p value)
  else pure ()

omit hMF in
private def afterDrawWhen {n : Nat} (s : State) (feature : Feature) (site : Nat)
    (update : ProcState → BitVec n → ProcState) : State :=
  let enabled := featureAt s.regs feature
  let occurrences := if enabled then (bumpState site s).choiceOcc else s.choiceOcc
  afterPstate { s with choiceOcc := occurrences }
    (fun p => if enabled then update p (drawBits n site s) else p)

private theorem putDrawWhen_run {n : Nat} (s : State) (feature : Feature) (site : Nat) (draw : SailM
    (BitVec n))
    (update : ProcState → BitVec n → ProcState)
    (hdraw : draw s = .ok (drawBits n site s) (bumpState site s)) :
    putDrawWhen feature draw update s = .ok () (afterDrawWhen s feature site update) := by
  unfold putDrawWhen afterDrawWhen
  rw [bind_okS (feature_run feature s)]
  cases enabled : featureAt s.regs feature <;>
    simp [bind, EStateM.bind, PreSail.readReg_apply, hdraw, pure, EStateM.pure,
      afterPstate, bumpState] <;> rfl

omit hMF in
private def illegalMode : SailM Unit := do
  putPstate (fun p => { p with IL := 1#1 })
  putDrawWhen .FEAT_SSBS (__UNKNOWN_bit ()) (fun p value => { p with SSBS := value })
  putDrawWhen .FEAT_BTI (__UNKNOWN_bits 2) (fun p value => { p with BTYPE := value })
  putDrawWhen .FEAT_UAO (__UNKNOWN_bit ()) (fun p value => { p with UAO := value })
  putDrawWhen .FEAT_DIT (__UNKNOWN_bit ()) (fun p value => { p with DIT := value })
  putDrawWhen .FEAT_MTE (__UNKNOWN_bit ()) (fun p value => { p with TCO := value })

private theorem setMode_illegal (spsr : BitVec 64) : setReturnMode spsr true = illegalMode := by
  simp only [setReturnMode, illegalMode, putPstate, putDrawWhen, HaveSSBSExt, HaveBTIExt,
      HaveUAOExt,
    HaveDITExt, HaveMTEExt, bind_assoc, pure_bind, ite_bind_eq, ite_true]

omit hMF in
private def illegalModeResult (s : State) : EretDraws × State :=
  let start := afterPstate s (fun p => { p with IL := 1#1 })
  let afterSsbs := afterDrawWhen start .FEAT_SSBS 11 (fun p value => { p with SSBS := value })
  let afterBtype := afterDrawWhen afterSsbs .FEAT_BTI 6 (fun p value => { p with BTYPE := value })
  let afterUao := afterDrawWhen afterBtype .FEAT_UAO 11 (fun p value => { p with UAO := value })
  let afterDit := afterDrawWhen afterUao .FEAT_DIT 11 (fun p value => { p with DIT := value })
  let afterTco := afterDrawWhen afterDit .FEAT_MTE 11 (fun p value => { p with TCO := value })
  (⟨drawBits 1 11 start, drawBits 2 6 afterSsbs, drawBits 1 11 afterBtype,
    drawBits 1 11 afterUao, drawBits 1 11 afterDit⟩, afterTco)

omit hMF in
private def illegalModeValue (s : State) : State := (illegalModeResult s).2

private theorem illegalMode_run (s : State) :
    illegalMode s = .ok () (illegalModeValue s) := by
  simp only [illegalMode, illegalModeValue, illegalModeResult, bind_putPstate]
  repeat first
    | rw [bind_okS (putDrawWhen_run _ _ _ _ _ (unknown_bit_run _))]
    | rw [bind_okS (putDrawWhen_run _ _ _ _ _ (unknown_bits2_run _))]
  exact putDrawWhen_run _ _ _ _ _ (unknown_bit_run _)
omit hMF in
private def setCommonSimple (spsr : BitVec 64) : SailM Unit := do
  let nzcv := Sail.BitVec.extractLsb spsr 31 28
  putPstate (fun p => { p with N := Sail.BitVec.extractLsb nzcv 3 3 })
  putPstate (fun p => { p with Z := Sail.BitVec.extractLsb nzcv 2 2 })
  putPstate (fun p => { p with C := Sail.BitVec.extractLsb nzcv 1 1 })
  putPstate (fun p => { p with V := Sail.BitVec.extractLsb nzcv 0 0 })
  putWhen .FEAT_PAN (fun p => { p with PAN := sailBit spsr 22 })

private theorem setFlagCommon_eq (spsr : BitVec 64) :
    setFlagCommon spsr = setCommonSimple spsr := by
  simp only [setFlagCommon, setCommonSimple, putPstate, putWhen, sailBit, HavePANExt,
    bind_assoc]

omit hMF in
private def setFlagCommonValue (s : State) (spsr : BitVec 64) : State :=
  let nzcv := Sail.BitVec.extractLsb spsr 31 28
  let u := afterPstate s (fun p => { p with
    N := Sail.BitVec.extractLsb nzcv 3 3
    Z := Sail.BitVec.extractLsb nzcv 2 2
    C := Sail.BitVec.extractLsb nzcv 1 1
    V := Sail.BitVec.extractLsb nzcv 0 0 })
  whenPstate u .FEAT_PAN (fun p => { p with PAN := sailBit spsr 22 })

private theorem setFlagCommon_run (s : State) (spsr : BitVec 64) :
    setFlagCommon spsr s = .ok () (setFlagCommonValue s spsr) := by
  simp only [setFlagCommon_eq, setCommonSimple, bind_putPstate, putWhen_run, afterPstate_comp]
  rfl

private theorem setFlagCommon_nrw (s : State) (spsr : BitVec 64) :
    (setFlagCommonValue s spsr).regs.PSTATE.nRW = s.regs.PSTATE.nRW := by
  unfold setFlagCommonValue whenPstate afterPstate
  dsimp only
  split <;> rfl

private theorem adjustFlagSpsr_a64 (spsr : BitVec 64) (s : State) (h : s.regs.PSTATE.nRW = 0#1) :
    adjustFlagSpsr spsr s = .ok spsr s := by
  by_cases il : s.regs.PSTATE.IL = 1#1 <;>
    simp [adjustFlagSpsr, bind, EStateM.bind, PreSail.readReg_apply, il, h, pure, EStateM.pure]

private theorem setWidthFlags_a64 (spsr : BitVec 64) (a64 : Bool) (s : State)
    (h : s.regs.PSTATE.nRW = 0#1) : setWidthFlags spsr a64 s = setFlagA64 spsr s := by
  simp [setWidthFlags, bind, EStateM.bind, PreSail.readReg_apply, h]

private theorem setReturnFlags_a64 (spsr : BitVec 64) (a64 : Bool) (s : State)
    (h : s.regs.PSTATE.nRW = 0#1) :
    setReturnFlags spsr a64 s = setFlagA64 spsr (setFlagCommonValue s spsr) := by
  rw [setReturnFlags, bind_okS (adjustFlagSpsr_a64 spsr s h),
    bind_okS (setFlagCommon_run s spsr),
    setWidthFlags_a64 spsr a64 _ ((setFlagCommon_nrw s spsr).trans h)]

omit hMF in
private def setA64Simple (spsr : BitVec 64) : SailM Unit := do
  let daif := Sail.BitVec.extractLsb spsr 9 6
  putWhen .FEAT_NMI (fun p => { p with ALLINT := sailBit spsr 13 })
  putPstate (fun p => { p with D := Sail.BitVec.extractLsb daif 3 3 })
  putPstate (fun p => { p with A := Sail.BitVec.extractLsb daif 2 2 })
  putPstate (fun p => { p with I := Sail.BitVec.extractLsb daif 1 1 })
  putPstate (fun p => { p with F := Sail.BitVec.extractLsb daif 0 0 })

private theorem setFlagA64_eq (spsr : BitVec 64) :
    setFlagA64 spsr = setA64Simple spsr := by
  simp only [setFlagA64, setA64Simple, putPstate, putWhen, sailBit, HaveFeatNMI,
    bind_assoc, pure_bind, ite_bind_eq]

omit hMF in
private def setFlagA64Value (s : State) (spsr : BitVec 64) : State :=
  let daif := Sail.BitVec.extractLsb spsr 9 6
  let u := whenPstate s .FEAT_NMI (fun p => { p with ALLINT := sailBit spsr 13 })
  afterPstate u (fun p => { p with
    D := Sail.BitVec.extractLsb daif 3 3
    A := Sail.BitVec.extractLsb daif 2 2
    I := Sail.BitVec.extractLsb daif 1 1
    F := Sail.BitVec.extractLsb daif 0 0 })

private theorem setFlagA64_run (s : State) (spsr : BitVec 64) :
    setFlagA64 spsr s = .ok () (setFlagA64Value s spsr) := by
  simp only [setFlagA64_eq, setA64Simple, bind_putPstate, bind_putWhen, putPstate_run,
      afterPstate_comp]
  rfl

private theorem sailBit_eq_slice (spsr : BitVec 64) (i : Nat) (h : i < 64) :
    sailBit spsr i = spsr.extractLsb' i 1 := by
  unfold sailBit
  rw [IsaWitness.Std.Translate.Proof.bit_access _ _ h]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hz : j = 0 := by omega
  subst j
  simp

private theorem legalMode_nrw (spsr : BitVec 64) (r : Regs) : (legalPstate spsr r).nRW = 0#1 := by
  unfold legalPstate
  dsimp only
  simp (disch := intro; rfl) only [tweakPstate_nrw]

private theorem afterDrawWhen_nrw {n : Nat} (s : State) (feature : Feature) (site : Nat)
    (update : ProcState → BitVec n → ProcState)
    (preserves : ∀ p value, (update p value).nRW = p.nRW) :
    (afterDrawWhen s feature site update).regs.PSTATE.nRW = s.regs.PSTATE.nRW := by
  unfold afterDrawWhen afterPstate
  dsimp only
  split <;> simp only [preserves]

private theorem illegalMode_nrw (s : State) : (illegalModeValue s).regs.PSTATE.nRW =
    s.regs.PSTATE.nRW := by
  unfold illegalModeValue illegalModeResult
  dsimp only
  simp (disch := intro _ _; rfl) only [afterDrawWhen_nrw]
  rfl

omit hMF in
private def modeState (spsr : BitVec 64) (illegal : Bool) (s : State) : State :=
  if illegal then illegalModeValue s else afterPstate s (fun _ => legalPstate spsr s.regs)

private theorem setReturnMode_run (spsr : BitVec 64) (illegal : Bool) (s : State)
    (toA64 : spsr.getLsbD 4 = false) :
    setReturnMode spsr illegal s = .ok () (modeState spsr illegal s) := by
  cases illegal
  · rw [setMode_legal _ toA64, legalMode_run]
    rfl
  · rw [setMode_illegal, illegalMode_run]
    rfl

private theorem modeState_nrw (spsr : BitVec 64) (illegal : Bool) (s : State)
    (fromA64 : s.regs.PSTATE.nRW = 0#1) : (modeState spsr illegal s).regs.PSTATE.nRW = 0#1 := by
  cases illegal
  · exact legalMode_nrw spsr s.regs
  · exact (illegalMode_nrw s).trans fromA64

omit hMF in
private def afterReturnSs (s u : State) (ss : BitVec 1) : State :=
  let p := { s.regs.PSTATE with SS := ss }
  { u with regs := { u.regs with PSTATE := p, ShouldAdvanceSS := false } }

private theorem setReturnSs_run (s u : State) (ss : BitVec 1) :
    (do
      writeReg PSTATE { s.regs.PSTATE with SS := ss }
      writeReg ShouldAdvanceSS false : SailM Unit) u = .ok () (afterReturnSs s u ss) := rfl

omit hMF in
private def finishPstate (spsr : BitVec 64) (illegal : Bool) (s u : State) (ss : BitVec 1) : State
    :=
  setFlagA64Value (setFlagCommonValue (modeState spsr illegal (afterReturnSs s u ss)) spsr) spsr

private theorem setPSR_model {s t : State} {spsr : BitVec 64} {illegal : Bool}
    (fromA64 : s.regs.PSTATE.nRW = 0#1) (toA64 : spsr.getLsbD 4 = false)
    (run : SetPSTATEFromPSR__1 spsr illegal s = .ok () t) :
    ∃ ss u, DebugExceptionReturnSS spsr s = .ok ss u ∧ t = finishPstate spsr illegal s u ss := by
  have only := usingAArch32_nrw0 s fromA64
  rw [setPSR_split] at run
  rcases only with a64 | ⟨message, error⟩
  · rw [bind_okS a64, bind_okS (show readReg PSTATE s = .ok s.regs.PSTATE s from rfl)] at run
    obtain ⟨ss, u, hss, afterSs⟩ := bind_ok run
    have nrw : (afterReturnSs s u ss).regs.PSTATE.nRW = 0#1 := fromA64
    rw [← bind_assoc, bind_okS (setReturnSs_run s u ss),
      bind_okS (setReturnMode_run spsr illegal _ toA64),
      setReturnFlags_a64 spsr _ _ (modeState_nrw spsr illegal _ nrw), setFlagA64_run] at afterSs
    exact ⟨ss, u, hss, (EStateM.Result.ok.inj afterSs).2.symm⟩
  · simp [bind, EStateM.bind, error] at run

private theorem returnBit28 (word : BitVec 64) :
    Sail.BitVec.extractLsb (Sail.BitVec.extractLsb word 31 28) 0 0 = word.extractLsb' 28 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hz : j = 0 := by omega
  subst j
  simp [Sail.BitVec.extractLsb]


private theorem returnBit29 (word : BitVec 64) :
    Sail.BitVec.extractLsb (Sail.BitVec.extractLsb word 31 28) 1 1 = word.extractLsb' 29 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hz : j = 0 := by omega
  subst j
  simp [Sail.BitVec.extractLsb]


private theorem returnBit30 (word : BitVec 64) :
    Sail.BitVec.extractLsb (Sail.BitVec.extractLsb word 31 28) 2 2 = word.extractLsb' 30 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hz : j = 0 := by omega
  subst j
  simp [Sail.BitVec.extractLsb]


private theorem returnBit31 (word : BitVec 64) :
    Sail.BitVec.extractLsb (Sail.BitVec.extractLsb word 31 28) 3 3 = word.extractLsb' 31 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hz : j = 0 := by omega
  subst j
  simp [Sail.BitVec.extractLsb]


private theorem returnBit6 (word : BitVec 64) :
    Sail.BitVec.extractLsb (Sail.BitVec.extractLsb word 9 6) 0 0 = word.extractLsb' 6 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hz : j = 0 := by omega
  subst j
  simp [Sail.BitVec.extractLsb]


private theorem returnBit7 (word : BitVec 64) :
    Sail.BitVec.extractLsb (Sail.BitVec.extractLsb word 9 6) 1 1 = word.extractLsb' 7 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hz : j = 0 := by omega
  subst j
  simp [Sail.BitVec.extractLsb]


private theorem returnBit8 (word : BitVec 64) :
    Sail.BitVec.extractLsb (Sail.BitVec.extractLsb word 9 6) 2 2 = word.extractLsb' 8 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hz : j = 0 := by omega
  subst j
  simp [Sail.BitVec.extractLsb]


private theorem returnBit9 (word : BitVec 64) :
    Sail.BitVec.extractLsb (Sail.BitVec.extractLsb word 9 6) 3 3 = word.extractLsb' 9 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hz : j = 0 := by omega
  subst j
  simp [Sail.BitVec.extractLsb]

omit hMF in
/-- The feature inputs to the modeled return's PSTATE update. -/
public def eretQueries (r : Regs) (illegal : Bool) (ss : BitVec 1) (pc : BitVec 64) : EretQ where
  illegal := illegal
  ss := ss
  bti := featureAt r .FEAT_BTI
  ssbs := featureAt r .FEAT_SSBS
  uao := featureAt r .FEAT_UAO
  dit := featureAt r .FEAT_DIT
  mte := featureAt r .FEAT_MTE
  gcs := featureAt r .FEAT_GCS
  pan := featureAt r .FEAT_PAN
  nmi := featureAt r .FEAT_NMI
  pc := pc

private theorem afterPstate_features (s : State) (update : ProcState → ProcState) (feature :
    Feature) :
    featureAt (afterPstate s update).regs feature = featureAt s.regs feature := rfl

private theorem afterDrawWhen_features {n : Nat} (s : State) (feature queried : Feature) (site :
    Nat)
    (update : ProcState → BitVec n → ProcState) :
    featureAt (afterDrawWhen s feature site update).regs queried = featureAt s.regs queried := rfl

private theorem afterDrawWhen_pstate {n : Nat} (s : State) (feature : Feature) (site : Nat)
    (update : ProcState → BitVec n → ProcState) :
    (afterDrawWhen s feature site update).regs.PSTATE =
      tweakPstate (featureAt s.regs feature) s.regs.PSTATE (fun p => update p (drawBits n site s))
          := rfl

private theorem illegalModeValue_features (s : State) (feature : Feature) :
    featureAt (illegalModeValue s).regs feature = featureAt s.regs feature := by
  simp only [illegalModeValue, illegalModeResult, afterDrawWhen_features, afterPstate_features]

private theorem illegalModeValue_pstate (s : State) :
    (illegalModeValue s).regs.PSTATE =
      let r := s.regs
      let d := (illegalModeResult s).1
      let p := { r.PSTATE with IL := 1#1 }
      let p := tweakPstate (featureAt r .FEAT_SSBS) p (fun p => { p with SSBS := d.ssbs })
      let p := tweakPstate (featureAt r .FEAT_BTI) p (fun p => { p with BTYPE := d.btype })
      let p := tweakPstate (featureAt r .FEAT_UAO) p (fun p => { p with UAO := d.uao })
      let p := tweakPstate (featureAt r .FEAT_DIT) p (fun p => { p with DIT := d.dit })
      tweakPstate (featureAt r .FEAT_MTE) p (fun p => { p with TCO := d.tco }) := by
  simp only [illegalModeValue, illegalModeResult, afterDrawWhen_pstate, afterDrawWhen_features,
    afterPstate_features]
  rfl

private theorem setFlagCommon_features (s : State) (spsr : BitVec 64) (f : Feature) :
    featureAt (setFlagCommonValue s spsr).regs f = featureAt s.regs f := rfl

private theorem setFlagCommon_pstate (s : State) (spsr : BitVec 64) :
    (setFlagCommonValue s spsr).regs.PSTATE =
      tweakPstate (featureAt s.regs .FEAT_PAN)
        { s.regs.PSTATE with
          N := spsr.extractLsb' 31 1
          Z := spsr.extractLsb' 30 1
          C := spsr.extractLsb' 29 1
          V := spsr.extractLsb' 28 1 }
        (fun p => { p with PAN := spsr.extractLsb' 22 1 }) := by
  unfold setFlagCommonValue whenPstate
  simp only [afterPstate_features, tweakPstate, returnBit31, returnBit30, returnBit29, returnBit28,
    sailBit_eq_slice _ 22 (by decide)]
  rfl

private theorem setFlagA64_pstate (s : State) (spsr : BitVec 64) :
    (setFlagA64Value s spsr).regs.PSTATE =
      let p := tweakPstate (featureAt s.regs .FEAT_NMI) s.regs.PSTATE
        (fun p => { p with ALLINT := spsr.extractLsb' 13 1 })
      { p with
        D := spsr.extractLsb' 9 1
        A := spsr.extractLsb' 8 1
        I := spsr.extractLsb' 7 1
        F := spsr.extractLsb' 6 1 } := by
  unfold setFlagA64Value whenPstate
  simp only [tweakPstate, returnBit9, returnBit8, returnBit7, returnBit6, sailBit_eq_slice _ 13 (by
      decide)]
  rfl

omit hMF in
private def pstateDraws (s u : State) (ss : BitVec 1) : EretDraws :=
  (illegalModeResult (afterReturnSs s u ss)).1

private theorem finishPstate_value (spsr : BitVec 64) (illegal : Bool) (s u : State)
    (ss : BitVec 1) (pc : BitVec 64) (same : u.regs = s.regs) :
    (finishPstate spsr illegal s u ss).regs.PSTATE =
      eretPState (eretQueries s.regs illegal ss pc) (pstateDraws s u ss) spsr s.regs.PSTATE := by
  have features (f : Feature) : featureAt (afterReturnSs s u ss).regs f = featureAt s.regs f := by
    change featureAt u.regs f = featureAt s.regs f
    rw [same]
  have modeFeatures (f : Feature) :
      featureAt (modeState spsr illegal (afterReturnSs s u ss)).regs f = featureAt s.regs f := by
    cases illegal
    · exact features f
    · rw [show modeState spsr true (afterReturnSs s u ss) = illegalModeValue (afterReturnSs s u ss)
        from rfl,
        illegalModeValue_features, features]
  unfold finishPstate eretPState
  rw [setFlagA64_pstate, setFlagCommon_pstate, setFlagCommon_features, modeFeatures, modeFeatures]
  have psr : (afterReturnSs s u ss).regs.PSTATE = { s.regs.PSTATE with SS := ss } := rfl
  cases illegal
  · simp only [modeState, Bool.false_eq_true, ite_false, afterPstate, eretQueries]
    unfold legalPstate
    simp only [features, psr, tweakPstate, sailBit_eq_slice _ 20 (by decide),
      sailBit_eq_slice _ 0 (by decide), sailBit_eq_slice _ 12 (by decide),
      sailBit_eq_slice _ 23 (by decide), sailBit_eq_slice _ 24 (by decide),
      sailBit_eq_slice _ 25 (by decide), sailBit_eq_slice _ 34 (by decide)]
    rfl
  · simp only [modeState, ite_true, illegalModeValue_pstate, eretQueries,
      features, psr, tweakPstate, pstateDraws] <;>
      simp only [featureAt] <;> rfl
omit hMF in
private def outsidePstate (s : State) :=
  ({ s.regs with PSTATE := default, ShouldAdvanceSS := false }, s.mem, s.tags)

private theorem afterPstate_outside (s : State) (update : ProcState → ProcState) :
    outsidePstate (afterPstate s update) = outsidePstate s := rfl

private theorem afterDrawWhen_outside {n : Nat} (s : State) (feature : Feature) (site : Nat)
    (update : ProcState → BitVec n → ProcState) :
    outsidePstate (afterDrawWhen s feature site update) = outsidePstate s := rfl

private theorem pstateOutside_finish (spsr : BitVec 64) (illegal : Bool) (s u : State) (ss : BitVec
    1) :
    outsidePstate (finishPstate spsr illegal s u ss) = outsidePstate u := by
  unfold finishPstate setFlagA64Value setFlagCommonValue whenPstate
  simp only [afterPstate_outside]
  cases illegal
  · rfl
  · simp only [modeState, ite_true, illegalModeValue, illegalModeResult,
      afterDrawWhen_outside, afterPstate_outside]
    rfl

private theorem afterDrawWhen_advance {n : Nat} (s : State) (feature : Feature) (site : Nat)
    (update : ProcState → BitVec n → ProcState) :
    (afterDrawWhen s feature site update).regs.ShouldAdvanceSS = s.regs.ShouldAdvanceSS := rfl

private theorem finishPstate_advance (spsr : BitVec 64) (illegal : Bool) (s u : State) (ss : BitVec
    1) :
    (finishPstate spsr illegal s u ss).regs.ShouldAdvanceSS = false := by
  cases illegal
  · rfl
  · unfold finishPstate setFlagA64Value setFlagCommonValue whenPstate afterPstate
    change (illegalModeValue (afterReturnSs s u ss)).regs.ShouldAdvanceSS = false
    simp only [illegalModeValue, illegalModeResult, afterDrawWhen_advance]
    rfl

private theorem setFlagA64_nrw (s : State) (spsr : BitVec 64) :
    (setFlagA64Value s spsr).regs.PSTATE.nRW = s.regs.PSTATE.nRW := by
  unfold setFlagA64Value whenPstate afterPstate
  dsimp only
  split <;> rfl

private theorem finishPstate_nrw (spsr : BitVec 64) (illegal : Bool) (s u : State) (ss : BitVec 1)
    (fromA64 : s.regs.PSTATE.nRW = 0#1) :
    (finishPstate spsr illegal s u ss).regs.PSTATE.nRW = 0#1 := by
  unfold finishPstate
  rw [setFlagA64_nrw, setFlagCommon_nrw]
  exact modeState_nrw spsr illegal _ fromA64

private theorem finishPstate_regs (spsr : BitVec 64) (illegal : Bool) (s u : State) (ss : BitVec 1)
    (same : u.regs = s.regs) :
    let t := finishPstate spsr illegal s u ss
    t.regs = { s.regs with PSTATE := t.regs.PSTATE, ShouldAdvanceSS := false } := by
  dsimp only
  let t := finishPstate spsr illegal s u ss
  have masked := congrArg Prod.fst (pstateOutside_finish spsr illegal s u ss)
  change { t.regs with PSTATE := default, ShouldAdvanceSS := false } =
    { u.regs with PSTATE := default, ShouldAdvanceSS := false } at masked
  rw [same] at masked
  have eq := congrArg (fun r : Regs => { r with PSTATE := t.regs.PSTATE }) masked
  change { t.regs with ShouldAdvanceSS := false } =
    { s.regs with PSTATE := t.regs.PSTATE, ShouldAdvanceSS := false } at eq
  calc
    t.regs = { t.regs with ShouldAdvanceSS := t.regs.ShouldAdvanceSS } := rfl
    _ = { t.regs with ShouldAdvanceSS := false } :=
      congrArg (fun value => { t.regs with ShouldAdvanceSS := value })
        (finishPstate_advance spsr illegal s u ss)
    _ = _ := eq

/-- On a successful AArch64-to-AArch64 PSTATE update, record the actual software-step query,
the modeled legal or illegal field updates, and the unchanged registers and memory. -/
public theorem setPstateFromPsr_receipt {s t : State} {spsr : BitVec 64} {illegal : Bool}
    (pc : BitVec 64) (fromA64 : s.regs.PSTATE.nRW = 0#1) (toA64 : spsr.getLsbD 4 = false)
    (run : SetPSTATEFromPSR__1 spsr illegal s = .ok () t) :
    ∃ (ss : BitVec 1) (d : EretDraws),
      QueryD (DebugExceptionReturnSS spsr) s ss ∧
      t.regs = { s.regs with
        PSTATE := eretPState (eretQueries s.regs illegal ss pc) d spsr s.regs.PSTATE
        ShouldAdvanceSS := false } ∧
      t.regs.PSTATE.nRW = 0#1 ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  obtain ⟨ss, u, hss, rfl⟩ := setPSR_model fromA64 toA64 run
  have frame := eretDebugStep_rmte spsr s
  rw [hss] at frame
  have regs : u.regs = s.regs := congrArg Prod.fst frame
  have mem : u.mem = s.mem := congrArg (fun q => q.2.1) frame
  have tags : u.tags = s.tags := congrArg (fun q => q.2.2.1) frame
  have events : u.events = s.events := congrArg (fun q => q.2.2.2) frame
  have outside := pstateOutside_finish spsr illegal s u ss
  refine ⟨ss, pstateDraws s u ss,
    ⟨u, hss, regs, mem, tags, events⟩, ?_, finishPstate_nrw spsr illegal s u ss fromA64,
    (congrArg (fun q => q.2.1) outside).trans mem, (congrArg (fun q => q.2.2) outside).trans tags⟩
  rw [← finishPstate_value spsr illegal s u ss pc regs]
  exact finishPstate_regs spsr illegal s u ss regs
end
end
end IsaWitness.Std.Exception.Iesb
