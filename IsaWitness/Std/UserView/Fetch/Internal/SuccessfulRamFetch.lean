/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Fetch.Internal.Fetch
import all IsaWitness.Std.Arch.Translate.Proof.FetchPhysical
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Memory
import all IsaWitness.Std.UserView.Fetch.Internal.FetchEncoding
import all IsaWitness.Std.UserView.Fetch.Internal.FetchPrelude
import all IsaWitness.Std.UserView.Fetch.Internal.Fetch
import all IsaWitness.Std.Arch.Fetch.FetchControl
import all IsaWitness.Std.UserView.Fetch.Internal.FetchData
import all IsaWitness.Std.Arch.Exception.Internal.Head5
import all IsaWitness.Std.UserView.Fetch.Internal.FetchBacking

namespace IsaWitness.Std.Translate.Proof

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

set_option autoImplicit false
set_option maxRecDepth 12000

/-- A successful physical fetch from regular memory logged the read and
had all four backing bytes available in the actual read state. -/
private theorem physMemRead4_successfulBacking {s t : State}
    (desc : AddressDescriptor) (acc : AccessDescriptor) (result : PhysMemRetStatus × BitVec 32)
    (hG : desc.paddress.address.toNat >>> 16 ≠ GIC_BASE.toNat)
    (hU : desc.paddress.address.toNat >>> 16 ≠ UART_BASE.toNat)
    (ran : PhysMemRead desc 4 acc none s = .ok result t) :
    t.events = s.events.push (.memRead desc.paddress.address.toNat 4
      (some desc.vaddress.toNat) (AccessDescriptor_to_Access_kind acc) false) ∧
    ∀ lane < 4, ∃ byte, s.mem.get? (desc.paddress.address.toNat + lane) = some byte := by
  unfold PhysMemRead at ran
  split at ran
  · rename_i hc
    exfalso
    apply hG
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have h := congrArg BitVec.toNat hc.2
    simp [Sail.BitVec.extractLsb, ZeroExtend1, Sail.BitVec.castWidth, Sail.Int.toNatChecked,
      Sail.BitVec.zeroExtend, BitVec.extractLsb_toNat] at h
    have hp := desc.paddress.address.isLt
    have hg := GIC_BASE.isLt
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  split at ran
  · rename_i hc
    exfalso
    apply hU
    simp only [beq_iff_eq] at hc
    have h := congrArg BitVec.toNat hc
    simp [Sail.BitVec.extractLsb, ZeroExtend1, Sail.BitVec.castWidth, Sail.Int.toNatChecked,
      Sail.BitVec.zeroExtend, BitVec.extractLsb_toNat] at h
    have hp := desc.paddress.address.isLt
    have hu := UART_BASE.isLt
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  · let logged : State := {s with events := s.events.push (.memRead desc.paddress.address.toNat 4
      (some desc.vaddress.toNat) (AccessDescriptor_to_Access_kind acc) false)}
    simp only [ConcurrencyInterfaceV1.sail_mem_read, PreSail.sail_mem_read, PreSail.logEvent, read_request,
      bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure] at ran
    cases actual : (PreSail.readBytes 4 desc.paddress.address.toNat : SailM _) logged with
    | error err stop =>
      simp only [Option.map_some] at ran
      erw [actual] at ran
      cases ran
    | ok value last =>
      have ⟨same, bytes⟩ := readBytes_ok_present 4 desc.paddress.address.toNat logged last value actual
      simp only [Option.map_some] at ran
      erw [actual] at ran
      have target := (EStateM.Result.ok.inj ran).2
      rw [← target, same]
      exact ⟨rfl, bytes⟩

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.UserView

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

set_option autoImplicit false
set_option maxRecDepth 18000

/-- The actual successful A64 fetch executes one four-byte memory read
in the descriptor's scoped configuration. -/
private theorem fetchInstr_memSingle_of_success {input fetched : State} {word : BitVec 32}
    (ready : FetchScope input)
    (actual : (__FetchInstr input.regs._PC : SailM (__InstrEnc × BitVec 32)) input =
      .ok (.__A64, word) fetched) :
    ∃ (acc : AccessDescriptor) (cfg : Cfg) (start finish : State),
      InScope start input.regs._PC acc cfg ∧
      cfgAt input input.regs._PC = some cfg ∧ start.mem = input.mem ∧ start.events = input.events ∧
      accessOf acc true = fetchAccess ∧ acc.tagchecked = false ∧ acc.transactional = false ∧
      (AArch64_MemSingle_read input.regs._PC 4 acc true : SailM (BitVec 32)) start = .ok word finish := by
  obtain ⟨acc, cfg, descriptor, scope⟩ := ready.scope
  obtain ⟨chosen, created, create, rfl, descFrame, fetch, tag, transaction⟩ := ifetchAcc_run descriptor
  obtain ⟨valid, nonsecure⟩ := scope_security scope
  let afterBit : State := {created with regs := Register.BTypeCompatible.set false created.regs}
  have regsBit : afterBit.regs = Register.BTypeCompatible.set false input.regs := by
    dsimp only [afterBit]
    rw [descFrame.1]
  obtain ⟨_, start, stepped, frame⟩ := checkSoftwareStep_off afterBit
    (by rw [regsBit]; exact ready.ready.el0)
    (by rw [regsBit]; exact scope.noA32)
    (by rw [regsBit]; exact valid)
    (by rw [regsBit]; exact nonsecure)
    (by rw [regsBit]; exact ready.softwareStepOff)
  have regsCut : start.regs = cutRegs input := by
    rw [frame.1, cutRegs]
    exact congrArg (Register.__InstructionStep.set false) regsBit
  have memCut : start.mem = input.mem := frame.2.1.trans descFrame.2.1
  have eventsCut : start.events = input.events := frame.2.2.1.trans descFrame.2.2.1
  have cut := scope_cut scope regsCut memCut
  have a64 : start.regs.PSTATE.nRW = 0#1 := by rw [regsCut]; exact ready.ready.aarch64
  have pc : start.regs._PC = input.regs._PC := by rw [regsCut]; rfl
  unfold __FetchInstr at actual
  obtain ⟨_, body⟩ := afterQuietSuccess (Quiet.bv _ _) actual
  obtain ⟨_, body⟩ := afterQuietSuccess (Quiet.bv _ _) body
  obtain ⟨_, body⟩ := afterQuietSuccess (Quiet.boolAt _) body
  obtain ⟨_, body⟩ := afterQuietSuccess (by unfold undefined___InstrEnc; quiet_tac) body
  obtain ⟨_, body⟩ := afterQuietSuccess (Quiet.bv _ _) body
  rw [IsaWitness.Std.Regime.bind_okS create] at body
  have bit : SetBTypeCompatible false created = .ok () afterBit := rfl
  rw [IsaWitness.Std.Regime.bind_okS bit, IsaWitness.Std.Regime.bind_okS stepped] at body
  have read : (readReg Register.PSTATE : SailM ProcState) start = .ok start.regs.PSTATE start := rfl
  rw [IsaWitness.Std.Regime.bind_okS read] at body
  simp only [a64, beq_self_eq_true, ite_true] at body
  have aligned : start.regs._PC.toNat % 4 = 0 := pc.symm ▸ ready.ready.aligned
  have alignment := alignedPC start aligned
  obtain ⟨_, alignedInput, checked, body⟩ := IsaWitness.Std.Exception.bind_ok body
  have sameInput := (EStateM.Result.ok.inj (alignment.symm.trans checked)).2
  subst alignedInput
  have readPC : PC_read () start = .ok input.regs._PC start := by rw [← pc]; rfl
  rw [IsaWitness.Std.Regime.bind_okS readPC] at body
  obtain ⟨value, finish, memory, rest⟩ := IsaWitness.Std.Exception.bind_ok body
  obtain ⟨_, _, _, exit⟩ := IsaWitness.Std.Exception.bind_ok rest
  have equal := congrArg Prod.snd (EStateM.Result.ok.inj exit).1
  change value = word at equal
  subst value
  exact ⟨chosen, cfg, start, finish, cut, scope.cfg, memCut, eventsCut, fetch, tag, transaction, memory⟩

end IsaWitness.Std.UserView

namespace IsaWitness.Std.Translate.Proof

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate

set_option autoImplicit false
set_option maxRecDepth 20000

/-- The actual aligned IFETCH memory operation reaches a successful
physical read using the selected translation. -/
private theorem fetchMemory_physical_of_success {s final : State} {va : BitVec 64}
    {acc : AccessDescriptor} {word : BitVec 32}
    (aligned : va.toNat % 4 = 0) (tag : acc.tagchecked = false)
    (transaction : acc.transactional = false)
    {Evidence : AddressDescriptor → State → Prop}
    (translate : ∀ input, Frame s input → ∃ desc translated,
      AArch64_TranslateAddress va acc true 4 input = .ok desc translated ∧
      IsFault desc = false ∧ Register.SPESampleInFlight.get translated.regs = false ∧
      Evidence desc translated)
    (actual : (AArch64_MemSingle_read va 4 acc true : SailM (BitVec 32)) s = .ok word final) :
    ∃ desc translated input readOut readAfter,
      Evidence desc translated ∧ Frame translated input ∧
      PhysMemRead desc 4 acc none input = .ok readOut readAfter := by
  have raw : (AArch64_MemSingle_read__1 va 4 acc true false : SailM (BitVec 32)) s = .ok word final := by
    unfold AArch64_MemSingle_read at actual
    cases rawRun : (AArch64_MemSingle_read__1 va 4 acc true false : SailM (BitVec 32)) s with
    | error e t =>
      simp only [Functor.map, EStateM.map, rawRun] at actual
      cases actual
    | ok w t =>
      simpa only [Functor.map, EStateM.map, rawRun, cast32] using actual
  unfold AArch64_MemSingle_read__1 at raw
  have sizeOk : ArmFull.assert ((4 == 1) || ((4 == 2) || ((4 == 4) || ((4 == 8) || (4 == 16)))))
      "sail-inputs/03-v8_base.sail:27987.69-27987.70" s = .ok () s := rfl
  rw [IsaWitness.Std.Regime.bind_okS sizeOk] at raw
  obtain ⟨_, entered, init, framed⟩ := FrameOk.bind (FrameOk.occ 1631)
    (fun label => FrameOk.map (Sail.BitVec.castWidth (m := 32)) (FrameOk.undefBvAt label 32)) s
  erw [IsaWitness.Std.Regime.bind_okS init] at raw
  have lse : HaveLSE2Ext () entered = .ok (featureAt entered.regs .FEAT_LSE2) entered := by
    rw [HaveLSE2Ext, feature_run]
  rw [IsaWitness.Std.Regime.bind_okS lse] at raw
  have checkWide : (do
      let okay ← AllInAlignedQuantity va 4 16
      ArmFull.assert okay "sail-inputs/03-v8_base.sail:27991.54-27991.55" : SailM Unit) entered =
        .ok () entered := by
    rw [IsaWitness.Std.Regime.bind_okS (within16_ok va aligned entered)]
    rfl
  cases wide : featureAt entered.regs .FEAT_LSE2 <;>
    simp only [wide, Bool.false_eq_true, ite_false, ite_true] at raw
  all_goals first
    | have checkNarrow : ArmFull.assert (IsAligned__1 va 4) "sail-inputs/03-v8_base.sail:27993.42-27993.43" entered =
          .ok () entered := by rw [aligned4_ok va aligned]; rfl
      obtain ⟨_, checked, observed, raw⟩ := IsaWitness.Std.Exception.bind_ok raw
      have same := (EStateM.Result.ok.inj (checkNarrow.symm.trans observed)).2
      subst checked
    | obtain ⟨_, checked, observed, raw⟩ := IsaWitness.Std.Exception.bind_ok raw
      have same := (EStateM.Result.ok.inj (checkWide.symm.trans observed)).2
      subst checked
  all_goals
    have tagCheck (t : State) :
        (do let enabled ← HaveMTE2Ext (); pure (enabled && acc.tagchecked) : SailM Bool) t =
        .ok false t := by
      rw [IsaWitness.Std.Regime.bind_okS (show HaveMTE2Ext () t = .ok (featureAt t.regs .FEAT_MTE2) t by
        rw [HaveMTE2Ext, feature_run])]
      simp only [tag, Bool.and_false, pure, EStateM.pure]
    erw [IsaWitness.Std.Regime.bind_okS (tagCheck entered)] at raw
    simp only [Bool.false_eq_true, ite_false, pure_bind] at raw
    obtain ⟨desc, translated, selected, noFault, idle, evidence⟩ := translate entered framed
    erw [IsaWitness.Std.Regime.bind_okS selected] at raw
    simp only [noFault, Bool.false_eq_true, ite_false] at raw
    have tme : HaveTME () translated = .ok (featureAt translated.regs .FEAT_TME) translated :=
      feature_run _ _
    erw [IsaWitness.Std.Regime.bind_okS tme] at raw
    cases active : featureAt translated.regs .FEAT_TME <;>
      simp only [active, transaction, Bool.false_eq_true, ite_true, ite_false, pure_bind] at raw
  all_goals
      erw [IsaWitness.Std.Regime.bind_okS (tagCheck translated)] at raw
      simp only [Bool.false_eq_true, ite_false] at raw
      have sample : (readReg Register.SPESampleInFlight : SailM Bool) translated = .ok false translated := by
        have readSample : (readReg Register.SPESampleInFlight : SailM Bool) translated =
            .ok (Register.SPESampleInFlight.get translated.regs) translated := rfl
        rw [readSample, idle]
      erw [IsaWitness.Std.Regime.bind_okS sample] at raw
      simp only [Bool.false_eq_true, ite_false] at raw
      obtain ⟨_, atomicCut, generated, atomicFrame⟩ := FrameOk.bind (FrameOk.occ 1632)
        (fun label => FrameOk.undefBool label) translated
      erw [IsaWitness.Std.Regime.bind_okS generated] at raw
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, pure_bind, ite_self] at raw
      obtain ⟨_, physical, undef, physicalFrame⟩ := FrameOk.bind (FrameOk.occ 1633)
        (fun label => FrameOk.ofQuiet (Quiet.physMemRetStatus label)) atomicCut
      erw [IsaWitness.Std.Regime.bind_okS undef] at raw
      obtain ⟨_, after, observed, _⟩ := IsaWitness.Std.Exception.bind_ok raw
      cases ran : PhysMemRead desc 4 acc none physical with
      | error e t => simp only [Functor.map, EStateM.map, ran] at observed; cases observed
      | ok result t => exact ⟨desc, translated, physical, result, t, evidence,
          atomicFrame.trans physicalFrame, ran⟩

end IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

set_option autoImplicit false
set_option maxRecDepth 18000

/-- The exact successful A64 fetch from regular memory agrees with the
scoped word view. Physical byte presence follows from the Sail read. -/
public theorem fetchWord_of_successfulRamFetch {input fetched : State} {word : BitVec 32} {pa : Nat}
    (scope : FetchScope input)
    (target : el0FetchPA? input input.regs._PC = some pa)
    (regular : ∀ lane < 4, isMMIO (pa + lane) = false)
    (actual : (__FetchInstr input.regs._PC : SailM (__InstrEnc × BitVec 32)) input =
      .ok (.__A64, word) fetched) :
    fetchWord? input input.regs._PC = some word := by
  obtain ⟨acc, c, start, finish, viewScope, config, earlyMem, _, access, tags, transaction, read⟩ :=
    fetchInstr_memSingle_of_success scope actual
  unfold el0FetchPA? at target
  rw [config] at target
  change (okResult (translate c (memOf input) fetchAccess input.regs._PC)).bind
    (fun p => some p.1) = some pa at target
  obtain ⟨update, selected⟩ :
      ∃ update, okResult (translate c (memOf input) fetchAccess input.regs._PC) = some (pa, update) := by
    cases h : okResult (translate c (memOf input) fetchAccess input.regs._PC) with
    | none => simp [h] at target
    | some raw =>
      rw [h] at target
      exact ⟨raw.2, congrArg some (show raw = (pa, raw.2) from Prod.ext (Option.some.inj target) rfl)⟩
  obtain ⟨attrs, nG, gp, singleton⟩ := okResult_singleton _ pa update selected
  let evidence := fun (desc : AddressDescriptor) (post : State) =>
    desc.paddress.address.toNat = pa ∧ post.mem = applyUpdate c.ee input.mem update
  have onTranslate (pre : State) (frame : Frame start pre) :
      ∃ desc post, AArch64_TranslateAddress input.regs._PC acc true 4 pre = .ok desc post ∧
        IsFault desc = false ∧ Register.SPESampleInFlight.get post.regs = false ∧ evidence desc post := by
    have atScope := inScope_same_regs_mem viewScope frame.1 frame.2.1
    have memory : pre.mem = input.mem := frame.2.1.trans earlyMem
    have memView : memOf pre = memOf input := by unfold memOf; rw [memory]
    have agreement := translateEquiv pre input.regs._PC acc true 4 c atScope
    dsimp only at agreement
    rw [access, memView] at agreement
    cases actualTranslation : AArch64_TranslateAddress input.regs._PC acc true 4 pre with
    | error error post => simp only [actualTranslation] at agreement
    | ok desc post =>
      simp only [actualTranslation] at agreement
      obtain ⟨alt, member, agrees, regs, mem, _⟩ := agreement
      rw [singleton, List.mem_singleton] at member
      subst alt
      obtain ⟨_, noFault, physical, _, _⟩ := agrees
      have lawful : IsFault desc = false := by rw [IsFault, noFault]; rfl
      obtain ⟨level, address, leaf, permissions, reached, _⟩ :=
        translate_ok_gp c (memOf input) fetchAccess input.regs._PC _
          (singleton ▸ List.mem_singleton_self _) _ _ _ _ rfl
      unfold RegsAfter at regs
      simp only [access, reached, show fetchAccess.fetch = true from rfl, ite_true] at regs
      have idle : Register.SPESampleInFlight.get post.regs = false := by
        rw [regs]
        exact atScope.noSPE
      exact ⟨desc, post, rfl, lawful, idle, physical, by simpa only [memory] using mem⟩
  obtain ⟨desc, translated, physicalInput, readValue, physicalOutput, ⟨address, memory⟩, frame, ran⟩ :=
    fetchMemory_physical_of_success (Evidence := evidence) scope.ready.aligned tags transaction onTranslate read
  have baseRegular : isMMIO pa = false := by simpa only [Nat.add_zero] using regular 0 (by decide)
  have nonGIC : desc.paddress.address.toNat >>> 16 ≠ GIC_BASE.toNat := by
    rw [address]
    intro bad
    simp [isMMIO, bad] at baseRegular
  have nonUART : desc.paddress.address.toNat >>> 16 ≠ UART_BASE.toNat := by
    rw [address]
    intro bad
    simp [isMMIO, bad] at baseRegular
  have backed := (physMemRead4_successfulBacking desc acc readValue nonGIC nonUART ran).2
  have valueMem : physicalInput.mem = applyUpdate c.ee input.mem update := frame.2.1.trans memory
  obtain ⟨observed, view⟩ := fetchWord_of_readBacked input input.regs._PC c pa update
    config scope.ready.aligned selected regular (by
      intro i inside
      simpa only [address, valueMem] using backed i inside)
  obtain ⟨_, _, _, _, replay, _⟩ := fetchProducer input scope observed view
  have same := congrArg Prod.snd (EStateM.Result.ok.inj (replay.symm.trans actual)).1
  exact (congrArg some same) ▸ view

end IsaWitness.Std.UserView
