/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Forms.Interface.SveV1.B
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.SvcDecode
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Chip.Interface.GB10

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open IsaWitness.Chip IsaWitness.Chip.GB10
open Cycle UserView Exception.SvcDecode
set_option autoImplicit false

/-- Classification-independent cycle entry. In particular no V1 classified-word premise. -/
structure FetchHyp (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop where
  ready : UserReadyCycle s
  hacc : ifetchAcc s = some acc
  tr : FetchTranslationOutcome s s.regs._PC c acc
  noResidual : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
    s.regs._PC).residuals = []
  noStep : s.regs.PSTATE.SS = 0#1
  hnoReset : BttNotReset s.regs
  hnoIllegal : s.regs.PSTATE.IL = 0#1
  syncCfg : CycleSynchronousEntryConfig s.regs
  nonSecure : NonSecureCycle s.regs
  hdataBacked : DataMemoryBacked s

def RetireOrTaken (decode : SailM Unit) (drawn : __InstrEnc × BitVec 32)
    (sX final : State) : Prop :=
  (∃ t u, decode sX = .ok () t ∧ retireEvent t = .ok () u ∧ userEnd u = .ok () final) ∨
  (∃ ex t, decode sX = .error (.User ex) t ∧
    ((IsExceptionTaken ex = true ∧ userEnd t = .ok () final) ∨
     (ex = .Error_Undefined () ∧ execHandler drawn.1 drawn.2 ex t =
       .error (.User (.Error_ExceptionTaken ())) final)))

def CycleResult (real : Type) [SailReal real] (inv : Inventory) (k : DeltaKey)
    (s : State) (w : BitVec 32) : Prop :=
  ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
    BttNotReset final.regs ∧
    ((cycleA64Word s = none ∧ ∃ req, cycleDraws s = .ok req s ∧
        TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) final) ∨
     (cycleA64Word s = some w ∧ ∃ drawn sF sX, ReachExec s sF sX drawn w ∧
       select w none = some (.extra k) ∧ WordResult (inv k) w sX ∧
       RetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn sX final))

def CycleFacts (inv : Inventory) : Prop :=
  ∀ (real : Type) [SailReal real] {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32}, FetchHyp s c acc → MatchesChipFull gb10 s.regs →
    s.regs._PC.toNat % 4 = 0 → fetchWord? s s.regs._PC = some w →
    ∀ k : DeltaKey, w &&& k.desc.mask = k.desc.value → CycleResult real inv k s w

end IsaWitness.Std.SveV1
