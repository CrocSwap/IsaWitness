/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Std.Grades.Interface.CT0
public import IsaWitness.Std.Grades.Interface.CT1
public import IsaWitness.Std.Grades.Interface.CT2
public import IsaWitness.Std.Grades.Interface.Speculative
public import IsaWitness.Std.Grades.Interface.Fault

/-!
# Canonical Model-Cycle `StepRel` & Release `ClaimCard` (D1640, MED-S)

Closes Reviewer-2 `MED-S` and all `MED-inherent` claim-binding items:
1. `modelCycleStep`: the canonical Sail AArch64 fetch-decode-execute cycle
   relation (`IsaWitness.ModelIface.Model.__TopLevel`), zero `ArmFull` opens.
2. `ClaimCard`: auditable release claim-card structure fixing `step :=
   modelCycleStep real`, recording the L2 chip `GradeConfig` + admissibility
   proof + L2 export name, the cited functional-spec theorem name + `refState`,
   and the ABI-bound `pub`/`pubMem`/`pol`/`outRegions`/`outLocs`/`outMem`
   printed by the release gate.
-/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.ModelIface.Model
open IsaWitness.Std
namespace IsaWitness.Std.Grades
set_option autoImplicit false

/-- **Canonical architectural cycle step relation (MED-S)**:
    the Sail AArch64 fetch-decode-execute cycle `__TopLevel ()`. Every release
    grade claim (`ClaimCard.Holds*`) fixes `step := modelCycleStep real`. -/
def modelCycleStep (real : Type) [SailReal real] : StepRel :=
  fun s t => (__TopLevel (real := real) () : SailM Unit) s = .ok () t

/-- **Release Claim Card (MED-S + MED-inherent)**:
    Packages every target-specific parameter of a V4 security/fault grade claim
    so the release gate can audit and print the L2 chip config source, ABI
    public/secret signature, output regions, and cited functional spec theorem,
    while fixing `step := modelCycleStep real`. -/
structure ClaimCard where
  /-- Target binary / function identifier. -/
  targetName : String
  /-- SHA-256 of the pinned ELF / binary artifact. -/
  binarySha256 : String
  /-- Entry PC of the target function. -/
  entryPC : BitVec 64
  /-- Pinned reachable code closure image. -/
  img : CodeImage
  /-- L2 chip hardware configuration (e.g. `gb10GradeConfig`). -/
  cfg : GradeConfig
  /-- L1 admissibility proof for `cfg`. -/
  cfgAdmissible : GradeConfig.Admissible cfg
  /-- Fully qualified L2 export name supplying `cfg` (printed by gate). -/
  cfgSource : String
  /-- ABI-bound public register/field list (printed by gate). -/
  pub : List Loc
  /-- ABI-bound public physical memory predicate (printed by gate). -/
  pubMem : Nat → Prop
  /-- Entry invariant (constrained by `InvAdmissibleV4`). -/
  inv : State → Prop
  /-- Public DIT PC window `[lo, hi)`. -/
  win : PCWindow
  /-- ABI residue policy + finite bounded output memory regions. -/
  pol : ResiduePolicy
  outRegions : List MemRegion
  /-- ABI return outputs for FR0/FR1/FR2 (`OutSpecWellFormed`). -/
  outLocs : List Loc
  outMem : List MemRegion
  /-- Reference state function from the target's functional spec theorem. -/
  refState : State → State
  /-- Cited Lean name of the target's functional spec theorem (printed by gate). -/
  specTheoremName : String
  /-- Output-check PCs, abort PC, and decided check predicates for FR0/FR1. -/
  checkPC₁ : BitVec 64
  checkPC₂ : BitVec 64
  abortPC : BitVec 64
  checkVal₁ : State → State → Bool
  checkVal₂ : State → State → Bool

/-- Canonical CT0 claim over `modelCycleStep`. -/
def ClaimCard.HoldsCT0 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT0V4 card.img (modelCycleStep real) card.pub card.pubMem card.inv

/-- Canonical CT1 claim over `modelCycleStep`. -/
def ClaimCard.HoldsCT1 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT1V4 card.cfg card.img card.win (modelCycleStep real) card.pub card.pubMem card.inv

/-- Canonical CT2.R0..R4 claims over `modelCycleStep`. -/
def ClaimCard.HoldsCT2_R0 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT2_R0_V4 card.img (modelCycleStep real) card.pub card.pubMem card.inv card.pol card.outRegions

def ClaimCard.HoldsCT2_R1 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT2_R1_V4 card.img (modelCycleStep real) card.pub card.pubMem card.inv card.pol card.outRegions

def ClaimCard.HoldsCT2_R2 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT2_R2_V4 card.img (modelCycleStep real) card.pub card.pubMem card.inv card.pol card.outRegions

def ClaimCard.HoldsCT2_R3 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT2_R3_V4 card.img (modelCycleStep real) card.pub card.pubMem card.inv card.pol card.outRegions

def ClaimCard.HoldsCT2_R4 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT2_R4_V4 card.img (modelCycleStep real) card.pub card.pubMem card.inv card.pol card.outRegions

/-- Canonical CT-S0 claim over `modelCycleStep`. -/
def ClaimCard.HoldsCT_S0 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  CT_S0_V4 card.cfg card.img (modelCycleStep real) card.pubMem card.inv card.entryPC

/-- Canonical FR0 / FR1 / FR2 claims over `modelCycleStep`. -/
def ClaimCard.HoldsFR0 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  FR0_V4 card.img (modelCycleStep real) card.inv card.checkPC₁ card.abortPC
    card.refState card.outLocs card.outMem card.checkVal₁

def ClaimCard.HoldsFR1 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  FR1_V4 card.img (modelCycleStep real) card.inv card.checkPC₁ card.checkPC₂ card.abortPC
    card.refState card.outLocs card.outMem card.checkVal₁ card.checkVal₂

def ClaimCard.HoldsFR2 (card : ClaimCard) (real : Type) [SailReal real] : Prop :=
  FR2_V4 card.img (modelCycleStep real) card.inv card.abortPC card.outLocs card.outMem


/-! ## MED-T / MED-U / HIGH-Q (V5) Addition: Typed `ClaimCardV5`

* **MED-T**: `ClaimCardV5 chipCfg specRel` binds `cfg` to the L2 chip export
  `chipCfg` by a typed equality proof (`cfgEq : card.cfg = chipCfg`) and binds
  `card.refState` to `specRel` by a typed witness (`specHolds : specRel
  card.refState`), rather than relying on unchecked `String`s.
* **MED-U**: the release gate MUST print `card.pub`, `card.pubMem`, `card.pol`,
  `card.outRegions`, `card.outLocs`, and `card.outMem` alongside the target
  function's ELF/ABI signature.
* **HIGH-Q**: all `ClaimCardV5.Holds*` predicates use the V5 (`∀-liveness`)
  contracts over `modelCycleStep real`.
-/

structure ClaimCardV5 (chipCfg : GradeConfig) (specRel : (State → State) → Prop) where
  card : ClaimCard
  /-- Typed binding to the L2 chip export (e.g. `gb10GradeConfig`). -/
  cfgEq : card.cfg = chipCfg
  /-- Typed binding of `card.refState` to the target's functional spec. -/
  specHolds : specRel card.refState

def ClaimCardV5.HoldsCT0 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT0V5 c.card.img (modelCycleStep real) c.card.pub c.card.pubMem c.card.inv

def ClaimCardV5.HoldsCT1 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT1V5 c.card.cfg c.card.img c.card.win (modelCycleStep real)
    c.card.pub c.card.pubMem c.card.inv

def ClaimCardV5.HoldsCT2_R0 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT2_R0_V5 c.card.img (modelCycleStep real) c.card.pub c.card.pubMem
    c.card.inv c.card.pol c.card.outRegions

def ClaimCardV5.HoldsCT2_R1 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT2_R1_V5 c.card.img (modelCycleStep real) c.card.pub c.card.pubMem
    c.card.inv c.card.pol c.card.outRegions

def ClaimCardV5.HoldsCT2_R2 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT2_R2_V5 c.card.img (modelCycleStep real) c.card.pub c.card.pubMem
    c.card.inv c.card.pol c.card.outRegions

def ClaimCardV5.HoldsCT2_R3 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT2_R3_V5 c.card.img (modelCycleStep real) c.card.pub c.card.pubMem
    c.card.inv c.card.pol c.card.outRegions

def ClaimCardV5.HoldsCT2_R4 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT2_R4_V5 c.card.img (modelCycleStep real) c.card.pub c.card.pubMem
    c.card.inv c.card.pol c.card.outRegions

def ClaimCardV5.HoldsCT_S0 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  CT_S0_V5 c.card.cfg c.card.img (modelCycleStep real)
    c.card.pubMem c.card.inv c.card.entryPC

def ClaimCardV5.HoldsFR0 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  FR0_V5 c.card.img (modelCycleStep real) c.card.inv c.card.checkPC₁ c.card.abortPC
    c.card.refState c.card.outLocs c.card.outMem c.card.checkVal₁

def ClaimCardV5.HoldsFR1 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  FR1_V5 c.card.img (modelCycleStep real) c.card.inv c.card.checkPC₁ c.card.checkPC₂
    c.card.abortPC c.card.refState c.card.outLocs c.card.outMem
    c.card.checkVal₁ c.card.checkVal₂

def ClaimCardV5.HoldsFR2 {chipCfg specRel} (c : ClaimCardV5 chipCfg specRel)
    (real : Type) [SailReal real] : Prop :=
  FR2_V5 c.card.img (modelCycleStep real) c.card.inv c.card.abortPC
    c.card.outLocs c.card.outMem


/-! ## MED-U (D527) Addition: Typed `AbiSignature` & `TypedClaimCard`

Mechanically enforces the binding between a `ClaimCardV5`'s `pub`, `pubMem`,
`outLocs`, `outMem`, `pol`, and `outRegions` and the target function's typed
`AbiSignature` inside Lean (D527: enforced by type, no unbuilt external gate).
-/

/-- Typed ABI function signature for mechanical claim-card binding (MED-U). -/
structure AbiSignature where
  pubInRegs : List Loc
  pubInMem : Nat → Prop
  retOutRegs : List Loc
  retOutMem : List MemRegion
  unchangedRegs : List Loc
  declSecretOutRegs : List Loc
  declSecretOutMem : List MemRegion

/-- Mechanical equality binding `ClaimCardV5` fields to `sig : AbiSignature`. -/
def ClaimCardV5.MatchesAbi {chipCfg specRel}
    (c : ClaimCardV5 chipCfg specRel) (sig : AbiSignature) : Prop :=
  c.card.pub = sig.pubInRegs ∧
  c.card.pubMem = sig.pubInMem ∧
  c.card.outLocs = sig.retOutRegs ∧
  c.card.outMem = sig.retOutMem ∧
  c.card.pol.unchangedOutRegs = sig.unchangedRegs ∧
  c.card.pol.declSecretOutRegs = sig.declSecretOutRegs ∧
  c.card.outRegions = sig.declSecretOutMem

/-- **Fully Typed Release Claim Card (MED-S + MED-T + MED-U closed)**:
    Mechanically binds `step := modelCycleStep real`, `cfg = chipCfg`,
    `specRel refState`, and `base.MatchesAbi sig` inside Lean's type system. -/
structure TypedClaimCard (chipCfg : GradeConfig)
    (specRel : (State → State) → Prop) (sig : AbiSignature) where
  base : ClaimCardV5 chipCfg specRel
  abiMatch : base.MatchesAbi sig


/-! ## MED-U' (Option a) Addition: Typed AAPCS64 Prototype (`AbiProto`,
    `AbiSignature.ofProto`, `ProtoClaimCard`)

Derives `AbiSignature` mechanically from a typed AAPCS64 function prototype
(`AbiProto`) so no self-copied `r2_selfSig` can be supplied:
* `pubInRegs ⊆ x0..x7 / v0..v7` + `SP_EL0` + `x30` (LR);
* `retOutRegs ⊆ x0..x1 / x8 / v0..v3`;
* `unchangedRegs ⊆ x0..x7` (callee-saved `x19..x30 + SP_EL0` are already
  enforced unchanged by `CT2_R0_V5`);
* `declSecretOutRegions` cleanly names the declared-secret output memory
  region list (closing the LOW naming nit).
-/

/-- Argument / return security classification in an AAPCS64 prototype. -/
inductive ArgSec where
  | pub
  | sec
  deriving DecidableEq, Repr

/-- AAPCS64 argument class. -/
inductive ArgKind where
  | gpr (lbl : ArgSec)
  | simd (lbl : ArgSec)
  | ptr (base : Nat) (size : Nat) (lbl : ArgSec)
  deriving DecidableEq, Repr

/-- AAPCS64 return value class (`x0..x1`, `x8` indirect result, `v0..v3`). -/
inductive RetKind where
  | void
  | gpr1 (lbl : ArgSec)
  | gpr2 (lbl : ArgSec)
  | indirectPtr (base : Nat) (size : Nat) (lbl : ArgSec)
  | simd1 (lbl : ArgSec)
  | simd4 (lbl : ArgSec)
  deriving DecidableEq, Repr

/-- Typed AAPCS64 function prototype (MED-U'). -/
structure AbiProto where
  args : List ArgKind
  pubInMem : Nat → Prop
  ret : RetKind
  /-- Argument register indices in `0..7` declared returned unchanged. -/
  unchangedArgIndices : List Nat

/-- Assign AAPCS64 public input registers (`⊆ x0..x7 / v0..v7`) from `args`. -/
def AbiProto.pubArgLocsAux : List ArgKind → Nat → Nat → List Loc
  | [], _, _ => []
  | .gpr .pub :: rest, gi, vi =>
      let cur := if h : gi < 8 then
        [.gpr ⟨gi, Nat.lt_trans h (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 22))⟩]
      else []
      cur ++ pubArgLocsAux rest (gi + 1) vi
  | .gpr .sec :: rest, gi, vi => pubArgLocsAux rest (gi + 1) vi
  | .ptr _ _ .pub :: rest, gi, vi =>
      let cur := if h : gi < 8 then
        [.gpr ⟨gi, Nat.lt_trans h (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 22))⟩]
      else []
      cur ++ pubArgLocsAux rest (gi + 1) vi
  | .ptr _ _ .sec :: rest, gi, vi => pubArgLocsAux rest (gi + 1) vi
  | .simd .pub :: rest, gi, vi =>
      let cur := if h : vi < 8 then
        [.vlow ⟨vi, Nat.lt_trans h (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 23))⟩]
      else []
      cur ++ pubArgLocsAux rest gi (vi + 1)
  | .simd .sec :: rest, gi, vi => pubArgLocsAux rest gi (vi + 1)

/-- Return output registers derived from `RetKind` (`⊆ x0..x1 / x8 / v0..v3`). -/
def RetKind.outRegs : RetKind → List Loc
  | .void => []
  | .gpr1 _ => [.gpr ⟨0, Nat.zero_lt_succ 30⟩]
  | .gpr2 _ => [.gpr ⟨0, Nat.zero_lt_succ 30⟩, .gpr ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 29)⟩]
  | .indirectPtr _ _ _ => [.gpr ⟨8, Nat.lt_add_of_pos_left (Nat.zero_lt_succ 22)⟩]
  | .simd1 _ => [.vlow ⟨0, Nat.zero_lt_succ 31⟩]
  | .simd4 _ => ((List.finRange 32).filter (fun i => i.val < 4)).map Loc.vlow

/-- Return output memory regions derived from `RetKind`. -/
def RetKind.outMem : RetKind → List MemRegion
  | .indirectPtr base size _ => [⟨base, size⟩]
  | _ => []

/-- Declared-secret return registers (`⊆ x0..x1 / x8`) derived from `RetKind`. -/
def RetKind.declSecretRegs : RetKind → List Loc
  | .gpr1 .sec => [.gpr ⟨0, Nat.zero_lt_succ 30⟩]
  | .gpr2 .sec => [.gpr ⟨0, Nat.zero_lt_succ 30⟩, .gpr ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 29)⟩]
  | .indirectPtr _ _ .sec => [.gpr ⟨8, Nat.lt_add_of_pos_left (Nat.zero_lt_succ 22)⟩]
  | _ => []

/-- Declared-secret output memory regions (clean alias for LOW naming nit). -/
def AbiProto.declSecretOutRegions (p : AbiProto) : List MemRegion :=
  match p.ret with
  | .indirectPtr base size .sec => [⟨base, size⟩]
  | _ => []

/-- **MED-U'**: derive `AbiSignature` mechanically from `p : AbiProto`. -/
def AbiSignature.ofProto (p : AbiProto) : AbiSignature :=
  { pubInRegs :=
      [.gpr ⟨30, Nat.lt_succ_self 30⟩, .field .SP_EL0] ++
      AbiProto.pubArgLocsAux p.args 0 0
  , pubInMem := p.pubInMem
  , retOutRegs := p.ret.outRegs
  , retOutMem := p.ret.outMem
  , unchangedRegs :=
      ((List.finRange 31).filter (fun i =>
        i.val ≤ 7 && p.unchangedArgIndices.contains i.val)).map Loc.gpr
  , declSecretOutRegs := p.ret.declSecretRegs
  , declSecretOutMem := p.declSecretOutRegions }

/-- **Prototype-Bound Release Claim Card (MED-U' closed)**:
    Forces `TypedClaimCard` to match `AbiSignature.ofProto proto` (no
    self-copied `r2_selfSig` possible). -/
structure ProtoClaimCard (chipCfg : GradeConfig)
    (specRel : (State → State) → Prop) (proto : AbiProto) where
  typed : TypedClaimCard chipCfg specRel (AbiSignature.ofProto proto)

end IsaWitness.Std.Grades
