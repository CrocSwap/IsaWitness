module
public import IsaWitness.Cycle.Proof.User.Effects.InvalidationPolicy
public import IsaWitness.Cycle.Proof.User.Effects.TlbiBarriers
public import IsaWitness.Cycle.Proof.User.Effects.TlbiDecoder
public import IsaWitness.Cycle.Proof.User.Effects.Tlb

@[expose] public section

/-!
# A64 translation invalidation decoder checks

`armArchInv` models coverage by VMID, ASID, virtual address and level. A TTL
hint restricts coverage to the named level. Completion depends on the issuing PE,
shareability and the completing barrier. Selecting a chip-specific model remains
a separate obligation.

The decoder uses a 4 KiB granule. It treats unsupported operations as covering
nothing. The checks below exercise individual architecture encodings.
-/

namespace IsaWitness.Std.Tlb

set_option autoImplicit false

/-! ## 2. TLBI decoding -/

/-! ## Decoder checks -/

theorem decode_vale1is : (decodeTlbi 0xd50883bf#32 0 0 0 none).innerShareable = true ∧
    (decodeTlbi 0xd50883bf#32 0 0 0 none).lastLevelOnly = true := by decide
theorem decode_aside1is :
    (decodeTlbi 0xd5088341#32 (0x0005000000000000#64) 0 0 none).asid = some 5#16 ∧
    (decodeTlbi 0xd5088341#32 (0x0005000000000000#64) 0 0 none).vaStart = none := by decide
/-- A level-3-hinted `tlbi vale1is` (TTL = 0b0111) carries `ttl = some 3`; an unhinted one carries
none. -/
theorem decode_ttl : (decodeTlbi 0xd50883a0#32 0x0000700000000000#64 0 0 none).ttl = some 3 ∧
    (decodeTlbi 0xd50883a0#32 0 0 0 none).ttl = none := by decide
/-- A local `tlbi vale1` (CRm = 7) is a last-level VA op that is NOT inner-shareable (issuer-only
completion);
`tlbi vmalle1` (local, ASID rollover) is the all-entries local op; `dsb nsh` completes a local op
only. -/
theorem decode_vale1_local : (decodeTlbi 0xd50887a0#32 0 0 0 none).innerShareable = false ∧
    (decodeTlbi 0xd50887a0#32 0 0 0 none).lastLevelOnly = true ∧
    (decodeTlbi 0xd508871f#32 0 0 0 none).vaStart = none ∧
    (decodeTlbi 0xd508871f#32 0 0 0 none).asid = none ∧
    dsbCompletes (decodeTlbi 0xd508871f#32 0 0 0 none) 0xd503379f#32 = true ∧
    dsbCompletes (decodeTlbi 0xd508831f#32 0 0 0 none) 0xd503379f#32 = false := by decide

/-- An EL2-op TLBI (`tlbi vmalls12e1is`, op1 = 4) covers nothing: `vaStart = some 0`, `vaLen = 0`.
-/
theorem decode_el2op_nothing : (decodeTlbi 0xd50c87df#32 0 0 0 none).vaStart = some 0 ∧
    (decodeTlbi 0xd50c87df#32 0 0 0 none).vaLen = 0 := by decide

end IsaWitness.Std.Tlb
