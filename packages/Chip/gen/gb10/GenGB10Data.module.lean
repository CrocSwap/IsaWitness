module
meta import all ArmCertV1.Machine.GB10
meta import all Gb10LinuxDeploymentV2
meta import all FamilyStaticInputs
meta import all R4fAdmissionChecks
/-! hw-1 L2 GENERATOR (evidence tier, not part of L2): evaluates the canonical GB10 sources and writes
IsaWitness/Chip/GB10/Data.lean with VALUES ONLY (every `Observation.known v _` becomes `some v`, anything else `none`;
provenance is dropped here and kept in the evidence tier). Run on the canonical farm. -/
meta section
open ArmFull ArmFull.Functions ArmCertV1.Machine
open ArmCert.Profile.Registry.Ra740f81be2028b1deb84f22cd3cace968c906e6a04c68ce7e2ef681377783795.Model (fromModel)

def obs {α : Type} (o : Observation α) (sh : α → String) : String :=
  match o with
  | .known v _ => s!"some ({sh v})"
  | _ => "none"

def allFeatures : List Feature := (List.range 259).map fun i => Feature_of_num i

def featName (f : Feature) : String := (toString (repr f)).replace "ArmFull.Feature." "."

def featMatch (name : String) (rows : Feature → Option Bool) : String :=
  let arms := allFeatures.filterMap fun f => (rows f).map fun b => s!"  | {featName f} => some {b}\n"
  s!"def {name} : Feature → Option Bool\n" ++ String.join arms ++ "  | _ => none\n"

def obsBool (o : Observation Bool) : Option Bool := match o with | .known v _ => some v | _ => none

def idRegs : List IdRegister := [.midr, .revidr, .aidr, .mpidr, .aa64dfr0, .aa64dfr1, .aa64dfr2, .aa64isar0, .aa64isar1,
  .aa64isar2, .aa64isar3, .aa64mmfr0, .aa64mmfr1, .aa64mmfr2, .aa64mmfr3, .aa64mmfr4, .aa64pfr0, .aa64pfr1, .aa64pfr2,
  .aa64smfr0, .aa64zfr0, .aa64afr0, .aa64afr1]

def idName : IdRegister → String
  | .midr => ".midr" | .revidr => ".revidr" | .aidr => ".aidr" | .mpidr => ".mpidr"
  | .aa64dfr0 => ".aa64dfr0" | .aa64dfr1 => ".aa64dfr1" | .aa64dfr2 => ".aa64dfr2"
  | .aa64isar0 => ".aa64isar0" | .aa64isar1 => ".aa64isar1" | .aa64isar2 => ".aa64isar2" | .aa64isar3 => ".aa64isar3"
  | .aa64mmfr0 => ".aa64mmfr0" | .aa64mmfr1 => ".aa64mmfr1" | .aa64mmfr2 => ".aa64mmfr2" | .aa64mmfr3 => ".aa64mmfr3"
  | .aa64mmfr4 => ".aa64mmfr4" | .aa64pfr0 => ".aa64pfr0" | .aa64pfr1 => ".aa64pfr1" | .aa64pfr2 => ".aa64pfr2"
  | .aa64smfr0 => ".aa64smfr0" | .aa64zfr0 => ".aa64zfr0" | .aa64afr0 => ".aa64afr0" | .aa64afr1 => ".aa64afr1"

/-- Merge the known masked observations of one register; `none` if any two disagree on a shared bit. -/
def mergeBits (xs : List (RegisterBits 64)) : Option (RegisterBits 64) :=
  xs.foldl (fun acc b => acc.bind fun a =>
    if a.value &&& (a.mask &&& b.mask) == b.value &&& (a.mask &&& b.mask)
    then some ⟨a.mask ||| b.mask, (a.value &&& a.mask) ||| (b.value &&& b.mask)⟩ else none) (some ⟨0#64, 0#64⟩)

def knownBits (a : RegisterEvidence 64) : List (RegisterBits 64) :=
  a.toList.filterMap fun o => match o with | .known v _ => some v | _ => none

def hex64 (b : BitVec 64) : String := s!"0x{String.ofList (Nat.toDigits 16 b.toNat)}#64"

def tlbBanks : List TlbBank := [.instructionL1, .dataL1, .unifiedL2, .trbe, .spe]
def tlbClasses : List TlbPageClass := [.small, .medium, .large, .allSizes]
def bankName : TlbBank → String
  | .instructionL1 => ".instructionL1" | .dataL1 => ".dataL1" | .unifiedL2 => ".unifiedL2" | .trbe => ".trbe" | .spe => ".spe"
def className : TlbPageClass → String
  | .small => ".small" | .medium => ".medium" | .large => ".large" | .allSizes => ".allSizes"

def tlbMatch (name : String) (t : TlbBank → TlbPageClass → Observation TlbOrganization) : String :=
  let arms := tlbBanks.flatMap fun b => tlbClasses.filterMap fun c => match t b c with
    | .known v _ => some s!"  | {bankName b}, {className c} => some ⟨{v.entries}, {v.ways}⟩\n"
    | _ => none
  s!"def {name} : TlbBank → TlbPageClass → Option TlbOrganization\n" ++ String.join arms ++ "  | _, _ => none\n"

def bbmName : BreakBeforeMakeLevel → String
  | .level0 => ".level0" | .level1 => ".level1" | .level2 => ".level2"

def microText (name : String) (isX925 : Bool) (tlb : String) : String :=
  let m := GB10.microarchitecture isX925
  s!"def {name} : Microarchitecture where\n  tlbBank := {tlb}\n  walkCacheEntries := {obs m.walkCacheEntries toString}\n" ++
  s!"  physicalAddressBits := {obs m.physicalAddressWidth (fun b => toString b.bits)}\n" ++
  s!"  maxSveVectorBits := {obs m.maxSveVectorLength (fun b => toString b.bits)}\n" ++
  s!"  maxSmeVectorBits := {obs m.maxSmeVectorLength (fun b => toString b.bits)}\n" ++
  s!"  breakBeforeMake := {obs m.breakBeforeMake bbmName}\n"

def kindName : CacheKind → String
  | .instruction => ".instruction" | .data => ".data" | .unified => ".unified"

def cacheRows : List String :=
  (List.range 5).flatMap fun lvl => [CacheKind.instruction, .data, .unified].flatMap fun k =>
    (List.range 32).filterMap fun inst => match GB10.cache ⟨lvl, k, inst⟩ with
      | .known g _ =>
        let sh := (List.finRange 20).map fun i => toString (g.sharedBy i)
        some s!"  | ⟨{lvl}, {kindName k}, {inst}⟩ => some ⟨{g.sets}, {g.ways}, {g.lineLength.bytes}, fun i => (#v[{", ".intercalate sh}] : Vector Bool 20)[i]⟩\n"
      | _ => none

def devName : PlatformDevice → String
  | .interruptDistributor => ".interruptDistributor" | .interruptRedistributor => ".interruptRedistributor"
  | .interruptTranslationService => ".interruptTranslationService" | .serialConsole => ".serialConsole"

def mapRows : List String × Bool :=
  let rows := GB10.bootMap.toList.filterMap fun o => match o with
    | .known (.earlyRam s) _ => some (s!"  .ram ⟨{s.start.address.toNat}, {s.bytes}⟩", s.start.paspace == .PAS_NonSecure)
    | .known (.mmioBase d a) _ => some (s!"  .mmioBase {devName d} {a.address.toNat}", a.paspace == .PAS_NonSecure)
    | .known (.mmioSpan d s) _ => some (s!"  .mmioSpan {devName d} ⟨{s.start.address.toNat}, {s.bytes}⟩", s.start.paspace == .PAS_NonSecure)
    | _ => none
  (rows.map (·.1), rows.all (·.2))

def errataIds : List String := ["4193781", "3324334", "3456106"]

def errataText (name : String) (isX925 : Bool) : String :=
  let arms := errataIds.filterMap fun e => (obsBool (GB10.knownArmErratum isX925 0 ⟨"Arm", e⟩)).map fun b =>
    s!"  | ⟨\"Arm\", \"{e}\"⟩ => some {b}\n"
  s!"def {name} : Erratum → Option Bool\n" ++ String.join arms ++ "  | _ => none\n"

/-- Consistency the generator relies on (checked at generation; failures abort). -/
def checks : List (String × Bool) :=
  [("errata independent of pe", (List.finRange 20).all fun pe => errataIds.all fun e => [true, false].all fun x =>
      obsBool (GB10.knownArmErratum x pe ⟨"Arm", e⟩) == obsBool (GB10.knownArmErratum x 0 ⟨"Arm", e⟩)),
   ("boot map all NonSecure", mapRows.2),
   ("cpuNumbers = id", (List.finRange 20).all fun i => GB10.cpuNumbers[i] == i.val),
   ("id observations merge", (List.finRange 20).all fun i => idRegs.all fun r => (mergeBits (knownBits (GB10.coreId[i] r))).isSome)]

def idRowsText : String :=
  let rows := (List.finRange 20).flatMap fun i => idRegs.filterMap fun r =>
    let ks := knownBits (GB10.coreId[i] r)
    if ks.isEmpty then none else (mergeBits ks).map fun b => s!"  ({i.val}, {idName r}, ⟨{hex64 b.mask}, {hex64 b.value}⟩)"
  "def idRows : List (Nat × IdRegister × RegisterBits 64) := [\n" ++ ",\n".intercalate rows ++ "]\n"

def peIdsText : String :=
  let rows := ArmCertV1.Family.measuredGB10.pe.map fun pe => s!"  ({hex64 pe.midr}, {hex64 pe.revidr})"
  "/-- (MIDR, REVIDR) per PE, PE order (single-table shape). -/\n" ++
  "def peIds : List (BitVec 64 × BitVec 64) := [\n" ++ ",\n".intercalate rows ++ "]\n"

def body : String :=
  let x925 := (List.finRange 20).map fun i => toString GB10.x925ByPe[i]
  "/-! GENERATED (gen/GenGB10Data.lean). Values only; the generator receipt records the inputs. Do not edit by hand. -/\n" ++
  "/-- Core type per PE (true = Cortex-X925, false = Cortex-A725). -/\n" ++
  s!"def x925ByPe : Vector Bool 20 := #v[{", ".intercalate x925}]\n\n" ++
  featMatch "implementedX925" (fun f => obsBool (GB10.implemented true f)) ++ "\n" ++
  featMatch "implementedA725" (fun f => obsBool (GB10.implemented false f)) ++ "\n" ++
  "/-- Single-table shape: one decided feature table for the whole chip (the ratified profile rows, plus\nFEAT_GCS = false), keyed by the model `Feature` enum. -/\n" ++
  featMatch "decidedTable" (fun f => ArmCertV1.Deployment.GB10LinuxV2.gb10DecidedFeature (fromModel f)) ++ "\n" ++
  idRowsText ++ "\n" ++ peIdsText ++ "\n" ++
  tlbMatch "x925Tlb" GB10.x925Tlb ++ "\n" ++ tlbMatch "a725Tlb" GB10.a725Tlb ++ "\n" ++
  microText "x925Micro" true "x925Tlb" ++ "\n" ++ microText "a725Micro" false "a725Tlb" ++ "\n" ++
  errataText "x925Errata" true ++ "\n" ++ errataText "a725Errata" false ++ "\n" ++
  "def cache : CacheIndex → Option (CacheGeometry 20)\n" ++ String.join cacheRows ++ "  | _ => none\n\n" ++
  "/-- Boot physical memory map (all NonSecure PA space). -/\n" ++
  "def memoryMap : List PhysicalMapEntry := [\n" ++ ",\n".intercalate mapRows.1 ++ "]\n"

def header : String :=
  "/-\nCopyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.\n-/\n" ++
  "import IsaWitness.Chip\n\nopen ArmFull\nnamespace IsaWitness.Chip.GB10\nset_option autoImplicit false\nset_option maxRecDepth 20000\n\n"

#eval do
  for (n, ok) in checks do
    IO.println s!"check {n}: {ok}"
    unless ok do throw (IO.userError s!"generator check failed: {n}")
  IO.FS.writeFile "Data.lean" (header ++ body ++ "\nend IsaWitness.Chip.GB10\n")
  IO.println "wrote Data.lean"
