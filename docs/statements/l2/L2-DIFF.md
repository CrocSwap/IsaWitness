# L2 re-sign package (D601/D604): signed GB10 L2 statements → generic over `ChipProfile`, over S3 V2

Token diff, comments dropped, whitespace ignored. `-` = signed text only, `+` = new text only.

## `GB10ChipPart` → `CycleChipPart`: 1 change(s)
```diff
- …structure [GB10ChipPart]
+ …structure [CycleChipPart]
```

## `gb10_chipPart_full` → `chipPart_full_stmt`: 5 change(s)
```diff
- … [theorem gb10_chipPart_full]
+ … [def chipPart_full_stmt : Prop : = ∀ ( chip : ChipProfile ) , CycleChipValidFull chip → ∀]
- …s : State ) [( m :]
+ …s : State ) [,]
- …( m : MatchesChipFull [gb10]
+ …( m : MatchesChipFull [chip]
- …: MatchesChipFull gb10 s.regs [) :]
+ …: MatchesChipFull gb10 s.regs [→]
- …. FEAT_TME = false [: = …]
```

## `gb10_chipPart` → `chipPart_stmt`: 5 change(s)
```diff
- … [theorem gb10_chipPart]
+ … [def chipPart_stmt : Prop : = ∀ ( chip : ChipProfile ) , CycleChipValid chip → ∀]
- …s : State ) [( m :]
+ …s : State ) [,]
- …( m : MatchesChipCensus [gb10]
+ …( m : MatchesChipCensus [chip]
- …: MatchesChipCensus gb10 s.regs [) : GB10ChipPart]
+ …: MatchesChipCensus gb10 s.regs [→ CycleChipPart]
- …) : GB10ChipPart s [: = …]
```

## `gb10_cfg` → `cfg_stmt`: 9 change(s)
```diff
- … [theorem gb10_cfg]
+ … [def cfg_stmt : Prop : = ∀ ( chip : ChipProfile ) , CycleChipValid chip → ∀]
- …s : State ) [( m :]
+ …s : State ) [,]
- …( m : MatchesChipCensus [gb10]
+ …( m : MatchesChipCensus [chip]
- …: MatchesChipCensus gb10 s.regs [) ( software :]
+ …: MatchesChipCensus gb10 s.regs [→]
- …software : KernelMaintainedCfg s.regs [) ( emu :]
+ …software : KernelMaintainedCfg s.regs [→]
- …emu : ModelEmulatorOff s [) ( el0 :]
+ …emu : ModelEmulatorOff s [→]
- …: s.regs.PSTATE.EL = 0#2 [) ( aarch64 :]
+ …: s.regs.PSTATE.EL = 0#2 [→]
- …: s.regs.PSTATE.nRW = 0#1 [) :]
+ …: s.regs.PSTATE.nRW = 0#1 [→]
- …) : Cfg s [: = …]
```

## `gb10_userReadyCycle` → `userReadyCycle_stmt`: 10 change(s)
```diff
- … [theorem gb10_userReadyCycle]
+ … [def userReadyCycle_stmt : Prop : = ∀ ( chip : ChipProfile ) , CycleChipValid chip → ∀]
- …s : State ) [( m :]
+ …s : State ) [,]
- …( m : MatchesChipCensus [gb10]
+ …( m : MatchesChipCensus [chip]
- …: MatchesChipCensus gb10 s.regs [) ( software :]
+ …: MatchesChipCensus gb10 s.regs [→]
- …software : KernelMaintainedCfg s.regs [) ( emu :]
+ …software : KernelMaintainedCfg s.regs [→]
- …emu : ModelEmulatorOff s [) ( el0 :]
+ …emu : ModelEmulatorOff s [→]
- …: s.regs.PSTATE.EL = 0#2 [) ( aarch64 :]
+ …: s.regs.PSTATE.EL = 0#2 [→]
- …: s.regs.PSTATE.nRW = 0#1 [) ( seeClean :]
+ …: s.regs.PSTATE.nRW = 0#1 [→]
- …Register.SEE.get s.regs < 0 [) :]
+ …Register.SEE.get s.regs < 0 [→]
- …) : UserReadyCycle s [: = …]
+ …) : UserReadyCycle s [end]
```

## `gb10_cycle` → `cycle_stmt`: 13 change(s)
```diff
- … [theorem gb10_cycle]
+ … [def cycle_stmt ( canon : InventoryWitnesses ) ( S : ∀ { α : Type } , State → Call α → Prop ) : Prop : = ∀ ( chip : ChipProfile ) , CycleChipValid chip → ∀]
- …acc : AccessDescriptor ) [(]
+ …acc : AccessDescriptor ) [, MatchesChipCensus]
- …AccessDescriptor ) ( chip [: MatchesChipCensus gb10]
- …: MatchesChipCensus gb10 s.regs [) ( software :]
+ …: MatchesChipCensus gb10 s.regs [→]
- …software : KernelMaintainedCfg s.regs [) ( tlb :]
+ …software : KernelMaintainedCfg s.regs [→]
- …tlb : ModelTlbDisabled s [) ( emu :]
+ …tlb : ModelTlbDisabled s [→]
- …emu : ModelEmulatorOff s [) ( el0 :]
+ …emu : ModelEmulatorOff s [→]
- …: s.regs.PSTATE.EL = 0#2 [) ( aarch64 :]
+ …: s.regs.PSTATE.EL = 0#2 [→]
- …: s.regs.PSTATE.nRW = 0#1 [) ( seeClean :]
+ …: s.regs.PSTATE.nRW = 0#1 [→]
- …Register.SEE.get s.regs < 0 [) ( noStep : s.regs.PSTATE.SS = 0#1 ) ( hrun : S3RunHyps]
+ …Register.SEE.get s.regs < 0 [→ S3RunHypsV2 canon inv]
+ …S3RunHyps s c acc [→ CfgScope s → WitnessedRetry]
- …s c acc inv [) : S3Conclusion]
+ …s c acc inv [s c acc → S3RunScope real S inv s → S3ConclusionV2]
- …inv s c acc [: = …]
```

## `gb10_cycle_satisfiable` → `cycle_satisfiable_stmt`: 7 change(s)
```diff
- … [theorem gb10_cycle_satisfiable]
+ … [def cycle_satisfiable_stmt ( canon]
+ …theorem gb10_cycle_satisfiable : [InventoryWitnesses ) ( S : ∀ { α : Type } , State → Call α → Prop ) : Prop : = ∀ ( chip : ChipProfile ) ( ch : SatChoices ) , SatValid chip ch →]
- …AccessDescriptor ) , MatchesChipCensus [gb10]
+ …AccessDescriptor ) , MatchesChipCensus [chip]
+ …s.regs.PSTATE.SS = 0#1 ∧ [CfgScope s ∧]
- …inv : InventoryWitnesses , [S3RunHypsBase]
+ …inv : InventoryWitnesses , [( ∀ f w , inv f = some w → canon f = some w ) → S3RunHypsV2 canon inv]
+ …S3RunHypsBase s c acc [∧ ∀ ( real : Type ) [ SailReal real ] [ SailReal.Laws real ] , S3RunScope real S]
- …s c acc inv [: = …]
+ …s c acc inv [s]
```

## `gb10_cycle_satisfiable_mapped` → `cycle_satisfiable_mapped_stmt`: 7 change(s)
```diff
- … [theorem gb10_cycle_satisfiable_mapped]
+ … [def cycle_satisfiable_mapped_stmt ( canon]
+ …theorem gb10_cycle_satisfiable_mapped : [InventoryWitnesses ) ( S : ∀ { α : Type } , State → Call α → Prop ) : Prop : = ∀ ( chip : ChipProfile ) ( ch : SatChoices ) , SatValid chip ch →]
- …InventoryWitnesses ) , MatchesChipCensus [gb10]
+ …InventoryWitnesses ) , MatchesChipCensus [chip]
- …s.regs.PSTATE.SS = 0#1 ∧ [S3RunHyps]
+ …s.regs.PSTATE.SS = 0#1 ∧ [S3RunHypsV2 canon inv]
+ …S3RunHyps s c acc [∧ CfgScope s ∧ WitnessedRetry]
+ …s c acc inv [s c acc ∧ ( ∀ ( real : Type ) [ SailReal real ] [ SailReal.Laws real ] , S3RunScope real S inv s )]
- …pa ) ≠ none [: = …]
```

## `KeptCondition` → `KeptCondition`: IDENTICAL (tokens)

## `keptConditions` → `keptConditions`: IDENTICAL (tokens)

## `KeptCondition.Holds` → `KeptCondition.Holds`: IDENTICAL (tokens)

## `gb10_negativeControl` → `negativeControl_stmt`: 9 change(s)
```diff
- … [theorem gb10_negativeControl]
+ … [def negativeControl_stmt ( canon : InventoryWitnesses ) ( S : ∀ { α : Type } , State → Call α → Prop ) : Prop : = ∀ ( chip : ChipProfile ) ( ch : SatChoices ) , SatValid chip ch → ∀]
- …k : KeptCondition ) [( hk :]
+ …k : KeptCondition ) [,]
- …: k ∈ keptConditions [) :]
+ …: k ∈ keptConditions [→]
- …InventoryWitnesses ) , MatchesChipCensus [gb10]
+ …InventoryWitnesses ) , MatchesChipCensus [chip]
- …s.regs.PSTATE.SS = 0#1 ∧ [S3RunHyps]
+ …s.regs.PSTATE.SS = 0#1 ∧ [S3RunHypsV2 canon inv]
+ …S3RunHyps s c acc [∧ CfgScope s ∧ WitnessedRetry]
+ …s c acc inv [s c acc ∧ S3RunScope real S inv s]
- …acc inv ∧ ¬ [S3Conclusion]
+ …acc inv ∧ ¬ [S3ConclusionV2]
- …inv s c acc [: = …]
+ …inv s c acc [end]
```

## `S3RunHypsBase` + `S3RunHyps` (signed, V1) → `S3RunHypsV2`: by field
Signed fields 15, V2 fields 24. Same name and same text (whitespace ignored): 10.
- removed: `htr`, `hwordWitnessed`, `hwordClassified`
- added: `tr`, `witnessed`, `classified`, `noStep`, `invCanon`, `ls64Dep`, `noImpDefSys`, `esbCfg`, `noMteStoreOnly`, `pmuUserOff`, `mte4PAuth2`, `el3SysTrapRes0`
- same name, different text: `hacc`, `hnoReset`

## NEW items (not in the signed text), whole

```lean
structure CycleChipValidFull (chip : ChipProfile) : Prop where
  aa64el0 : chip.commonFeature .FEAT_AA64EL0 = some true
  aa32el1 : chip.commonFeature .FEAT_AA32EL1 = some false
  aa32el2 : chip.commonFeature .FEAT_AA32EL2 = some false
  aa32el3 : chip.commonFeature .FEAT_AA32EL3 = some false
  noTme : chip.commonFeature .FEAT_TME = some false
  noRme : chip.commonFeature .FEAT_RME = some false
  noBrbe : chip.commonFeature .FEAT_BRBE = some false
  noD128 : chip.commonFeature .FEAT_D128 = some false
  noMte4 : chip.commonFeature .FEAT_MTE4 = some false
  vectorLengths : ∀ i, (chip.core i).vectorLengthsReady
```

```lean
structure CycleChipValid (chip : ChipProfile) : Prop extends CycleChipValidFull chip where
  noDebug89 : chip.commonFeature .FEAT_Debugv8p9 = some false
  paBits : ∀ i, ((chip.core i).microarchitecture.physicalAddressBits.map
    (fun w => decide ((w : Int) ∈ ([32, 36, 40, 42, 44, 48, 52, 56] : List Int)))) = some true
  pmu : ∀ i, ((chip.core i).microarchitecture.pmuEventCounterCounts.map
    (fun cs => decide (∀ n ∈ cs, n ≤ 31))) = some true
  zeroBlock : ∀ i, ((chip.core i).zeroBlockLogWords.map
    (fun bs => decide (4 * 2 ^ bs.toNat ≤ MAX_ZERO_BLOCK_SIZE ∧ TAG_GRANULE ≤ 4 * 2 ^ bs.toNat))) =
        some true
  debug : ∀ i, ((chip.core i).microarchitecture.debugResources.map
    (fun d => decide (2 ≤ d.breakpoints ∧ d.breakpoints ≤ 16 ∧ 2 ≤ d.watchpoints ∧ d.watchpoints ≤
        16 ∧
      1 ≤ d.contextAwareBreakpoints ∧ d.contextAwareBreakpoints ≤ d.breakpoints ∧
      d.contextAwareBreakpoints ≤ 2))) = some true
```

```lean
structure SatChoices where
  witnessPe : Nat
  pmuCounterCount : Nat
  tcrUnmeasured : BitVec 64
  sctlrUnmeasured : BitVec 64
  scrUnmeasured : BitVec 64
  inactiveControlWord : BitVec 64
  edscrWord : BitVec 32
  cptrWord : BitVec 64
  idUnmeasured : BitVec 64
  unmeasuredFeature : Bool
```

```lean
structure SatValid (chip : ChipProfile) (ch : SatChoices) : Prop where
  valid : CycleChipValid chip
  pe : ch.witnessPe < chip.peCount
  pmu : ∀ h : ch.witnessPe < chip.peCount,
    ((chip.core ⟨ch.witnessPe, h⟩).microarchitecture.pmuEventCounterCounts.map (ch.pmuCounterCount ∈
        ·)) = some true
  edscr : ch.edscrWord = 1#32 ∨ ch.edscrWord = 2#32
```
