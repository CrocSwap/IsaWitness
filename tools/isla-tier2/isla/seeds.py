"""Register seeding defaults for single-word Isla footprint runs (EL0, AArch64, SP_EL0).

H5 fixes carried here: TPIDR_EL0 and HFGRTR_EL2 are seeded (MRS TPIDR_EL0 / FGT checks were
'unsupported' when unseeded); literal loads use the low-PC cohort PC=0x204ffc so a negative imm19
(e.g. 0x40000 -> -1 MiB) does not wrap below 0. PSTATE.SP=0 is always seeded (the 111345b
footprint-init hook is not used by this transport).
"""
LITERAL_LOW_PC = 0x204ffc
DEFAULT_PC = 0x4000

# Raw system controls (from SharedISA isla_control_program.CONTROLS; EL0 Linux-ish, MMU off fixture).
CONTROLS = {'SCR_EL3': 0x401, 'HCR_EL2': 0x80000000, 'SCTLR_EL1': 0, 'SCTLR_EL2': 0,
            'TCR_EL1': 0x580100010, 'MAIR_EL1': 0, 'VTCR_EL2': 0, 'GCSCRE0_EL1': 0,
            'OSLSR_EL1': 2, '_EDSCR': 1, 'MDCCSR_EL0': 0, 'MDSCR_EL1': 0,
            'SCR': 0, 'TTBR0_NS': 0, '_TTBR0_EL1': 0, 'VTTBR': 0, '_VTTBR_EL2': 0,
            'HFGRTR_EL2': 0,                     # H5
            '_MPAM3_EL3': 0, 'MPAM2_EL2': 0,   # MPAMEN=0 (MPAM3_EL3_read takes bit 63 from MPAM2_EL2): 7d05816 MPAMisEnabled() is not FEAT-guarded (111345b added a HaveMPAMExt guard); unseeded it forks every memory access into 7 paths
            'MDCR_EL2': 0x1f}                    # C24: HPMN=31 (=NUM_PMU_COUNTERS); HPMN=0 without FEAT_HPMN0 makes AArch64_GetNumEventCountersAccessible CONSTRAINED UNPREDICTABLE (unbounded int) and PMUCounterMask, evaluated on every MSR (register) write, fails its 64>=n assertion
WIDTHS = {'_EDSCR': 32, 'SCR': 32, '_TTBR0_EL1': 128, '_VTTBR_EL2': 128}
BOOL_CONTROLS = {'SPESampleInFlight': False, '__highest_el_aarch32': False, '__BranchTaken': False}
PLAIN_BITS = {'TPIDR_EL0': (0, 64)}             # H5
# R3b: registers the evidence run read as unseeded Isla symbols although the Lean model starts them concrete.
# NUM_BREAKPOINTS/NUM_WATCHPOINTS/__num_ctx_breakpoints: Sail initializers (= negate(1)) that Isla does not apply.
# EventRegister: no initializer; pinned to the Lean initial state (oracle default 0) as a harness profile choice.
INIT_SEEDS = {'NUM_BREAKPOINTS': '-1', 'NUM_WATCHPOINTS': '-1', '__num_ctx_breakpoints': '-1', 'EventRegister': '0b0'}


PSTATE_ZERO = {'D': 1, 'A': 1, 'I': 1, 'F': 1, 'EXLOCK': 1, 'PAN': 1, 'UAO': 1, 'TCO': 1, 'PM': 1, 'PPEND': 1, 'ZA': 1,
               'SM': 1, 'ALLINT': 1, 'SS': 1, 'IL': 1, 'Q': 1, 'GE': 4, 'SSBS': 1, 'IT': 8, 'J': 1, 'T': 1, 'E': 1, 'M': 5}


def seeds(registers=None, sp=0x8000, pc=DEFAULT_PC, nzcv=0, fpcr=0, fpsr=0, extra=None):
    """Return the ordered -R seed map. registers: dict i->value for X0..X30 (others 0)."""
    registers = registers or {}
    s = {'PSTATE.EL': '0b00', 'PSTATE.nRW': '0b0', 'PSTATE.SP': '0b0', 'PSTATE.DIT': '0b0',
         'PSTATE.BTYPE': '0b00',   # C26: seeded (was symbolic: BTI cases nondeterministic)
         '_PC': f'0x{pc:016x}', 'SP_EL0': f'0x{sp:016x}'}
    s.update({f'PSTATE.{n}': f'0b{(nzcv >> (3 - i)) & 1}' for i, n in enumerate('NZCV')})
    s.update({f'R{i}': f'0x{registers.get(i, 0):016x}' for i in range(31)})
    s.update({n + '.bits': f'0x{v:0{WIDTHS.get(n, 64) // 4}x}' for n, v in CONTROLS.items()})
    s.update({n: f'0x{v:0{w // 4}x}' for n, (v, w) in PLAIN_BITS.items()})
    s.update({n: str(v).lower() for n, v in BOOL_CONTROLS.items()})
    s.update(INIT_SEEDS)
    s.update({'_Z': '[0x0000000000000000;32]', 'FPCR.bits': f'0x{fpcr:016x}', 'FPSR.bits': f'0x{fpsr:016x}',
              'CPACR_EL1.bits': '0x0000000000300000', 'CPTR_EL2.bits': '0x0000000000000000',
              'CPTR_EL3.bits': '0x0000000000000000'})
    s.update({n + '.bits': '0x0000000000000000' for n in ('SMCR_EL1', 'SMCR_EL2', 'SMCR_EL3', 'ZCR_EL1', 'ZCR_EL2', 'ZCR_EL3')})
    # C26: every other PSTATE field seeded 0 (was symbolic: SPSR_ELx on exception entry came out non-unique; Lean's default is 0)
    s.update({f'PSTATE.{f}': '0b' + '0' * w for f, w in PSTATE_ZERO.items()})
    s.update(extra or {})
    return s
