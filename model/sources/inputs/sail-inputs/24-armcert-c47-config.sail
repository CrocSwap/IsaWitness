// C47 / C43: ordinary source input BEFORE all splices.
// Arm DDI0597 ID121123 shared CheckTransactionalSystemAccess: IMPLEMENTATION DEFINED Boolean.
// This capability is chosen once by canonical model initialization, then remains stable.
register C47_IMPDEF_TRANSACTIONAL_SYSREG_ACCESS : bool = (undefined : bool)
