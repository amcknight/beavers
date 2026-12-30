//! The contract's limits (CHECKING.md section 6 and section 9), in one place. A certificate past one of them is
//! invalid whatever it says, and no setting of the producer may pass one. CHECKING.md's limits table in section 6
//! names these constants with their values, and tests/bbi9 checks that the two agree.

/// The largest cap. The checker refuses steps above it (CHECKING.md section 9, steps 1 and 3).
pub const MAX_CAP: u64 = 10_000_000;
/// The bound on a NONHALT_CPS certificate's n.
pub const CPS_MAX_N: usize = 5;
/// The bound on a NONHALT_CPS certificate's c.
pub const CPS_MAX_C: usize = 20_000;
/// The bound on a NONHALT_RWL certificate's b.
pub const RWL_MAX_B: usize = 6;
/// The bound on a NONHALT_RWL certificate's T.
pub const RWL_MAX_T: usize = 3;
/// The bound on a NONHALT_RWL certificate's c.
pub const RWL_MAX_C: usize = 20_000;
/// A block run that has not left its block after this many steps fails.
pub const RWL_BLOCK_STEPS: usize = 1_000;
/// The bound on a NONHALT_FAR certificate's n.
pub const FAR_MAX_N: usize = 10;
/// The bound on a NONHALT_FAR certificate's e, k·(n·m + 1)² with n, m and k at 10.
pub const FAR_MAX_E: usize = 102_010;
/// The bound on a NONHALT_CPSH certificate's n.
pub const CPSH_MAX_N: usize = 5;
/// The bound on a NONHALT_CPSH certificate's H, the longest history a symbol of the history machine keeps.
pub const CPSH_MAX_H: usize = 12;
/// The bound on a NONHALT_CPSH certificate's c.
pub const CPSH_MAX_C: usize = 20_000;
