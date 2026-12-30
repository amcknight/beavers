//! FAR's limits (`bbi9/CHECKING.md` section 6). A certificate past one of them is invalid whatever it says.

/// The bound on a NONHALT_FAR certificate's n.
pub const FAR_MAX_N: usize = 10;
/// The bound on a NONHALT_FAR certificate's e, k·(n·m + 1)² with n, m and k at 10.
pub const FAR_MAX_E: usize = 102_010;
