//! The producer's search settings: how far each decider of the ladder looks before it gives up. They change
//! which machines get a certificate and which stay UNKNOWN, never whether a certificate is valid, and none may
//! pass the contract's limits (`limits.rs`). The command line sets them with `--cps`, `--rwl`, `--far`,
//! `--cpsh` and `--tc-records`, and `off` switches a decider off. `--order` sets the order in which the ladder
//! tries the four deciders.

use crate::limits::{
    CPSH_MAX_C, CPSH_MAX_H, CPSH_MAX_N, CPS_MAX_C, CPS_MAX_N, FAR_MAX_N, RWL_MAX_B, RWL_MAX_C,
    RWL_MAX_T,
};

/// The translated-cycler records kept per side unless `--tc-records` says otherwise. The census and the
/// estimates use it too.
pub const STANDARD_TC_RECORDS: usize = 4096;
/// The most (n, H) that `--cpsh` may list. Each try is a closure of up to `limit` members per machine.
pub const CPSH_MAX_TRIES: usize = 8;

/// n-gram CPS tries n from 1 to `max_n`, each closure with at most `limit` members.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CpsSettings {
    pub max_n: usize,
    pub limit: usize,
}

/// RWL tries b from 1 to `max_b` and, for each, T from 2 to `max_t`, first with C capped at `first_limit`
/// members and then at `limit`, every closure with at most `run_budget` runs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RwlSettings {
    pub max_b: usize,
    pub max_t: usize,
    pub first_limit: usize,
    pub limit: usize,
    pub run_budget: usize,
}

/// FAR tries n from 1 to `max_n` and spends at most `budget` search nodes on one machine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FarSettings {
    pub max_n: usize,
    pub budget: u64,
}

/// History n-gram CPS tries each (n, H) of `tries` in order, each closure with at most `limit` members.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CpshSettings {
    pub tries: Vec<(usize, usize)>,
    pub limit: usize,
}

/// One of the deciders tried after rung 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeciderKind {
    Cps,
    Rwl,
    Far,
    Cpsh,
}

impl DeciderKind {
    /// Its flag's name, `cps`, `rwl`, `far` or `cpsh`.
    pub fn name(self) -> &'static str {
        match self {
            DeciderKind::Cps => "cps",
            DeciderKind::Rwl => "rwl",
            DeciderKind::Far => "far",
            DeciderKind::Cpsh => "cpsh",
        }
    }
}

/// The order of producers up to 0.6.0, and of this one without `--order`.
pub const LEGACY_ORDER: [DeciderKind; 4] = [
    DeciderKind::Cps,
    DeciderKind::Rwl,
    DeciderKind::Far,
    DeciderKind::Cpsh,
];

/// The settings of every decider after rung 0, None for one switched off, the translated-cycler records
/// kept per side on every rung, and the order in which the deciders are tried. A decider switched off keeps
/// its place in the order and is skipped. The order changes which certificate a machine gets, never whether
/// it gets one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Deciders {
    pub cps: Option<CpsSettings>,
    pub rwl: Option<RwlSettings>,
    pub far: Option<FarSettings>,
    pub cpsh: Option<CpshSettings>,
    pub tc_records: usize,
    pub order: [DeciderKind; 4],
}

impl CpsSettings {
    /// `5/20000`.
    pub fn standard() -> CpsSettings {
        CpsSettings {
            max_n: CPS_MAX_N,
            limit: CPS_MAX_C,
        }
    }
}

impl RwlSettings {
    /// `6/3/300/3000/100000`.
    pub fn standard() -> RwlSettings {
        RwlSettings {
            max_b: RWL_MAX_B,
            max_t: RWL_MAX_T,
            first_limit: 300,
            limit: 3_000,
            run_budget: 100_000,
        }
    }
}

impl FarSettings {
    /// `10/1000000`.
    pub fn standard() -> FarSettings {
        FarSettings {
            max_n: FAR_MAX_N,
            budget: 1_000_000,
        }
    }
}

impl CpshSettings {
    /// `3:6,3:12,5:12/20000`.
    pub fn standard() -> CpshSettings {
        CpshSettings {
            tries: vec![(3, 6), (3, 12), (5, 12)],
            limit: CPSH_MAX_C,
        }
    }
}

/// A whole number, the reason when it is not one (the value is not `shape`) or is too large for a u64.
fn whole(p: &str, shape: &str) -> Result<u64, String> {
    if p.is_empty() || !p.bytes().all(|c| c.is_ascii_digit()) {
        return Err(format!("is not {shape} or off"));
    }
    p.parse().map_err(|_| format!("{p} is too large"))
}

/// The numbers of a flag's value, split at `/`, exactly `count` of them, each a whole number.
fn numbers(value: &str, count: usize, shape: &str) -> Result<Vec<u64>, String> {
    let parts: Vec<&str> = value.split('/').collect();
    if parts.len() != count {
        return Err(format!("is not {shape} or off"));
    }
    parts.iter().map(|p| whole(p, shape)).collect()
}

/// Ok when `v` is from `lo` to `hi`, else the reason naming `what`.
fn within(what: &str, v: u64, lo: u64, hi: u64) -> Result<(), String> {
    if (lo..=hi).contains(&v) {
        Ok(())
    } else {
        Err(format!("{what} must be from {lo} to {hi}"))
    }
}

/// Ok when `v` is at least 1, else the reason naming `what`.
fn at_least_1(what: &str, v: u64) -> Result<(), String> {
    if v >= 1 {
        Ok(())
    } else {
        Err(format!("{what} must be at least 1"))
    }
}

fn parse_cps(value: &str) -> Result<CpsSettings, String> {
    let v = numbers(value, 2, "N/C")?;
    within("N", v[0], 1, CPS_MAX_N as u64)?;
    within("C", v[1], 1, CPS_MAX_C as u64)?;
    Ok(CpsSettings {
        max_n: v[0] as usize,
        limit: v[1] as usize,
    })
}

fn parse_rwl(value: &str) -> Result<RwlSettings, String> {
    let v = numbers(value, 5, "B/T/FIRST/C/RUNS")?;
    within("B", v[0], 1, RWL_MAX_B as u64)?;
    // The producer tries T from 2 (rwl.rs), so a largest T of 1 would search nothing.
    within("T", v[1], 2, RWL_MAX_T as u64)?;
    within("C", v[3], 1, RWL_MAX_C as u64)?;
    within("FIRST", v[2], 1, v[3])?;
    at_least_1("RUNS", v[4])?;
    Ok(RwlSettings {
        max_b: v[0] as usize,
        max_t: v[1] as usize,
        first_limit: v[2] as usize,
        limit: v[3] as usize,
        run_budget: v[4] as usize,
    })
}

fn parse_far(value: &str) -> Result<FarSettings, String> {
    let v = numbers(value, 2, "N/BUDGET")?;
    within("N", v[0], 1, FAR_MAX_N as u64)?;
    at_least_1("BUDGET", v[1])?;
    Ok(FarSettings {
        max_n: v[0] as usize,
        budget: v[1],
    })
}

fn parse_cpsh(value: &str) -> Result<CpshSettings, String> {
    let shape = "n:H,n:H,.../C";
    let malformed = || format!("is not {shape} or off");
    let (list, c) = value.split_once('/').ok_or_else(malformed)?;
    let mut tries = Vec::new();
    for t in list.split(',') {
        let (n, h) = t.split_once(':').ok_or_else(malformed)?;
        tries.push((whole(n, shape)?, whole(h, shape)?));
    }
    let c = whole(c, shape)?;
    for &(n, h) in &tries {
        within("n", n, 1, CPSH_MAX_N as u64)?;
        within("H", h, 1, CPSH_MAX_H as u64)?;
    }
    within("C", c, 1, CPSH_MAX_C as u64)?;
    if tries.len() > CPSH_MAX_TRIES {
        return Err(format!("at most {CPSH_MAX_TRIES} tries"));
    }
    Ok(CpshSettings {
        tries: tries
            .into_iter()
            .map(|(n, h)| (n as usize, h as usize))
            .collect(),
        limit: c as usize,
    })
}

/// The order of `--order`'s value: the four names of `LEGACY_ORDER`, each once, separated by commas.
fn parse_order(value: &str) -> Result<[DeciderKind; 4], String> {
    let refused = || "is not cps, rwl, far and cpsh, each once, in some order".to_string();
    let parts: Vec<&str> = value.split(',').collect();
    let mut order = LEGACY_ORDER;
    if parts.len() != order.len() {
        return Err(refused());
    }
    for (slot, part) in order.iter_mut().zip(&parts) {
        *slot = *LEGACY_ORDER
            .iter()
            .find(|k| k.name() == *part)
            .ok_or_else(refused)?;
    }
    if LEGACY_ORDER.iter().all(|k| order.contains(k)) {
        Ok(order)
    } else {
        Err(refused())
    }
}

/// A decider's setting from its flag's value, None for `off`.
fn or_off<T>(value: &str, parse: fn(&str) -> Result<T, String>) -> Result<Option<T>, String> {
    if value == "off" {
        Ok(None)
    } else {
        parse(value).map(Some)
    }
}

impl Deciders {
    /// `--cps 5/20000 --rwl 6/3/300/3000/100000 --far 10/1000000 --cpsh 3:6,3:12,5:12/20000
    /// --tc-records 4096 --order cps,rwl,far,cpsh`.
    pub fn standard() -> Deciders {
        Deciders {
            cps: Some(CpsSettings::standard()),
            rwl: Some(RwlSettings::standard()),
            far: Some(FarSettings::standard()),
            cpsh: Some(CpshSettings::standard()),
            tc_records: STANDARD_TC_RECORDS,
            order: LEGACY_ORDER,
        }
    }

    /// Sets what `--{flag} {value}` sets: `flag` is `cps`, `rwl`, `far`, `cpsh`, `tc-records` or `order`. Errs,
    /// naming the flag and changing nothing, on another flag, on a malformed value and on a value past the
    /// contract's limits.
    pub fn set(&mut self, flag: &str, value: &str) -> Result<(), String> {
        let refused = |why: String| format!("--{flag} {value}: {why}");
        match flag {
            "cps" => self.cps = or_off(value, parse_cps).map_err(refused)?,
            "rwl" => self.rwl = or_off(value, parse_rwl).map_err(refused)?,
            "far" => self.far = or_off(value, parse_far).map_err(refused)?,
            "cpsh" => self.cpsh = or_off(value, parse_cpsh).map_err(refused)?,
            "order" => self.order = parse_order(value).map_err(refused)?,
            "tc-records" => {
                let v = numbers(value, 1, "N")
                    .map_err(|_| refused("is not a whole number".to_string()))?;
                at_least_1("N", v[0]).map_err(refused)?;
                self.tc_records = v[0] as usize;
            }
            _ => return Err(format!("--{flag} is not a decider setting")),
        }
        Ok(())
    }

    /// The order as `--order` writes it, such as `cps,rwl,far,cpsh`.
    pub fn order_names(&self) -> String {
        self.order.map(DeciderKind::name).join(",")
    }

    /// The value of `--{flag}` that gives these settings, `off` for a decider switched off. Panics on a flag
    /// that `set` does not take.
    pub fn flag(&self, flag: &str) -> String {
        let off = || "off".to_string();
        match flag {
            "cps" => self
                .cps
                .as_ref()
                .map_or_else(off, |s| format!("{}/{}", s.max_n, s.limit)),
            "rwl" => self.rwl.as_ref().map_or_else(off, |s| {
                format!(
                    "{}/{}/{}/{}/{}",
                    s.max_b, s.max_t, s.first_limit, s.limit, s.run_budget
                )
            }),
            "far" => self
                .far
                .as_ref()
                .map_or_else(off, |s| format!("{}/{}", s.max_n, s.budget)),
            "cpsh" => self.cpsh.as_ref().map_or_else(off, |s| {
                let tries: Vec<String> = s.tries.iter().map(|(n, h)| format!("{n}:{h}")).collect();
                format!("{}/{}", tries.join(","), s.limit)
            }),
            "tc-records" => self.tc_records.to_string(),
            "order" => self.order_names(),
            _ => panic!("--{flag} is not a decider setting"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const STANDARD: [(&str, &str); 6] = [
        ("cps", "5/20000"),
        ("rwl", "6/3/300/3000/100000"),
        ("far", "10/1000000"),
        ("cpsh", "3:6,3:12,5:12/20000"),
        ("tc-records", "4096"),
        ("order", "cps,rwl,far,cpsh"),
    ];

    #[test]
    fn standard_round_trips() {
        let standard = Deciders::standard();
        let mut set = Deciders {
            cps: None,
            rwl: None,
            far: None,
            cpsh: None,
            tc_records: 1,
            order: [DeciderKind::Far; 4],
        };
        for (flag, value) in STANDARD {
            assert_eq!(standard.flag(flag), value, "{flag}");
            set.set(flag, value).unwrap();
        }
        assert_eq!(set, standard);
    }

    #[test]
    fn off_switches_off() {
        let mut d = Deciders::standard();
        d.set("far", "off").unwrap();
        assert_eq!(d.far, None);
        assert_eq!(d.flag("far"), "off");
        assert_eq!(
            (d.cps, d.rwl),
            (Some(CpsSettings::standard()), Some(RwlSettings::standard()))
        );
        for flag in ["cps", "rwl", "cpsh"] {
            let mut d = Deciders::standard();
            d.set(flag, "off").unwrap();
            assert_eq!(d.flag(flag), "off", "{flag}");
        }
        let e = Deciders::standard().set("tc-records", "off").unwrap_err();
        assert_eq!(e, "--tc-records off: is not a whole number");
    }

    #[test]
    fn limits_are_enforced() {
        for (flag, value, why) in [
            ("cps", "6/20000", "N must be from 1 to 5"),
            ("cps", "5/20001", "C must be from 1 to 20000"),
            ("cps", "0/1", "N must be from 1 to 5"),
            ("rwl", "7/3/300/3000/100000", "B must be from 1 to 6"),
            ("rwl", "6/4/300/3000/100000", "T must be from 2 to 3"),
            ("rwl", "6/1/300/3000/100000", "T must be from 2 to 3"),
            ("rwl", "6/3/300/20001/100000", "C must be from 1 to 20000"),
            (
                "rwl",
                "6/3/3001/3000/100000",
                "FIRST must be from 1 to 3000",
            ),
            ("far", "11/1000000", "N must be from 1 to 10"),
            ("far", "10/0", "BUDGET must be at least 1"),
            ("tc-records", "0", "N must be at least 1"),
            ("cps", "5", "is not N/C or off"),
            ("cps", "x/1", "is not N/C or off"),
            ("cpsh", "/20000", "is not n:H,n:H,.../C or off"),
            ("cpsh", "3:6,/20000", "is not n:H,n:H,.../C or off"),
            ("cpsh", "3:6", "is not n:H,n:H,.../C or off"),
            ("cpsh", "3-6/20000", "is not n:H,n:H,.../C or off"),
            ("cpsh", "3:6:1/20000", "is not n:H,n:H,.../C or off"),
            ("cpsh", "0:6/20000", "n must be from 1 to 5"),
            ("cpsh", "6:6/20000", "n must be from 1 to 5"),
            ("cpsh", "3:0/20000", "H must be from 1 to 12"),
            ("cpsh", "3:13/20000", "H must be from 1 to 12"),
            ("cpsh", "3:6/0", "C must be from 1 to 20000"),
            ("cpsh", "3:6/20001", "C must be from 1 to 20000"),
            (
                "cpsh",
                "1:1,1:2,1:3,1:4,1:5,1:6,1:7,1:8,1:9/100",
                "at most 8 tries",
            ),
        ] {
            let mut d = Deciders::standard();
            let e = d.set(flag, value).unwrap_err();
            assert_eq!(e, format!("--{flag} {value}: {why}"));
            assert_eq!(
                d,
                Deciders::standard(),
                "{flag} {value} changed the settings"
            );
        }
        let e = Deciders::standard().set("depth", "5").unwrap_err();
        assert_eq!(e, "--depth is not a decider setting");
    }

    #[test]
    fn order_flag_parses() {
        use DeciderKind::*;
        let mut d = Deciders::standard();
        assert_eq!(d.order, LEGACY_ORDER);
        assert_eq!(LEGACY_ORDER, [Cps, Rwl, Far, Cpsh]);
        assert_eq!(d.flag("order"), "cps,rwl,far,cpsh");
        d.set("order", "cps,cpsh,rwl,far").unwrap();
        assert_eq!(d.order, [Cps, Cpsh, Rwl, Far]);
        assert_eq!(d.flag("order"), "cps,cpsh,rwl,far");
        // Only the order changed.
        assert_eq!(
            Deciders {
                order: LEGACY_ORDER,
                ..d
            },
            Deciders::standard()
        );
        assert_eq!(
            [Cps, Rwl, Far, Cpsh].map(DeciderKind::name),
            ["cps", "rwl", "far", "cpsh"]
        );
    }

    #[test]
    fn order_flag_refuses_bad_lists() {
        for bad in [
            "cps,cpsh,rwl",
            "cps,cps,rwl,far",
            "cps,cpsh,rwl,fra",
            "CPS,cpsh,rwl,far",
            "",
            "cps,cpsh,rwl,far,",
            "cps,cpsh,rwl,far,far",
            "cps, cpsh,rwl,far",
        ] {
            let mut d = Deciders::standard();
            d.set("order", "far,cpsh,rwl,cps").unwrap();
            let before = d.clone();
            let e = d.set("order", bad).unwrap_err();
            assert!(e.contains("--order"), "{bad:?}: {e}");
            assert_eq!(d, before, "{bad:?} changed the settings");
        }
        let e = Deciders::standard()
            .set("order", "cps,cps,rwl,far")
            .unwrap_err();
        assert_eq!(
            e,
            "--order cps,cps,rwl,far: is not cps, rwl, far and cpsh, each once, in some order"
        );
    }

    #[test]
    fn cpsh_tries_keep_their_order() {
        let mut d = Deciders::standard();
        let eight = "5:12,1:1,2:2,3:3,4:4,5:5,1:12,5:1/7";
        d.set("cpsh", eight).unwrap();
        let s = d.cpsh.as_ref().unwrap();
        assert_eq!(s.tries[..2], [(5, 12), (1, 1)]);
        assert_eq!((s.tries.len(), s.limit), (8, 7));
        assert_eq!(d.flag("cpsh"), eight);
        assert_eq!(
            CpshSettings::standard(),
            CpshSettings {
                tries: vec![(3, 6), (3, 12), (5, 12)],
                limit: 20_000,
            }
        );
    }
}
