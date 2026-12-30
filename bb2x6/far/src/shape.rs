//! Shape, machine text, the corridor rule and the census caps (CHECKING.md sections 2, 4 and 8).

use crate::machine::{Machine, Transition, HALT, STATE_LETTERS, UNDEFINED};

/// States and symbols of every producer machine: `Machine::empty(BOX, BOX)` plus cells.
pub const BOX: u8 = 10;

/// The shape (s, k): owned states, and 1 plus the largest written symbol (1 when there are none).
pub fn shape(m: &Machine) -> (u32, u32) {
    (m.states_used(), m.max_symbol_seen() as u32 + 1)
}

/// The CHECKING.md section 2 text: s rows of k cells joined by `_`, the empty string for the empty machine.
/// A target keeps its own letter even when it owns no row. Panics unless the owned states are 0 to s - 1,
/// which holds for every machine in the tree.
pub fn text(m: &Machine) -> String {
    let (s, k) = shape(m);
    let mut out = String::with_capacity(s as usize * (3 * k as usize + 1));
    push_text(m, m.owning_states(), k, &mut out);
    out
}

/// Appends `text(m)` to `out`, given `m`'s owning-state mask `owned` and k, so that it scans no more than
/// the cells it prints. Panics unless `owned` is the states 0 to s - 1.
pub fn push_text(m: &Machine, owned: u32, k: u32, out: &mut String) {
    let s = owned.count_ones();
    assert_eq!(owned, (1u32 << s) - 1, "owned states are not 0 to s - 1");
    for q in 0..s as u8 {
        if q > 0 {
            out.push('_');
        }
        for r in 0..k as u8 {
            match m.cell(q, r) {
                None => out.push_str(UNDEFINED),
                Some(t) => {
                    out.push((b'0' + t.write) as char);
                    out.push(if t.right { 'R' } else { 'L' });
                    out.push(if t.next == HALT {
                        'Z'
                    } else {
                        STATE_LETTERS[t.next as usize] as char
                    });
                }
            }
        }
    }
}

/// Parses a CHECKING.md text into a `BOX`×`BOX` machine. Every target letter keeps its index, owned or not
/// (unlike `Machine::parse`, which maps an unowned letter to HALT). Panics on malformed text.
pub fn boxed(text: &str) -> Machine {
    let mut m = Machine::empty(BOX, BOX);
    if text.is_empty() {
        return m;
    }
    let rows: Vec<&str> = text.split('_').collect();
    assert!(rows.len() <= BOX as usize, "too many rows in {text:?}");
    let width = rows[0].len();
    assert!(
        width > 0 && width % 3 == 0 && width / 3 <= BOX as usize,
        "bad row width in {text:?}"
    );
    for (q, row) in rows.iter().enumerate() {
        assert_eq!(row.len(), width, "rows differ in width in {text:?}");
        for (r, cell) in row.as_bytes().chunks_exact(3).enumerate() {
            if cell == UNDEFINED.as_bytes() {
                continue;
            }
            let (w, d, t) = (cell[0], cell[1], cell[2]);
            assert!(
                w.is_ascii_digit() && (d == b'L' || d == b'R') && (b'A'..b'A' + BOX).contains(&t),
                "bad cell in {text:?}"
            );
            let instruction = Transition {
                write: w - b'0',
                right: d == b'R',
                next: t - b'A',
            };
            m = m.with_cell(q as u8, r as u8, Some(instruction));
        }
    }
    m
}

/// CHECKING.md section 4. A machine of `shape` (s, k) at `depth` d is in the corridor of the cell (S, K) at
/// `cell_depth` D when d ≤ D, s ≤ S, k ≤ K, S − s ≤ D − d and K − k ≤ D − d.
pub fn in_corridor(shape: (u32, u32), depth: u32, cell: (u32, u32), cell_depth: u32) -> bool {
    let ((s, k), (big_s, big_k)) = (shape, cell);
    if depth > cell_depth || s > big_s || k > big_k {
        return false;
    }
    let slack = cell_depth - depth;
    big_s - s <= slack && big_k - k <= slack
}

/// CHECKING.md section 8. The census cap for an ancestor at `depth`, 4,000,000 steps at depths 0 to 7 and
/// 100,000 at depth 8 or deeper.
pub fn census_cap(depth: u32) -> u64 {
    if depth <= 7 {
        4_000_000
    } else {
        100_000
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn text_round_trips() {
        for t in [
            "0RA",
            "0RB",
            "1RA---",
            "1RB1LB_1LA---",
            "1RB3LA4RB0RB2LA_1LB2LA3LA1RA---",
            "1RB2RA1LC_2LC1RB2RB_---2LA1LA",
            "1RB---------_0RC2RB3LB1LB_2LA1RC---3RB",
        ] {
            assert_eq!(text(&boxed(t)), t);
        }
        assert_eq!(text(&Machine::empty(BOX, BOX)), "");
    }

    #[test]
    fn shapes() {
        assert_eq!(shape(&boxed("1RB3LA4RB0RB2LA_1LB2LA3LA1RA---")), (2, 5));
        assert_eq!(shape(&boxed("0RB")), (1, 1));
        assert_eq!(shape(&Machine::empty(BOX, BOX)), (0, 1));
    }

    #[test]
    fn corridor_rule() {
        assert!(in_corridor((8, 2), 8, (9, 2), 9));
        assert!(!in_corridor((7, 2), 8, (9, 2), 9));
        assert!(!in_corridor((9, 3), 8, (9, 2), 9));
        assert!(in_corridor((0, 1), 0, (9, 10), 9));
        assert!(in_corridor((9, 2), 9, (9, 2), 9));
        assert!(!in_corridor((9, 1), 9, (9, 2), 9));
    }

    #[test]
    fn census_caps() {
        assert_eq!(
            (census_cap(0), census_cap(7), census_cap(8)),
            (4_000_000, 4_000_000, 100_000)
        );
    }
}
