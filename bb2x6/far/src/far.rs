//! Finite automata reduction (FAR), the NONHALT_FAR certificate of CHECKING.md section 6, in its direct form.
//! A certificate is a side and a table, a deterministic automaton with n states that reads the tape left of
//! the head (of the machine's mirror image for side R). The machine and the table fix the smallest relation R
//! and the set a, so verifying is not a search. Finding a table is, and `search` tries the canonical tables in
//! the order of the spec's section 2, which is the prototype's (`far/far.py`, `search_detail`), counting its
//! nodes the same way.
//!
//! A node (i, q) is the index i·m + q and ⊥ is n·m, so a set of nodes is a `u128` (n·m + 1 ≤ 101). The edges
//! on the symbol b out of the node x are the set `rows[b * nodes + x]`.

use crate::limits::{FAR_MAX_E, FAR_MAX_N};
use crate::machine::{Machine, HALT};
use crate::settings::FarSettings;
use crate::shape::shape;

/// The longest table, n·k with n and k at 10.
pub const MAX_DIGITS: usize = 100;

/// The most machine states and symbols FAR takes, CHECKING.md's 10 of each.
const MAX_STATES: usize = 10;
const MAX_SYMBOLS: usize = 10;

/// A NONHALT_FAR certificate. `digits[..len]` holds the table's ASCII digits and the rest are 0.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FarCert {
    pub right: bool,
    pub n: u8,
    pub len: u8,
    pub digits: [u8; MAX_DIGITS],
    pub e: u32,
}

impl FarCert {
    /// `'L'` or `'R'`.
    pub fn side(&self) -> char {
        if self.right {
            'R'
        } else {
            'L'
        }
    }

    pub fn table(&self) -> &str {
        std::str::from_utf8(&self.digits[..usize::from(self.len)])
            .expect("the table is ASCII digits")
    }

    /// The certificate as CHECKING.md writes it after `NONHALT_FAR`, such as `L 2 0100 21`.
    pub fn fields(&self) -> String {
        format!("{} {} {} {}", self.side(), self.n, self.table(), self.e)
    }
}

/// The number of edges of R and whether the start (0, A) is in a.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Built {
    pub edges: usize,
    pub start_in_a: bool,
}

/// What `search` found and the nodes it spent.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Search {
    pub cert: Option<FarCert>,
    pub nodes: u64,
}

/// The machine as FAR reads it on one side.
struct Oriented {
    /// k, 1 plus the largest written symbol, and m, 1 plus the largest state used as an owner or a target.
    k: usize,
    m: usize,
    /// `pairs[q * k + r]`, the instruction of (q, r) as (w, moves right, t), with L and R swapped on side R.
    /// None when the pair is undefined or its target is HALT.
    pairs: Vec<Option<(usize, bool, usize)>>,
}

/// The machine on side R when `right`. k and m come from what the machine uses, never from its box, so the
/// empty machine has k = 1 and the one state A. Panics on a machine with more than 10 states.
fn oriented(m: &Machine, right: bool) -> Oriented {
    let k = shape(m).1 as usize;
    let states = usize::from(m.max_state_seen()) + 1;
    assert!(
        k <= MAX_SYMBOLS && states <= MAX_STATES,
        "FAR takes at most {MAX_STATES} states and {MAX_SYMBOLS} symbols, and {m} uses more"
    );
    let mut pairs = Vec::with_capacity(states * k);
    for q in 0..states {
        for r in 0..k {
            pairs.push(
                m.instruction(q as u8, r as u8)
                    .filter(|t| t.next != HALT)
                    .map(|t| (usize::from(t.write), t.right != right, usize::from(t.next))),
            );
        }
    }
    Oriented {
        k,
        m: states,
        pairs,
    }
}

/// The union of `rows[off + y]` over the members y of `set`.
fn image(rows: &[u128], off: usize, set: u128) -> u128 {
    let mut s = set;
    let mut out = 0;
    while s != 0 {
        out |= rows[off + s.trailing_zeros() as usize];
        s &= s - 1;
    }
    out
}

/// R and a for a table, by the plain rules of CHECKING.md section 6.
struct Relation {
    /// `rows[b * (n·m + 1) + x]`, the nodes y with an edge x –b→ y.
    rows: Vec<u128>,
    a: u128,
}

/// Builds R by rules 1 to 4, repeating whole passes of rule 4 until one adds no edge, and then a. `table` is
/// digit values. Panics unless 1 ≤ n ≤ 10 and the table has n·k digits, each below n, the first 0.
fn relation(m: &Machine, right: bool, n: usize, table: &[u8]) -> Relation {
    let o = oriented(m, right);
    let (k, mm) = (o.k, o.m);
    assert!(
        (1..=FAR_MAX_N).contains(&n)
            && table.len() == n * k
            && table[0] == 0
            && table.iter().all(|&d| usize::from(d) < n),
        "{m}: {table:?} is not a table with n = {n} over k = {k} symbols"
    );
    let delta = |i: usize, b: usize| usize::from(table[i * k + b]);
    let nodes = n * mm + 1;
    let bot = n * mm;
    let mut rows = vec![0u128; k * nodes];
    // Rule 1.
    for b in 0..k {
        rows[b * nodes + bot] |= 1 << bot;
    }
    let mut lefts = Vec::new();
    for q in 0..mm {
        for r in 0..k {
            match o.pairs[q * k + r] {
                // Rule 2.
                None => {
                    for i in 0..n {
                        rows[r * nodes + i * mm + q] |= 1 << bot;
                    }
                }
                // Rule 3.
                Some((w, true, t)) => {
                    for i in 0..n {
                        rows[r * nodes + i * mm + q] |= 1 << (delta(i, w) * mm + t);
                    }
                }
                Some((w, false, t)) => lefts.push((q, r, w, t)),
            }
        }
    }
    // Rule 4, again and again until a whole pass adds no edge.
    loop {
        let mut changed = false;
        for &(q, r, w, t) in &lefts {
            for i in 0..n {
                for b in 0..k {
                    let targets = image(&rows, w * nodes, rows[b * nodes + i * mm + t]);
                    let source = r * nodes + delta(i, b) * mm + q;
                    if targets & !rows[source] != 0 {
                        rows[source] |= targets;
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    // a: ⊥ and every node with a 0-edge into a.
    let mut a: u128 = 1 << bot;
    loop {
        let mut changed = false;
        // The rows on 0 come first.
        for (x, &zero) in rows[..nodes].iter().enumerate() {
            if a >> x & 1 == 0 && zero & a != 0 {
                a |= 1 << x;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    Relation { rows, a }
}

/// The plain-rule construction of R and a for `table` (digit values) on side R when `right`, independent of
/// the search. Panics unless 1 ≤ n ≤ 10 and the table has n·k digits, each below n, the first 0.
pub fn build(m: &Machine, right: bool, n: usize, table: &[u8]) -> Built {
    let rel = relation(m, right, n, table);
    Built {
        edges: rel.rows.iter().map(|s| s.count_ones() as usize).sum(),
        start_in_a: rel.a & 1 != 0,
    }
}

/// Whether `NONHALT_FAR side n table e` is valid for `m`, side R when `right`, by every condition of
/// CHECKING.md section 6. The ranges are checked before anything is built. Panics, as `build` does, on a
/// machine with more than 10 states, which no CHECKING.md text has.
pub fn verify(m: &Machine, right: bool, n: usize, table: &str, e: usize) -> bool {
    let k = shape(m).1 as usize;
    if !(1..=FAR_MAX_N).contains(&n) || table.len() != n * k {
        return false;
    }
    if !table
        .bytes()
        .all(|c| c.is_ascii_digit() && usize::from(c - b'0') < n)
        || !table.starts_with('0')
    {
        return false;
    }
    if !(1..=FAR_MAX_E).contains(&e) {
        return false;
    }
    let digits: Vec<u8> = table.bytes().map(|c| c - b'0').collect();
    let built = build(m, right, n, &digits);
    !built.start_in_a && built.edges == e
}

/// Whether there are canonical tables with n states over k symbols. With k = 1 there is none past n = 1,
/// since state 1 would have to appear at position 0, which is δ(0, 0) = 0.
fn has_tables(n: usize, k: usize) -> bool {
    n == 1 || k >= 2
}

/// The digits a canonical table may take at position `p`, from the first to the last in the search's order,
/// when `mx` is the largest digit before it. State q first appears below position k·q, so it is forced at
/// k·q − 1.
fn choices(p: usize, mx: usize, n: usize, k: usize) -> (usize, usize) {
    if p == 0 {
        return (0, 0);
    }
    let q = mx + 1;
    if q < n && p == k * q - 1 {
        (q, q)
    } else {
        (0, q.min(n - 1))
    }
}

/// Whether a path of 0-edges from (0, A) reaches ⊥. `rows` starts with the edges on 0.
fn reaches_bot(rows: &[u128], bot_bit: u128) -> bool {
    let (mut seen, mut frontier) = (1u128, 1u128);
    while frontier != 0 {
        let next = image(rows, 0, frontier);
        if next & bot_bit != 0 {
            return true;
        }
        frontier = next & !seen;
        seen |= frontier;
    }
    false
}

/// The end of a list of rules.
const NONE: u32 = u32::MAX;

/// An enabled instance of rule 4: every edge (i, t) –b→ y′ –w→ y gives (δ(i, b), q) –r→ y. `input` is the row
/// of (i, t) on b, `w_off` the start of the rows on w, and `out` the row of (δ(i, b), q) on r, which is the
/// node `out_node` on the symbol `out_sym`. Each rule is on two lists, of the rules that read its input row
/// and of those that read rows on its w.
#[derive(Clone, Copy)]
struct Rule {
    input: u16,
    w_off: u16,
    out: u16,
    w: u8,
    out_sym: u8,
    out_node: u8,
    next_in: u32,
    next_w: u32,
}

/// Closes `rows` under the enabled rules. `todo` holds the new rules and `dirty[b]` the nodes whose rows on b
/// changed. Every changed row puts back to work each rule that reads it, directly or as a row on its w reached
/// from its input, until nothing changes. R only grows, so this is the least relation over these rules
/// whatever the order of the work.
#[allow(clippy::too_many_arguments)]
fn close(
    rows: &mut [u128],
    nodes: usize,
    k: usize,
    rules: &[Rule],
    head_in: &[u32],
    head_w: &[u32; MAX_SYMBOLS],
    mut dirty: [u128; MAX_SYMBOLS],
    todo: &mut Vec<u32>,
) {
    loop {
        for (s, &d) in dirty.iter().enumerate().take(k) {
            if d == 0 {
                continue;
            }
            let mut bits = d;
            while bits != 0 {
                let mut j = head_in[s * nodes + bits.trailing_zeros() as usize];
                bits &= bits - 1;
                while j != NONE {
                    todo.push(j);
                    j = rules[j as usize].next_in;
                }
            }
            let mut j = head_w[s];
            while j != NONE {
                let rule = &rules[j as usize];
                if rows[usize::from(rule.input)] & d != 0 {
                    todo.push(j);
                }
                j = rule.next_w;
            }
        }
        if todo.is_empty() {
            return;
        }
        dirty = [0; MAX_SYMBOLS];
        for &j in todo.iter() {
            let rule = rules[j as usize];
            let targets = image(rows, usize::from(rule.w_off), rows[usize::from(rule.input)]);
            let out = usize::from(rule.out);
            if targets & !rows[out] != 0 {
                rows[out] |= targets;
                dirty[usize::from(rule.out_sym)] |= 1 << rule.out_node;
            }
        }
        todo.clear();
    }
}

/// How the search of one (n, side) ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Outcome {
    Found,
    Exhausted,
    OutOfBudget,
}

/// The depth-first search of one (n, side) over the canonical tables.
struct SideSearch<'o> {
    o: &'o Oriented,
    n: usize,
    nodes: usize,
    rows_len: usize,
    total: usize,
    bot_bit: u128,
    /// For each written symbol w, the pairs (q, r) whose instruction moves right writing w, with its target t.
    rights_by_w: Vec<Vec<(usize, usize, usize)>>,
    /// The pairs (q, r) whose instruction moves left, as (q, r, w, t).
    lefts: Vec<(usize, usize, usize, usize)>,
    /// One relation per position, allocated once. Level p holds R before position p is filled, and level 0
    /// holds rules 1 and 2 alone.
    levels: Vec<u128>,
    /// The enabled instances of rule 4, a stack, with the heads of their lists by input row and by w.
    rules: Vec<Rule>,
    head_in: Vec<u32>,
    head_w: [u32; MAX_SYMBOLS],
    todo: Vec<u32>,
    table: [u8; MAX_DIGITS],
}

impl<'o> SideSearch<'o> {
    fn new(o: &'o Oriented, n: usize) -> SideSearch<'o> {
        let (k, mm) = (o.k, o.m);
        let nodes = n * mm + 1;
        let bot = n * mm;
        let rows_len = k * nodes;
        let total = n * k;
        let mut levels = vec![0u128; (total + 1) * rows_len];
        let mut rights_by_w = vec![Vec::new(); k];
        let mut lefts = Vec::new();
        for b in 0..k {
            levels[b * nodes + bot] |= 1 << bot;
        }
        for q in 0..mm {
            for r in 0..k {
                match o.pairs[q * k + r] {
                    None => {
                        for i in 0..n {
                            levels[r * nodes + i * mm + q] |= 1 << bot;
                        }
                    }
                    Some((w, true, t)) => rights_by_w[w].push((q, r, t)),
                    Some((w, false, t)) => lefts.push((q, r, w, t)),
                }
            }
        }
        SideSearch {
            o,
            n,
            nodes,
            rows_len,
            total,
            bot_bit: 1 << bot,
            rights_by_w,
            lefts,
            levels,
            rules: Vec::new(),
            head_in: vec![NONE; rows_len],
            head_w: [NONE; MAX_SYMBOLS],
            todo: Vec::new(),
            table: [0; MAX_DIGITS],
        }
    }

    /// Tries every digit at position `p`, `mx` the largest digit before it, and the positions after it. Each
    /// digit tried is one node, counted in `spent`, and a node past `budget` is not tried.
    fn dfs(&mut self, p: usize, mx: usize, spent: &mut u64, budget: u64) -> Outcome {
        let (k, mm, nodes, len) = (self.o.k, self.o.m, self.nodes, self.rows_len);
        let (i, b) = (p / k, p % k);
        let (lo, hi) = choices(p, mx, self.n, k);
        for v in lo..=hi {
            if *spent >= budget {
                return Outcome::OutOfBudget;
            }
            *spent += 1;
            let (cur, next) = (p * len, (p + 1) * len);
            self.levels.copy_within(cur..next, next);
            let rows = &mut self.levels[next..next + len];
            let mut dirty = [0u128; MAX_SYMBOLS];
            // Rule 3 for this position: (i, q) –r→ (v, t) for the right moves that write b.
            for &(q, r, t) in &self.rights_by_w[b] {
                let row = r * nodes + i * mm + q;
                let bit = 1u128 << (v * mm + t);
                if rows[row] & bit == 0 {
                    rows[row] |= bit;
                    dirty[r] |= 1 << (i * mm + q);
                }
            }
            // Rule 4's instances with the source (v, q) for this (i, b).
            let before = self.rules.len();
            for &(q, r, w, t) in &self.lefts {
                let j = self.rules.len() as u32;
                let input = b * nodes + i * mm + t;
                self.rules.push(Rule {
                    input: input as u16,
                    w_off: (w * nodes) as u16,
                    out: (r * nodes + v * mm + q) as u16,
                    w: w as u8,
                    out_sym: r as u8,
                    out_node: (v * mm + q) as u8,
                    next_in: self.head_in[input],
                    next_w: self.head_w[w],
                });
                self.head_in[input] = j;
                self.head_w[w] = j;
                self.todo.push(j);
            }
            close(
                rows,
                nodes,
                k,
                &self.rules,
                &self.head_in,
                &self.head_w,
                dirty,
                &mut self.todo,
            );
            let outcome = if reaches_bot(rows, self.bot_bit) {
                Outcome::Exhausted
            } else {
                self.table[p] = v as u8;
                if p + 1 == self.total {
                    Outcome::Found
                } else {
                    self.dfs(p + 1, mx.max(v), spent, budget)
                }
            };
            while self.rules.len() > before {
                let rule = self.rules.pop().expect("a rule above `before`");
                self.head_in[usize::from(rule.input)] = rule.next_in;
                self.head_w[usize::from(rule.w)] = rule.next_w;
            }
            if outcome != Outcome::Exhausted {
                return outcome;
            }
        }
        Outcome::Exhausted
    }
}

/// The search of the spec's section 2. For n from 1 to `max_n`, side L and then side R at each n, it tries the
/// canonical tables with n states depth first, one node per digit tried, and the first full table that
/// survives is the certificate. The nodes count across every n and both sides, and the search gives up when
/// the next node would be number `budget` + 1. A digit is pruned when a path of 0-edges from (0, A) reaches ⊥
/// in R as the positions so far fix it, which lies below every completion's R. An (n, side) where rules 1 and 2
/// alone already let (0, A) reach ⊥ is skipped without a node, and so is n ≥ 2 when k = 1.
///
/// A table it finds is built again from scratch with `build`, which gives e. If (0, A) is in a there, the search
/// is wrong, and it panics rather than return a certificate it believed. Panics when `max_n` is above 10.
pub fn search(m: &Machine, max_n: usize, budget: u64) -> Search {
    assert!(
        max_n <= FAR_MAX_N,
        "FAR tries n up to {FAR_MAX_N}, not {max_n}"
    );
    let sides = [oriented(m, false), oriented(m, true)];
    let mut spent = 0u64;
    for n in 1..=max_n {
        for (o, right) in sides.iter().zip([false, true]) {
            if !has_tables(n, o.k) {
                continue;
            }
            let mut side = SideSearch::new(o, n);
            if reaches_bot(&side.levels[..side.rows_len], side.bot_bit) {
                continue;
            }
            match side.dfs(0, 0, &mut spent, budget) {
                Outcome::Exhausted => {}
                Outcome::OutOfBudget => {
                    return Search {
                        cert: None,
                        nodes: spent,
                    }
                }
                Outcome::Found => {
                    let table = &side.table[..side.total];
                    let built = build(m, right, n, table);
                    let mut digits = [0u8; MAX_DIGITS];
                    for (d, &v) in digits.iter_mut().zip(table) {
                        *d = b'0' + v;
                    }
                    let cert = FarCert {
                        right,
                        n: n as u8,
                        len: side.total as u8,
                        digits,
                        e: built.edges as u32,
                    };
                    assert!(
                        !built.start_in_a,
                        "FAR's search found {} for {m}, but (0, A) is in a",
                        cert.fields()
                    );
                    return Search {
                        cert: Some(cert),
                        nodes: spent,
                    };
                }
            }
        }
    }
    Search {
        cert: None,
        nodes: spent,
    }
}

/// The producer's certificate, `search` with n up to `s.max_n` and `s.budget` nodes. Panics when `s.max_n` is
/// above `FAR_MAX_N`.
pub fn certificate(m: &Machine, s: &FarSettings) -> Option<FarCert> {
    search(m, s.max_n, s.budget).cert
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use rayon::prelude::*;

    use super::*;
    use crate::machine::Machine;
    use crate::shape::{boxed, shape, BOX};
    use crate::sim::{run, RunResult};
    use crate::tnf::children;

    const VECTOR: &str = "1RB0LD_1LC1RA_0RB0LC_---1LA";

    /// The body rows of the CHECKING.md section 10 table under `heading`, each split into its trimmed cells.
    /// Cell 0 is the empty text before the first `|`.
    fn table_rows(heading: &str) -> Vec<Vec<String>> {
        let doc = include_str!("../../CHECKING.md");
        let at = doc
            .find(heading)
            .unwrap_or_else(|| panic!("no {heading} in CHECKING.md"));
        doc[at..]
            .lines()
            .skip(1)
            .skip_while(|l| l.trim().is_empty())
            .take_while(|l| l.starts_with('|'))
            // The header row and the |---| row come first.
            .skip(2)
            .map(|row| row.split('|').map(|c| c.trim().to_string()).collect())
            .collect()
    }

    /// The backticked parts of a table cell.
    fn ticked(cell: &str) -> Vec<String> {
        cell.split('`')
            .skip(1)
            .step_by(2)
            .map(String::from)
            .collect()
    }

    /// A machine cell's text. CHECKING.md writes the root, whose text is empty, as `the root (empty text)`.
    fn machine_cell(cell: &str) -> String {
        if cell == "the root (empty text)" {
            String::new()
        } else {
            ticked(cell).remove(0)
        }
    }

    /// The side, n, table and e of a backticked `NONHALT_FAR side n table e`.
    fn cert_fields(cert: &str) -> (String, usize, String, usize) {
        let f: Vec<&str> = cert.split(' ').collect();
        assert_eq!((f.len(), f[0]), (5, "NONHALT_FAR"), "{cert}");
        (
            f[1].to_string(),
            f[2].parse().unwrap(),
            f[3].to_string(),
            f[4].parse().unwrap(),
        )
    }

    /// Every (machine, side, n, table, e) of the NONHALT_FAR table under `heading`, however a row joins its
    /// certificates.
    fn certificates(heading: &str) -> Vec<(String, String, usize, String, usize)> {
        let mut out = Vec::new();
        for cells in table_rows(heading) {
            let text = machine_cell(&cells[1]);
            for cert in ticked(&cells[2]) {
                let (side, n, table, e) = cert_fields(&cert);
                out.push((text.clone(), side, n, table, e));
            }
        }
        out
    }

    /// `right` for a side, None for a side that is neither L nor R.
    fn side_of(side: &str) -> Option<bool> {
        match side {
            "L" => Some(false),
            "R" => Some(true),
            _ => None,
        }
    }

    /// A table of ASCII digits as digit values.
    fn digits(table: &str) -> Vec<u8> {
        table.bytes().map(|c| c - b'0').collect()
    }

    /// Every canonical table with n states over k symbols, in the search's order.
    fn canonical(n: usize, k: usize) -> Vec<Vec<u8>> {
        fn fill(p: usize, mx: usize, n: usize, k: usize, t: &mut Vec<u8>, out: &mut Vec<Vec<u8>>) {
            if p == n * k {
                out.push(t.clone());
                return;
            }
            let (lo, hi) = choices(p, mx, n, k);
            for v in lo..=hi {
                t.push(v as u8);
                fill(p + 1, mx.max(v), n, k, t, out);
                t.pop();
            }
        }
        let mut out = Vec::new();
        if has_tables(n, k) {
            fill(0, 0, n, k, &mut Vec::new(), &mut out);
        }
        out
    }

    /// Every machine of CHECKING.md's tree to `depth` that reaches an undefined pair within 1,000 steps, the
    /// root included, walked as `rwl.rs`'s `no_tree_halter_is_certified` walks it.
    fn tree_halters(depth: u32) -> Vec<Machine> {
        let mut out = Vec::new();
        let mut stack = vec![Machine::empty(BOX, BOX)];
        while let Some(m) = stack.pop() {
            let RunResult::Halted(h) = run(&m, 1000) else {
                continue;
            };
            if m.n_instructions() < depth {
                stack.extend(children(&m, h.state, h.symbol, false));
            }
            out.push(m);
        }
        out
    }

    #[test]
    fn control_numbers_follow_checking_md() {
        let valid = certificates("**Valid NONHALT_FAR certificates.**");
        let invalid = certificates("**Invalid NONHALT_FAR certificates.**");
        assert_eq!((valid.len(), invalid.len()), (28, 28));
        for (text, side, n, table, e) in valid {
            let right = side_of(&side).expect("a valid certificate's side is L or R");
            let m = boxed(&text);
            assert!(
                verify(&m, right, n, &table, e),
                "{text} {side} {n} {table} {e}"
            );
            assert_eq!(
                build(&m, right, n, &digits(&table)).edges,
                e,
                "{text} {side} {n} {table}"
            );
        }
        let mut checked = 0;
        for (text, side, n, table, e) in invalid {
            // Side is a bool here, so the row with side X has no counterpart.
            let Some(right) = side_of(&side) else {
                continue;
            };
            assert!(
                !verify(&boxed(&text), right, n, &table, e),
                "{text:?} {side} {n} {table} {e}"
            );
            checked += 1;
        }
        assert_eq!(checked, 27);
    }

    #[test]
    fn shortcut_controls_are_refused() {
        let rows = table_rows("**NONHALT_FAR shortcuts.**");
        assert_eq!(rows.len(), 10);
        for cells in rows {
            let text = ticked(&cells[2]).remove(0);
            let steps: u64 = cells[3].split(' ').next().unwrap().parse().unwrap();
            let (side, n, table, e) = cert_fields(&ticked(&cells[4]).remove(0));
            let m = boxed(&text);
            assert!(
                matches!(run(&m, 1000), RunResult::Halted(h) if h.steps == steps),
                "{text} should halt after {steps} steps"
            );
            assert!(
                !verify(&m, side_of(&side).unwrap(), n, &table, e),
                "{text} halts, but {side} {n} {table} {e} verifies"
            );
        }
        // The shortcut that reads only w from (i, t) has the true edge count, 10, so the start check alone
        // refuses it.
        let built = build(&boxed("0RB---_1LA---"), true, 2, &[0, 1, 1, 1]);
        assert_eq!((built.edges, built.start_in_a), (10, true));
    }

    #[test]
    fn the_vector_relation_matches_the_reference() {
        let rel = relation(&boxed(VECTOR), false, 2, &[0, 1, 0, 0]);
        // m = 4 states and n·m + 1 = 9 nodes, each with a row on 0 and a row on 1.
        let (mm, nodes) = (4, 9);
        assert_eq!(rel.rows.len(), 2 * nodes);
        let name = |x: usize| {
            if x == nodes - 1 {
                "⊥".to_string()
            } else {
                format!("{}{}", x / mm, char::from(b'A' + (x % mm) as u8))
            }
        };
        let set = |bits: u128| -> BTreeSet<String> {
            (0..nodes)
                .filter(|&x| bits >> x & 1 == 1)
                .map(name)
                .collect()
        };
        let names =
            |list: &[&str]| -> BTreeSet<String> { list.iter().map(|s| s.to_string()).collect() };
        // CHECKING.md section 10, the 21 edges of the test vector.
        let expected: [(&str, &[&str], &[&str]); 9] = [
            ("0A", &["1B"], &["⊥"]),
            ("1A", &["0B"], &["0B", "1B"]),
            ("0B", &["1A"], &["1A"]),
            ("1B", &["0B", "1B"], &["0A"]),
            ("0C", &["0B"], &["1A"]),
            ("1C", &["0B"], &["0B"]),
            ("0D", &["⊥"], &["0A", "1A"]),
            ("1D", &["⊥"], &["⊥"]),
            ("⊥", &["⊥"], &["⊥"]),
        ];
        for x in 0..nodes {
            let (_, zero, one) = expected
                .iter()
                .find(|row| row.0 == name(x))
                .unwrap_or_else(|| panic!("no node {}", name(x)));
            assert_eq!(
                (set(rel.rows[x]), set(rel.rows[nodes + x])),
                (names(zero), names(one)),
                "the edges out of {}",
                name(x)
            );
        }
        assert_eq!(set(rel.a), names(&["⊥", "0D", "1D"]));
        let (mut seen, mut frontier) = (1u128, 1u128);
        while frontier != 0 {
            let next = image(&rel.rows, 0, frontier);
            frontier = next & !seen;
            seen |= frontier;
        }
        assert_eq!(set(seen), names(&["0A", "1B", "0B", "1A"]));
    }

    #[test]
    fn the_root_has_one_state() {
        let root = Machine::empty(BOX, BOX);
        let built = build(&root, false, 1, &[0]);
        assert_eq!((built.edges, built.start_in_a), (2, true));
        assert!(!verify(&root, false, 1, "0", 1));
        assert!(!verify(&root, false, 1, "0", 2));
    }

    #[test]
    fn an_unreachable_state_obeys_the_rules() {
        let m = boxed("0RA");
        let built = build(&m, false, 2, &[0, 1]);
        assert_eq!((built.edges, built.start_in_a), (3, false));
        assert!(verify(&m, false, 2, "01", 3));
        assert!(!verify(&m, false, 2, "01", 2));
    }

    #[test]
    fn the_largest_shape_fits() {
        let text = (0..10)
            .map(|q| {
                (0..10)
                    .map(|r| {
                        let state = char::from(b'A' + ((q + 2 * r) % 10) as u8);
                        format!("{}{}{state}", (q + r) % 10, ["L", "R"][(q * r) % 2])
                    })
                    .collect::<String>()
            })
            .collect::<Vec<_>>()
            .join("_");
        assert!(text.starts_with("0LA1LC2LE"), "{text}");
        let table: String = (0..100)
            .map(|p| char::from(b'0' + (7 * p % 10) as u8))
            .collect();
        assert!(table.starts_with("0741852963"), "{table}");
        let m = boxed(&text);
        assert_eq!(shape(&m), (10, 10));
        for (right, e) in [(false, 1_010), (true, 1_510)] {
            let built = build(&m, right, 10, &digits(&table));
            assert_eq!((built.edges, built.start_in_a), (e, false), "right {right}");
            assert!(verify(&m, right, 10, &table, e), "right {right}");
        }
        assert!(!verify(&m, false, 10, &table, 1_011));
    }

    #[test]
    fn producer_choices_and_nodes() {
        // The spec's section 5.
        for (text, fields, nodes) in [
            ("0RA", "L 1 0 2", 1),
            ("1RA---", "L 1 00 4", 2),
            ("0RB0LA_1LA1RB", "L 1 00 6", 2),
            ("1RB0LD_1LC1RA_0RB0LC_---1LA", "L 2 0100 21", 8),
            ("0RB0LA_1LA1RC_1RB---", "L 2 0100 14", 8),
            ("0RB0LA_1RC---_1LA1RB", "L 2 0100 14", 8),
            ("1RB---_1LC1RA_0RA0LC", "L 2 0100 14", 8),
            ("1RB1LC_0LA0RB_1LA---", "R 2 0100 14", 16),
            ("0RB---0LA_1LA2RC---_2RB------", "L 3 012011010 30", 65),
            ("0RB0LA---_1RC------_2LA---1RB", "L 3 012002022 30", 34),
            ("1RB------_2LC---1RA_0RA0LC---", "L 3 012002022 30", 34),
            ("1RB2LC---_0LA---0RB_2LA------", "R 3 012011010 30", 92),
            ("1RB2RA1LA_2LA2RB---", "L 2 010011 18", 14),
            ("1RB0LB---_2LA---0RA", "L 4 012232113333 31", 1_659),
            (
                "1RB---------------_2LB3LA0RB4RB5LB3RB",
                "R 2 010000111111 36",
                60,
            ),
        ] {
            let m = boxed(text);
            let s = search(&m, FAR_MAX_N, FarSettings::standard().budget);
            assert_eq!(
                (s.cert.map(|c| c.fields()), s.nodes),
                (Some(fields.to_string()), nodes),
                "{text}"
            );
            assert_eq!(certificate(&m, &FarSettings::standard()), s.cert, "{text}");
        }
        for (m, nodes) in [
            (boxed("1RB1LB_1LA---"), 4_027),
            (Machine::empty(BOX, BOX), 0),
            (boxed("0RB"), 2),
        ] {
            let s = search(&m, FAR_MAX_N, FarSettings::standard().budget);
            assert_eq!((s.cert, s.nodes), (None, nodes), "{m}");
        }
        // Machine::parse makes B a HALT target, and a pair whose target is HALT is undefined.
        assert_eq!(
            certificate(&Machine::parse("0RB").unwrap(), &FarSettings::standard()),
            None
        );
    }

    #[test]
    fn the_budget_is_exact() {
        let m = boxed("1RB0LB---_2LA---0RA");
        let at = |budget| {
            let s = search(&m, FAR_MAX_N, budget);
            (s.cert.map(|c| c.fields()), s.nodes)
        };
        assert_eq!(at(1_659), (Some("L 4 012232113333 31".to_string()), 1_659));
        assert_eq!(at(1_658), (None, 1_658));
    }

    #[test]
    fn canonical_counts() {
        for k in 1..=5 {
            assert_eq!(canonical(1, k), vec![vec![0u8; k]], "k = {k}");
            assert_eq!(
                canonical(2, k).len(),
                ((1 << (k - 1)) - 1) * (1 << k),
                "k = {k}"
            );
        }
        for n in 2..=FAR_MAX_N {
            assert!(canonical(n, 1).is_empty(), "n = {n}");
        }
        // The order the search tries them in.
        assert_eq!(
            canonical(2, 2),
            vec![
                vec![0, 1, 0, 0],
                vec![0, 1, 0, 1],
                vec![0, 1, 1, 0],
                vec![0, 1, 1, 1]
            ]
        );
    }

    /// The cheap first check of the spec's section 2, which runs in every build. The builder check's own
    /// implementation and the prototype both count 8,258,198 nodes.
    #[test]
    fn depth_4_halters_take_the_prototypes_nodes() {
        let halters = tree_halters(4);
        assert_eq!(halters.len(), 5_861);
        let nodes: u64 = halters
            .par_iter()
            .map(|m| {
                let s = search(m, 3, u64::MAX);
                assert_eq!(s.cert, None, "{m} halts");
                s.nodes
            })
            .sum();
        assert_eq!(nodes, 8_258_198);
    }

    /// The soundness sweep of the spec's section 2. Every machine of CHECKING.md's tree to depth 5 that reaches
    /// an undefined pair within 1,000 steps halts, 166,813 with the root, so no NONHALT_FAR certificate may
    /// hold for it. The search with n from 1 to 3 on both sides, run to the end, finds nothing and counts the
    /// prototype's 862,141,658 nodes, and every canonical table with n of 1 or 2 on both sides puts (0, A) in a.
    /// Slow in a debug build, so it runs with `cargo test --release`.
    #[test]
    #[cfg_attr(
        debug_assertions,
        ignore = "slow in a debug build, run cargo test --release"
    )]
    fn no_tree_halter_is_certified() {
        let halters = tree_halters(5);
        assert_eq!(halters.len(), 166_813);
        // tables[k - 1], the canonical tables with n of 1 or 2 over k symbols.
        let max_k = halters.iter().map(|m| shape(m).1 as usize).max().unwrap();
        let tables: Vec<Vec<Vec<u8>>> = (1..=max_k)
            .map(|k| {
                let mut t = canonical(1, k);
                t.extend(canonical(2, k));
                t
            })
            .collect();
        let (nodes, checks) = halters
            .par_iter()
            .map(|m| {
                let s = search(m, 3, u64::MAX);
                assert_eq!(s.cert, None, "{m} halts");
                let k = shape(m).1 as usize;
                let mut checks = 0u64;
                for t in &tables[k - 1] {
                    for right in [false, true] {
                        assert!(
                            build(m, right, t.len() / k, t).start_in_a,
                            "{m} halts, but right {right} {t:?} leaves (0, A) outside a"
                        );
                        checks += 1;
                    }
                }
                (s.nodes, checks)
            })
            .reduce(|| (0, 0), |a, b| (a.0 + b.0, a.1 + b.1));
        assert_eq!((nodes, checks), (862_141_658, 40_191_498));
    }

    /// The five halters of `rwl.rs`'s `long_halters_are_refused`, far past the 1,000 steps of the sweep.
    /// Slow in a debug build, so it runs with `cargo test --release`.
    #[test]
    #[cfg_attr(
        debug_assertions,
        ignore = "slow in a debug build, run cargo test --release"
    )]
    fn long_halters_are_refused() {
        for (text, steps) in [
            ("1RB0LB---4LB---1LB_2LA4LA3RB5RB0RB---", 9_962_863),
            ("0RB---3LA5RB------_1LA2RB3RB4LB1LB0LB", 9_751_334),
            ("1RB2LA3LA4RA1RA0RA_0LA---3RB5LA------", 9_751_333),
            ("1RB3LA---------5LA_2LA4RB4LA0RB5RB4LB", 9_631_600),
            ("1RB2LA1RA1RA_1LB1LA3RB---", 3_932_963),
        ] {
            let m = boxed(text);
            assert!(
                matches!(run(&m, 10_000_000), RunResult::Halted(h) if h.steps == steps),
                "{text} should halt after {steps} steps"
            );
            assert_eq!(certificate(&m, &FarSettings::standard()), None, "{text}");
        }
    }
}
