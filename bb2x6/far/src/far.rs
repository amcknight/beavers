//! Finite automata reduction (FAR) in its direct form, the NONHALT_FAR certificate of `bbi9/CHECKING.md`
//! section 6. A certificate is a side and a table, a deterministic automaton with n states that reads the tape
//! left of the head (of the machine's mirror image for side R). The machine and the table fix the smallest
//! relation R and the set a, so verifying is not a search. Finding a table is: `search`.
//!
//! A node (i, q) is the index i·m + q and ⊥ is n·m, so a set of nodes is a `u128` (n·m + 1 ≤ 101). The edges
//! on the symbol b out of the node x are the set `rows[b * nodes + x]`.

use crate::limits::{FAR_MAX_E, FAR_MAX_N};
use crate::machine::{Machine, HALT};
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

/// For n from 1 to `max_n`, side L and then side R at each n, it tries the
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
