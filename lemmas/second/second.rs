//! A checker for NONHALT_LEMMAS, written from the kind's page alone. Numbers in brackets are the page's sections.
//!
//! Lines on standard input, one answer a line on standard output: ACCEPT, REFUSE<TAB>reason, LIMIT<TAB>reason.
//!
//! This program's own limits (answer LIMIT, unless a fault is found elsewhere in the line):
//!   * WORK units for each proof, and half as much again after each branch that met this limit. A single step costs 80 (so about 5 million steps), a cell written out in a comparison
//!     of halves costs 1 or 2.
//!   * MAX_STEPS steps for the opening run, and about MAX_CELLS cells of tape.
//! The numbers of a line may be of any size, and proofs may nest to any depth.

use std::cmp::Ordering;
use std::collections::VecDeque;
use std::io::{BufRead, Write};
use std::rc::Rc;

pub const WORK: u64 = 400_000_000;
pub const MAX_STEPS: u64 = 1_000_000_000;
pub const MAX_CELLS: usize = 200_000_000;
pub const SWEEP_STEPS: u32 = 10_000; // a limit of the kind [6]

/// Why a check stops: the line is wrong, or it is too much for this program.
#[derive(Debug, Clone, PartialEq)]
pub enum Stop {
    Bad(String),
    Limit(String),
}
type Res<T> = Result<T, Stop>;

fn bad<T>(why: impl Into<String>) -> Res<T> {
    Err(Stop::Bad(why.into()))
}
fn need(ok: bool, why: &str) -> Res<()> {
    if ok { Ok(()) } else { bad(why) }
}

// ---------------------------------------------------------------- whole numbers of any size

const BASE: u64 = 1_000_000_000;

/// Sign and magnitude, base 10^9, least part first, no zero part at the top; zero is never negative.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Int {
    neg: bool,
    mag: Vec<u32>,
}

fn mag_cmp(a: &[u32], b: &[u32]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev()))
}
fn mag_add(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len().max(b.len()) + 1);
    let mut carry = 0u64;
    for i in 0..a.len().max(b.len()) {
        let s = carry + *a.get(i).unwrap_or(&0) as u64 + *b.get(i).unwrap_or(&0) as u64;
        out.push((s % BASE) as u32);
        carry = s / BASE;
    }
    if carry > 0 {
        out.push(carry as u32);
    }
    out
}
/// a - b, for a >= b.
fn mag_sub(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = 0i64;
    for i in 0..a.len() {
        let mut s = a[i] as i64 - *b.get(i).unwrap_or(&0) as i64 - borrow;
        borrow = (s < 0) as i64;
        if s < 0 {
            s += BASE as i64;
        }
        out.push(s as u32);
    }
    assert!(borrow == 0);
    while out.last() == Some(&0) {
        out.pop();
    }
    out
}

impl Int {
    pub fn new(n: u32) -> Int {
        let mut mag = vec![];
        let mut n = n as u64;
        while n > 0 {
            mag.push((n % BASE) as u32);
            n /= BASE;
        }
        Int { neg: false, mag }
    }
    /// Decimal digits, already known to have the form NUM.
    fn from_digits(d: &[u8]) -> Int {
        let part = |c: &[u8]| c.iter().fold(0u32, |n, x| n * 10 + (x - b'0') as u32);
        let mut mag: Vec<u32> = d.rchunks(9).map(part).collect();
        while mag.last() == Some(&0) {
            mag.pop();
        }
        Int { neg: false, mag }
    }
    pub fn is_zero(&self) -> bool {
        self.mag.is_empty()
    }
    fn negated(&self) -> Int {
        Int { neg: !self.neg && !self.is_zero(), mag: self.mag.clone() }
    }
    pub fn add(&self, o: &Int) -> Int {
        if self.neg == o.neg {
            return Int { neg: self.neg, mag: mag_add(&self.mag, &o.mag) };
        }
        match mag_cmp(&self.mag, &o.mag) {
            Ordering::Equal => Int::new(0),
            Ordering::Greater => Int { neg: self.neg, mag: mag_sub(&self.mag, &o.mag) },
            Ordering::Less => Int { neg: o.neg, mag: mag_sub(&o.mag, &self.mag) },
        }
    }
    pub fn mul(&self, o: &Int) -> Int {
        if self.is_zero() || o.is_zero() {
            return Int::new(0);
        }
        let mut out = vec![0u32; self.mag.len() + o.mag.len()];
        for (i, &x) in self.mag.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &y) in o.mag.iter().enumerate() {
                let s = out[i + j] as u64 + x as u64 * y as u64 + carry;
                out[i + j] = (s % BASE) as u32;
                carry = s / BASE;
            }
            out[i + o.mag.len()] = carry as u32;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        Int { neg: self.neg != o.neg, mag: out }
    }
    pub fn at_least(&self, o: &Int) -> bool {
        !self.add(&o.negated()).neg
    }
    /// The value, when it is at least 0 and fits.
    pub fn to_u64(&self) -> Option<u64> {
        if self.neg {
            return None;
        }
        let step = |n: u64, &p: &u32| n.checked_mul(BASE)?.checked_add(p as u64);
        self.mag.iter().rev().try_fold(0u64, step)
    }
}

// ---------------------------------------------------------------- counts and contexts [2]

/// c + sum of coefficient * variable; variables increase, no coefficient is 0.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Count {
    pub c: Int,
    pub terms: Vec<(u8, Int)>,
}

/// The lower bound of each variable that is in the context.
pub type Context = [Option<Int>; 10];

impl Count {
    pub fn constant(c: Int) -> Count {
        Count { c, terms: vec![] }
    }
    pub fn is_constant(&self) -> bool {
        self.terms.is_empty()
    }
    fn is_zero(&self) -> bool {
        self.is_constant() && self.c.is_zero()
    }
    fn times(&self, k: &Int) -> Count {
        if k.is_zero() {
            return Count::constant(Int::new(0));
        }
        Count { c: self.c.mul(k), terms: self.terms.iter().map(|(v, a)| (*v, a.mul(k))).collect() }
    }
    pub fn plus(&self, o: &Count) -> Count {
        let mut terms = Vec::with_capacity(self.terms.len() + o.terms.len());
        let (mut a, mut b) = (self.terms.iter().peekable(), o.terms.iter().peekable());
        loop {
            let order = match (a.peek(), b.peek()) {
                (None, None) => break,
                (Some(_), None) => Ordering::Less,
                (None, Some(_)) => Ordering::Greater,
                (Some(x), Some(y)) => x.0.cmp(&y.0),
            };
            match order {
                Ordering::Less => terms.push(a.next().unwrap().clone()),
                Ordering::Greater => terms.push(b.next().unwrap().clone()),
                Ordering::Equal => {
                    let (x, y) = (a.next().unwrap(), b.next().unwrap());
                    let sum = x.1.add(&y.1);
                    if !sum.is_zero() {
                        terms.push((x.0, sum));
                    }
                }
            }
        }
        Count { c: self.c.add(&o.c), terms }
    }
    fn minus(&self, o: &Count) -> Count {
        let neg = Count { c: o.c.negated(), terms: o.terms.iter().map(|(v, a)| (*v, a.negated())).collect() };
        self.plus(&neg)
    }
    /// Every variable replaced at once; `value(v)` is None for a variable that stays.
    pub fn put<'a>(&self, value: &dyn Fn(u8) -> Option<&'a Count>) -> Count {
        let mut out = Count::constant(self.c.clone());
        for (v, a) in &self.terms {
            out = match value(*v) {
                Some(e) => out.plus(&e.times(a)),
                None => out.plus(&Count { c: Int::new(0), terms: vec![(*v, a.clone())] }),
            };
        }
        out
    }
    fn uses_only(&self, ctx: &Context) -> bool {
        self.terms.iter().all(|(v, _)| ctx[*v as usize].is_some())
    }
    /// "self >= low is entailed". A variable outside the context makes this false; callers refuse then as well.
    fn entailed(&self, low: &Int, ctx: &Context) -> bool {
        let mut least = self.c.clone();
        for (v, a) in &self.terms {
            match &ctx[*v as usize] {
                Some(bound) if !a.neg => least = least.add(&a.mul(bound)),
                _ => return false,
            }
        }
        least.at_least(low)
    }
    fn cost(&self) -> u64 {
        1 + self.c.mag.len() as u64 + self.terms.iter().map(|t| 4 + t.1.mag.len() as u64).sum::<u64>()
    }
}

// ---------------------------------------------------------------- what a line says

#[derive(Debug, Clone, PartialEq)]
pub struct Block {
    pub word: Vec<u8>, // in tape order, symbols as numbers
    pub count: Count,
}

/// The blocks of one half; the LAST of the vector is the one nearest the head, on either side.
pub type Half = Vec<Block>;

pub const LEFT: usize = 0;
pub const RIGHT: usize = 1;

/// `half`, `blank`: index LEFT or RIGHT. `dir` is the side of the front half: RIGHT for `Q>`, LEFT for `<Q`.
#[derive(Debug, Clone, PartialEq)]
pub struct Conf {
    pub half: [Half; 2],
    pub blank: [bool; 2],
    pub state: u8,
    pub dir: usize,
}

#[derive(Debug, Clone)]
pub enum Op {
    Step(Int),
    Sweep,
    Turn,
    Rewrite([Half; 2]),
    Use(Int, Vec<Count>, [Half; 2]),
    Split(u8),
    Done(Option<Vec<Count>>), // the arguments in the node
}

/// The operations in the order of the text. After a Split comes all of `first`, then all of `second`; each branch
/// ends with its own Done, so the order alone gives the tree.
pub type Proof = Vec<Op>;

#[derive(Debug, Clone)]
pub struct Lemma {
    pub lowers: Vec<Int>,
    pub rank: Vec<Count>,
    pub from: Conf,
    pub to: Conf,
    pub proof: Proof,
}

#[derive(Debug, Clone)]
pub struct Node {
    pub lowers: Vec<Int>,
    pub conf: Conf,
    pub proof: Proof,
}

/// (write, side moved to, next state)
pub type Cell = Option<(u8, usize, u8)>;

#[derive(Debug, Clone)]
pub struct Machine {
    pub k: usize,
    pub rows: Vec<Vec<Cell>>,
}
impl Machine {
    pub fn at(&self, state: u8, symbol: u8) -> Cell {
        self.rows.get(state as usize)?[symbol as usize]
    }
}

#[derive(Debug, Clone)]
pub struct Cert {
    pub machine: Machine,
    pub steps: Int,
    pub start: Vec<Int>,
    pub lemmas: Vec<Lemma>,
    pub node: Node,
}

// ---------------------------------------------------------------- reading [1]

fn read_machine(text: &[u8]) -> Res<Machine> {
    let rows: Vec<&[u8]> = text.split(|&b| b == b'_').collect();
    let width = rows[0].len();
    need(width >= 3 && width % 3 == 0, "machine: the first row is not 3k characters")?;
    let k = width / 3;
    let cell = |c: &[u8]| -> Res<Cell> {
        if c == b"---" {
            return Ok(None);
        }
        need(c[0].is_ascii_digit() && ((c[0] - b'0') as usize) < k, "machine: bad symbol to write")?;
        need(c[1] == b'L' || c[1] == b'R', "machine: bad move")?;
        need(c[2].is_ascii_uppercase(), "machine: bad next state")?;
        Ok(Some((c[0] - b'0', if c[1] == b'R' { RIGHT } else { LEFT }, c[2] - b'A')))
    };
    let mut out = vec![];
    for row in rows {
        need(row.len() == width, "machine: rows of different lengths")?;
        out.push(row.chunks(3).map(cell).collect::<Res<Vec<Cell>>>()?);
    }
    Ok(Machine { k, rows: out })
}

struct Reader<'a> {
    b: &'a [u8],
    i: usize,
    k: usize,
}

impl Reader<'_> {
    fn peek(&self) -> Option<u8> {
        self.b.get(self.i).copied()
    }
    fn try_take(&mut self, c: u8) -> bool {
        let yes = self.peek() == Some(c);
        self.i += yes as usize;
        yes
    }
    fn fail<T>(&self, what: &str) -> Res<T> {
        bad(format!("syntax: {} expected at character {} of its field", what, self.i + 1))
    }
    fn take(&mut self, c: u8) -> Res<()> {
        if self.try_take(c) { Ok(()) } else { self.fail(&format!("'{}'", c as char)) }
    }
    fn end(&self) -> Res<()> {
        if self.i == self.b.len() { Ok(()) } else { self.fail("the end") }
    }
    /// The longest run of digits here; may be empty.
    fn digits(&mut self) -> &[u8] {
        let from = self.i;
        while self.peek().map_or(false, |c| c.is_ascii_digit()) {
            self.i += 1;
        }
        &self.b[from..self.i]
    }
    fn num(&mut self) -> Res<Int> {
        let d = self.digits();
        if d.is_empty() || (d[0] == b'0' && d.len() > 1) {
            return self.fail("a number (before here)");
        }
        Ok(Int::from_digits(d))
    }
    fn pos(&mut self) -> Res<Int> {
        let n = self.num()?;
        need(!n.is_zero(), "syntax: a number that must not be 0")?;
        Ok(n)
    }
    fn var(&mut self) -> Res<u8> {
        self.take(b'x')?;
        match self.peek() {
            Some(c) if c.is_ascii_digit() => {
                self.i += 1;
                Ok(c - b'0')
            }
            _ => self.fail("a variable's digit"),
        }
    }
    fn count(&mut self) -> Res<Count> {
        let c = if self.try_take(b'-') { self.pos()?.negated() } else { self.num()? };
        let mut terms: Vec<(u8, Int)> = vec![];
        while let Some(sign @ (b'+' | b'-')) = self.peek() {
            self.i += 1;
            let a = self.pos()?;
            let v = self.var()?;
            need(terms.last().map_or(true, |t| t.0 < v), "syntax: variables of a count do not increase")?;
            terms.push((v, if sign == b'-' { a.negated() } else { a }));
        }
        Ok(Count { c, terms })
    }
    /// `-` alone, or items joined by commas.
    fn list<T>(&mut self, dash_is_empty: bool, item: fn(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        // `-` begins a COUNT when a digit follows it
        let next_is_digit = self.b.get(self.i + 1).map_or(false, |c| c.is_ascii_digit());
        if dash_is_empty && !next_is_digit && self.try_take(b'-') {
            return Ok(vec![]);
        }
        let mut out = vec![item(self)?];
        while self.try_take(b',') {
            out.push(item(self)?);
        }
        Ok(out)
    }
    fn args(&mut self) -> Res<Vec<Count>> {
        self.list(true, Self::count)
    }
    fn lowers(&mut self) -> Res<Vec<Int>> {
        let out = self.list(true, Self::num)?;
        need(out.len() <= 10, "more than ten variables")?;
        Ok(out)
    }
    fn block(&mut self) -> Res<Block> {
        let k = self.k;
        let word: Vec<u8> = self.digits().iter().map(|c| c - b'0').collect();
        if word.is_empty() {
            return self.fail("a word");
        }
        need(word.iter().all(|&s| (s as usize) < k), "a word has a symbol the machine has not")?;
        self.take(b':')?;
        Ok(Block { word, count: self.count()? })
    }
    fn halves(&mut self, middle: impl Fn(&mut Self) -> Res<(u8, usize)>) -> Res<([Half; 2], (u8, usize))> {
        let left = self.list(true, Self::block)?;
        self.take(b'|')?;
        let mid = middle(self)?;
        let mut right = self.list(true, Self::block)?;
        right.reverse();
        Ok(([left, right], mid))
    }
    fn conf(&mut self) -> Res<Conf> {
        let blank_left = self.try_take(b'(');
        if !blank_left {
            self.take(b'[')?;
        }
        let head = |r: &mut Self| {
            let dir = if r.try_take(b'<') { LEFT } else { RIGHT };
            let state = match r.peek() {
                Some(c) if c.is_ascii_uppercase() => c - b'A',
                _ => return r.fail("a state"),
            };
            r.i += 1;
            if dir == RIGHT {
                r.take(b'>')?;
            }
            r.take(b'|')?;
            Ok((state, dir))
        };
        let (half, (state, dir)) = self.halves(head)?;
        let blank_right = self.try_take(b')');
        if !blank_right {
            self.take(b']')?;
        }
        Ok(Conf { half, blank: [blank_left, blank_right], state, dir })
    }
    fn pair(&mut self) -> Res<[Half; 2]> {
        Ok(self.halves(|_| Ok((0, 0)))?.0)
    }
    fn proof(&mut self, in_node: bool) -> Res<Proof> {
        let mut ops = vec![];
        let mut open: Vec<bool> = vec![]; // the splits we are inside of; true: in `second`
        loop {
            let c = self.peek();
            self.i += 1;
            let op = match c {
                Some(b's') => Op::Step(self.pos()?),
                Some(b'w') => Op::Sweep,
                Some(b'f') => Op::Turn,
                Some(b'=') => Op::Rewrite(self.pair()?),
                Some(b'u') => {
                    let j = self.num()?;
                    self.take(b':')?;
                    let args = self.args()?;
                    self.take(b'@')?;
                    Op::Use(j, args, self.pair()?)
                }
                Some(b'?') => {
                    ops.push(Op::Split(self.var()?));
                    self.take(b'{')?;
                    open.push(false);
                    continue;
                }
                Some(b'.') => {
                    let args = if in_node { Some(self.args()?) } else { None };
                    if in_node {
                        self.take(b'.')?;
                    }
                    ops.push(Op::Done(args));
                    // close every split whose `second` ends here, then go on with a `second`
                    loop {
                        match open.pop() {
                            None => return Ok(ops),
                            Some(true) => self.take(b'}')?,
                            Some(false) => {
                                self.take(b'}')?;
                                self.take(b'{')?;
                                open.push(true);
                                break;
                            }
                        }
                    }
                    continue;
                }
                _ => {
                    self.i -= 1;
                    return self.fail("a move or an ending");
                }
            };
            self.take(b';')?;
            ops.push(op);
        }
    }
    fn lemma(&mut self) -> Res<Lemma> {
        let lowers = self.lowers()?;
        self.take(b'/')?;
        let rank = self.list(false, Self::count)?;
        need(rank.len() <= 4, "more than four rank parts")?;
        self.take(b'/')?;
        let from = self.conf()?;
        self.take(b'/')?;
        let to = self.conf()?;
        self.take(b'/')?;
        Ok(Lemma { lowers, rank, from, to, proof: self.proof(false)? })
    }
    fn node(&mut self) -> Res<Node> {
        let lowers = self.lowers()?;
        self.take(b'/')?;
        let conf = self.conf()?;
        self.take(b'/')?;
        Ok(Node { lowers, conf, proof: self.proof(true)? })
    }
}

pub fn read_line(line: &[u8]) -> Res<Cert> {
    need(line.iter().all(|&b| b == 9 || (32..=126).contains(&b)), "a byte that is not allowed")?;
    let fields: Vec<&[u8]> = line.split(|&b| b == 9).collect();
    need(fields.len() > 1 && fields[1] == b"NONHALT_LEMMAS", "not a line of kind NONHALT_LEMMAS")?;
    need(fields.len() == 6, "not 6 fields")?;
    let machine = read_machine(fields[0])?;
    let reader = |i: usize| Reader { b: fields[i], i: 0, k: machine.k };

    let mut r = reader(2);
    let steps = r.num()?;
    r.end()?;

    let mut r = reader(3);
    let start = r.list(true, Reader::num)?;
    r.end()?;

    let mut r = reader(4);
    let mut lemmas = vec![];
    if fields[4] != b"-" {
        lemmas.push(r.lemma()?);
        while r.try_take(b'&') {
            lemmas.push(r.lemma()?);
        }
        r.end()?;
    }

    let mut r = reader(5);
    let node = r.node()?;
    r.end()?;
    Ok(Cert { machine, steps, start, lemmas, node })
}

// ---------------------------------------------------------------- equal halves [3.3]

/// What is left of the work this program will do on one proof.
pub struct Work(pub u64);
impl Work {
    fn spend(&mut self, n: u64) -> Res<()> {
        match self.0.checked_sub(n) {
            Some(left) => self.0 = left,
            None => return Err(Stop::Limit("a proof needs more work than this program does".into())),
        }
        Ok(())
    }
}

struct Power {
    u: VecDeque<u8>,
    e: Count,
    after: VecDeque<u8>, // the letters between this power and the next one, or the end
}

/// A list of items: some letters, then powers, each followed by some letters. From the head outward.
struct Items {
    lead: VecDeque<u8>,
    powers: VecDeque<Power>,
}

/// The length of the shortest u with w = u repeated.
fn root_length(w: &[u8]) -> usize {
    let n = w.len();
    let mut border = vec![0usize; n];
    for i in 1..n {
        let mut b = border[i - 1];
        while b > 0 && w[i] != w[b] {
            b = border[b - 1];
        }
        border[i] = b + (w[i] == w[b]) as usize;
    }
    let period = n - border[n - 1];
    if n % period == 0 { period } else { n }
}

/// n copies of a word, as a number of copies this program can write out.
fn copies(n: &Int, length: usize, work: &mut Work) -> Res<u64> {
    let n = n.to_u64().unwrap_or(u64::MAX);
    work.spend(n.saturating_mul(length as u64))?;
    Ok(n)
}

impl Items {
    fn tail(&mut self) -> &mut VecDeque<u8> {
        match self.powers.back_mut() {
            Some(p) => &mut p.after,
            None => &mut self.lead,
        }
    }

    fn new(half: &[Block], side: usize, work: &mut Work) -> Res<Items> {
        let mut out = Items { lead: VecDeque::new(), powers: VecDeque::new() };
        for block in half.iter().rev() {
            work.spend(4 + block.word.len() as u64)?;
            let mut w = block.word.clone();
            if side == LEFT {
                w.reverse();
            }
            if block.count.is_constant() {
                for _ in 0..copies(&block.count.c, w.len(), work)? {
                    out.tail().extend(&w);
                }
            } else {
                let root = root_length(&w);
                let e = block.count.times(&Int::new((w.len() / root) as u32));
                w.truncate(root);
                out.powers.push_back(Power { u: w.into(), e, after: VecDeque::new() });
            }
        }
        Ok(out)
    }

    /// Rotate and merge while possible, then the blank rule. One pass outward is enough: when a power has gone as near
    /// the head as it can, later rotations only change letters behind it, and a merge does not change its word.
    fn settle(&mut self, blank: bool, work: &mut Work) -> Res<()> {
        for mut p in std::mem::take(&mut self.powers) {
            work.spend(4 + p.u.len() as u64)?;
            let before = self.tail();
            while before.back().is_some() && before.back() == p.u.back() {
                work.spend(1)?;
                before.pop_back();
                let c = p.u.pop_back().unwrap();
                p.u.push_front(c);
                p.after.push_front(c);
            }
            match self.powers.back_mut() {
                Some(q) if q.after.is_empty() && q.u == p.u => {
                    q.e = q.e.plus(&p.e);
                    q.after = p.after;
                }
                _ => self.powers.push_back(p),
            }
        }
        #[expect(clippy::while_immutable_condition, reason = "`blank` says whether to try at all; the breaks end the loop")]
        while blank {
            let tail = self.tail();
            while tail.back() == Some(&0) {
                tail.pop_back();
            }
            let zeros = tail.is_empty() && self.powers.back().map_or(false, |p| p.u.len() == 1 && p.u[0] == 0);
            if !zeros {
                break;
            }
            self.powers.pop_back();
        }
        Ok(())
    }
}

/// Do the two halves, on the same side and with the same kind of end, stand for the same cells at every point?
/// Every count must have no negative coefficient and no negative constant value.
pub fn equal(a: &[Block], b: &[Block], side: usize, blank: bool, work: &mut Work) -> Res<bool> {
    if a == b {
        return Ok(true);
    }
    let mut x = Items::new(a, side, work)?;
    let mut y = Items::new(b, side, work)?;
    x.settle(blank, work)?;
    y.settle(blank, work)?;
    loop {
        match (x.lead.front(), y.lead.front()) {
            (Some(c), Some(d)) => {
                if c != d {
                    return Ok(false);
                }
                x.lead.pop_front();
                y.lead.pop_front();
            }
            (None, None) => match (x.powers.pop_front(), y.powers.pop_front()) {
                (None, None) => return Ok(true),
                (Some(p), Some(q)) => {
                    work.spend(4 + p.u.len() as u64)?;
                    let c = p.e.minus(&q.e);
                    if p.u != q.u || !c.is_constant() {
                        return Ok(false);
                    }
                    (x.lead, y.lead) = (p.after, q.after);
                    if !c.is_zero() {
                        let longer = if c.c.neg { &mut y } else { &mut x };
                        let n = copies(&Int { neg: false, mag: c.c.mag }, p.u.len(), work)?;
                        let mut lead = VecDeque::new();
                        for _ in 0..n {
                            lead.extend(&p.u);
                        }
                        work.spend(longer.lead.len() as u64)?;
                        lead.append(&mut longer.lead);
                        longer.lead = lead;
                        longer.settle(blank, work)?;
                    }
                }
                _ => return Ok(false),
            },
            _ => return Ok(false), // a letter against a power or against nothing
        }
    }
}

// ---------------------------------------------------------------- proofs [4]

fn context(lowers: &[Int]) -> Context {
    std::array::from_fn(|i| lowers.get(i).cloned())
}

fn check_counts(halves: &[Half; 2], ctx: &Context) -> Res<()> {
    let zero = Int::new(0);
    for block in halves.iter().flatten() {
        need(block.count.uses_only(ctx), "a count uses a variable that is not in the context")?;
        need(block.count.entailed(&zero, ctx), "a count is not entailed to be at least 0")?;
    }
    Ok(())
}

/// ARGS against the lower bounds they must keep.
fn check_args(args: &[Count], lowers: &[Int], ctx: &Context) -> Res<()> {
    need(args.len() == lowers.len(), "wrong number of arguments")?;
    for (a, low) in args.iter().zip(lowers) {
        need(a.uses_only(ctx), "an argument uses a variable that is not in the context")?;
        need(a.entailed(low, ctx), "an argument is not entailed to be at least its lower bound")?;
    }
    Ok(())
}

fn half_cost(h: &Half) -> u64 {
    h.iter().map(|b| 80 + b.word.len() as u64 + b.count.cost()).sum()
}

impl Conf {
    fn cost(&self) -> u64 {
        80 + half_cost(&self.half[0]) + half_cost(&self.half[1])
    }
    pub fn put<'a>(&self, value: &dyn Fn(u8) -> Option<&'a Count>) -> Conf {
        let put = |h: &Half| h.iter().map(|b| Block { word: b.word.clone(), count: b.count.put(value) }).collect();
        Conf { half: [put(&self.half[0]), put(&self.half[1])], ..*self }
    }

    fn drop_empty(&mut self, side: usize) {
        while self.half[side].last().map_or(false, |b| b.count.is_zero()) {
            self.half[side].pop();
        }
    }
    fn push(&mut self, side: usize, word: Vec<u8>, count: Count) {
        self.half[side].push(Block { word, count });
    }

    /// "Taking a cell" from the front half.
    fn take_cell(&mut self, ctx: &Context, work: &mut Work) -> Res<u8> {
        let side = self.dir;
        self.drop_empty(side);
        let Some(first) = self.half[side].last_mut() else {
            need(self.blank[side], "a cell is taken beyond a frame edge")?;
            return Ok(0);
        };
        let one = Int::new(1);
        need(first.count.entailed(&one, ctx), "a cell is taken from a block that may be empty")?;
        work.spend(first.word.len() as u64)?;
        let mut rest = first.word.clone();
        first.count = first.count.minus(&Count::constant(one.clone()));
        let c = if side == LEFT { rest.pop().unwrap() } else { rest.remove(0) };
        if !rest.is_empty() {
            self.push(side, rest, Count::constant(one));
        }
        Ok(c)
    }
}

/// A place in a proof.
#[derive(Clone)]
pub struct Place {
    pub ctx: Context,
    pub c: Conf,
    pub goal: Option<Rc<Conf>>, // None in the node
    pub rank: Rc<Vec<Count>>,
    pub moved: bool,
}

/// The cells of u after the head has crossed them [4.2].
fn cross(m: &Machine, u: &[u8], state: u8, dir: usize) -> Res<Vec<u8>> {
    let mut cells = u.to_vec();
    let mut at = if dir == RIGHT { 0 } else { u.len() - 1 };
    let mut q = state;
    for _ in 0..SWEEP_STEPS {
        let Some((w, side, next)) = m.at(q, cells[at]) else {
            return bad("a sweep meets an undefined pair");
        };
        cells[at] = w;
        q = next;
        let leaves = if side == RIGHT { at + 1 == u.len() } else { at == 0 };
        if leaves {
            need(side == dir, "a sweep leaves its word on the near side")?;
            need(q == state, "a sweep leaves its word in another state")?;
            return Ok(cells);
        }
        at = if side == RIGHT { at + 1 } else { at - 1 };
    }
    bad("a sweep's word takes more than 10000 steps")
}

/// m > r, part by part, or equal and a lower lemma number [4.5].
pub fn check_descent(m: &[Count], r: &[Count], j_below_i: bool, ctx: &Context) -> Res<()> {
    let zero = Count::constant(Int::new(0));
    for k in 0..m.len().max(r.len()) {
        let d = m.get(k).unwrap_or(&zero).minus(r.get(k).unwrap_or(&zero));
        if d.entailed(&Int::new(1), ctx) {
            return Ok(());
        }
        need(d.entailed(&Int::new(0), ctx), "a lemma use does not descend: a rank part may be larger")?;
    }
    need(j_below_i, "a lemma use does not descend: same rank, and not an earlier lemma")
}

impl Place {
    /// Every move that is not an ending. `me`: the lemma being proved, None in the node.
    pub fn apply(&mut self, op: &Op, cert: &Cert, me: Option<usize>, work: &mut Work) -> Res<()> {
        let c = &mut self.c;
        match op {
            Op::Step(n) => {
                // a number beyond u64 is beyond the work too
                for _ in 0..n.to_u64().unwrap_or(u64::MAX) {
                    work.spend(80)?;
                    let s = c.take_cell(&self.ctx, work)?;
                    let Some((w, side, next)) = cert.machine.at(c.state, s) else {
                        return bad("a step meets an undefined pair");
                    };
                    c.push(1 - side, vec![w], Count::constant(Int::new(1)));
                    c.state = next;
                    c.dir = side;
                    self.moved = true;
                }
            }
            Op::Sweep => {
                c.drop_empty(c.dir);
                let Some(b) = c.half[c.dir].pop() else {
                    return bad("a sweep has no block to cross");
                };
                work.spend(SWEEP_STEPS as u64 / 10 + b.word.len() as u64)?;
                let v = cross(&cert.machine, &b.word, c.state, c.dir)?;
                c.push(1 - c.dir, v, b.count);
            }
            Op::Turn => {
                work.spend(80)?;
                let s = c.take_cell(&self.ctx, work)?;
                c.dir = 1 - c.dir;
                c.push(c.dir, vec![s], Count::constant(Int::new(1)));
            }
            Op::Rewrite(new) => {
                check_counts(new, &self.ctx)?;
                for side in [LEFT, RIGHT] {
                    let same = equal(&new[side], &c.half[side], side, c.blank[side], work)?;
                    need(same, "a rewrite is not equal to what is there")?;
                    work.spend(half_cost(&new[side]))?;
                }
                c.half = new.clone();
            }
            Op::Use(j, args, rest) => {
                let j = match j.to_u64() {
                    Some(j) if j < cert.lemmas.len() as u64 => j as usize,
                    _ => return bad("a use of a lemma that is not there"),
                };
                let lemma = &cert.lemmas[j];
                check_counts(rest, &self.ctx)?;
                check_args(args, &lemma.lowers, &self.ctx)?;
                need(c.state == lemma.from.state && c.dir == lemma.from.dir, "a lemma use: other state or direction")?;
                let value = |v: u8| Some(&args[v as usize]);
                if let Some(i) = me {
                    let rank: Vec<Count> = lemma.rank.iter().map(|r| r.put(&value)).collect();
                    check_descent(&self.rank, &rank, j < i, &self.ctx)?;
                }
                for side in [LEFT, RIGHT] {
                    if lemma.from.blank[side] {
                        need(c.blank[side], "a lemma use: the lemma's end is blank, the tape's is a frame edge")?;
                        need(rest[side].is_empty(), "a lemma use: a remainder beyond a blank end")?;
                    }
                }
                work.spend(lemma.from.cost() + lemma.to.cost() + half_cost(&rest[0]) + half_cost(&rest[1]))?;
                // the remainder is further from the head, so it comes first in the vector on both sides
                let lemmas = |conf: &Conf| {
                    let mut h = rest.clone();
                    for (h, inner) in h.iter_mut().zip(conf.put(&value).half) {
                        h.extend(inner);
                    }
                    h
                };
                let want = lemmas(&lemma.from);
                for side in [LEFT, RIGHT] {
                    let same = equal(&c.half[side], &want[side], side, c.blank[side], work)?;
                    need(same, "a lemma use does not fit the tape")?;
                }
                c.half = lemmas(&lemma.to);
                c.state = lemma.to.state;
                c.dir = lemma.to.dir;
                self.moved = true;
            }
            Op::Split(_) | Op::Done(_) => unreachable!("endings are handled by check_proof"),
        }
        Ok(())
    }

    /// The two places of a split on x [4.7].
    fn split(self, x: u8, work: &mut Work) -> Res<(Place, Place)> {
        let Some(bound) = self.ctx[x as usize].clone() else {
            return bad("a split on a variable that is not in the context");
        };
        work.spend(self.c.cost() + self.goal.as_ref().map_or(0, |g| g.cost()) + 1000)?;
        let mut second = self;
        second.ctx[x as usize] = Some(bound.add(&Int::new(1)));
        let at = Count::constant(bound);
        let value = |v: u8| if v == x { Some(&at) } else { None };
        let mut ctx = second.ctx.clone();
        ctx[x as usize] = None;
        let first = Place {
            ctx,
            c: second.c.put(&value),
            goal: second.goal.as_ref().map(|g| Rc::new(g.put(&value))),
            rank: Rc::new(second.rank.iter().map(|r| r.put(&value)).collect()),
            moved: second.moved,
        };
        Ok((first, second))
    }

    fn done(&self, args: &Option<Vec<Count>>, node: &Node, work: &mut Work) -> Res<()> {
        need(self.moved, "no step was certainly made")?;
        let goal = match (&self.goal, args) {
            (Some(goal), None) => goal.clone(),
            (None, Some(args)) => {
                check_args(args, &node.lowers, &self.ctx)?;
                work.spend(node.conf.cost())?;
                Rc::new(node.conf.put(&|v| Some(&args[v as usize])))
            }
            _ => unreachable!("the reader gives arguments in the node only"),
        };
        let (c, g) = (&self.c, &*goal);
        need(c.state == g.state && c.dir == g.dir, "done: other state or direction than the goal")?;
        need(c.blank == g.blank, "done: other ends than the goal")?;
        for side in [LEFT, RIGHT] {
            need(equal(&c.half[side], &g.half[side], side, c.blank[side], work)?, "done: not the goal")?;
        }
        Ok(())
    }
}

/// `me`: the lemma's number, None for the node. A branch that meets a limit is left, and the others still checked.
fn check_proof(cert: &Cert, me: Option<usize>) -> Res<()> {
    let (lowers, conf, goal, rank, proof) = match me {
        Some(i) => {
            let l = &cert.lemmas[i];
            (&l.lowers, &l.from, Some(Rc::new(l.to.clone())), l.rank.clone(), &l.proof)
        }
        None => (&cert.node.lowers, &cert.node.conf, None, vec![], &cert.node.proof),
    };
    let mut budget = WORK;
    let mut work = Work(budget);
    let mut limit = None;
    let mut waiting: Vec<Place> = vec![Place {
        ctx: context(lowers),
        c: conf.clone(),
        goal,
        rank: Rc::new(rank),
        moved: false,
    }];
    let mut i = 0;
    // each turn of this loop checks one straight piece: up to a Split, which leaves two places waiting, or to a Done
    while let Some(mut place) = waiting.pop() {
        let result = loop {
            match &proof[i] {
                Op::Done(args) => break place.done(args, &cert.node, &mut work),
                Op::Split(x) => {
                    break place.split(*x, &mut work).map(|(first, second)| {
                        waiting.push(second);
                        waiting.push(first);
                    })
                }
                op => {
                    if let Err(stop) = place.apply(op, cert, me, &mut work) {
                        break Err(stop);
                    }
                }
            }
            i += 1;
        };
        match result {
            Ok(()) => i += 1,
            Err(Stop::Limit(why)) => {
                limit = Some(why);
                // half as much for the other branches, so all of them together get less than twice WORK
                budget /= 2;
                work = Work(budget);
                // skip to behind the end of all that belongs to this place
                let mut ends = 1;
                while ends > 0 {
                    match proof[i] {
                        Op::Split(_) => ends += 1,
                        Op::Done(_) => ends -= 1,
                        _ => {}
                    }
                    i += 1;
                }
            }
            fault => return fault,
        }
    }
    assert!(i == proof.len());
    limit.map_or(Ok(()), |why| Err(Stop::Limit(why)))
}

// ---------------------------------------------------------------- the opening [5.3]

/// After the run: the cells, the head's index in them, the state.
fn run_blank(m: &Machine, steps: &Int) -> Res<(Vec<u8>, usize, u8)> {
    let steps = steps.to_u64().unwrap_or(u64::MAX);
    let mut tape = vec![0u8; 1024];
    let (mut at, mut q) = (512usize, 0u8);
    for _ in 0..steps.min(MAX_STEPS) {
        let Some((w, side, next)) = m.at(q, tape[at]) else {
            return bad("the machine halts within S steps");
        };
        tape[at] = w;
        q = next;
        if side == RIGHT {
            at += 1;
            if at == tape.len() {
                tape.resize(2 * at, 0);
            }
        } else {
            if at == 0 {
                let old = tape.len();
                let mut bigger = vec![0u8; 2 * old];
                bigger[old..].copy_from_slice(&tape);
                tape = bigger;
                at = old;
            }
            at -= 1;
        }
        if tape.len() > 2 * MAX_CELLS {
            return Err(Stop::Limit("the opening run visits too many cells for this program".into()));
        }
    }
    if steps > MAX_STEPS {
        return Err(Stop::Limit("S is more steps than this program runs".into()));
    }
    Ok((tape, at, q))
}

/// Is the half, with these values for the variables, the cells `cell(0), cell(1), ...` up to `length` and 0s after?
/// `length` counts no 0s at the far end. Counts of any size are no work: beyond the cells one copy tells all.
fn half_is(half: &Half, side: usize, values: &[Count], cell: &dyn Fn(usize) -> u8, length: usize) -> bool {
    let mut p = 0;
    for b in half.iter().rev() {
        let n = b.count.put(&|v| Some(&values[v as usize]));
        assert!(n.is_constant() && !n.c.neg);
        let enough = (length.saturating_sub(p) / b.word.len() + 2) as u64;
        for _ in 0..n.c.to_u64().unwrap_or(u64::MAX).min(enough) {
            for i in 0..b.word.len() {
                let s = if side == LEFT { b.word[b.word.len() - 1 - i] } else { b.word[i] };
                if s != if p < length { cell(p) } else { 0 } {
                    return false;
                }
                p += 1;
            }
        }
    }
    p >= length
}

fn check_opening(cert: &Cert) -> Res<()> {
    let node = &cert.node;
    need(cert.start.len() == node.lowers.len(), "start has the wrong number of values")?;
    need(cert.start.iter().zip(&node.lowers).all(|(s, low)| s.at_least(low)), "a start value is below its bound")?;
    let (tape, at, q) = run_blank(&cert.machine, &cert.steps)?;
    need(q == node.conf.state, "the opening ends in another state")?;
    let cut = if node.conf.dir == RIGHT { at } else { at + 1 };
    let values: Vec<Count> = cert.start.iter().map(|n| Count::constant(n.clone())).collect();
    let first = tape.iter().position(|&s| s != 0).unwrap_or(cut);
    let last = tape.iter().rposition(|&s| s != 0).map_or(cut, |i| i + 1);
    let left = half_is(&node.conf.half[LEFT], LEFT, &values, &|p| tape[cut - 1 - p], cut.saturating_sub(first));
    let right = half_is(&node.conf.half[RIGHT], RIGHT, &values, &|p| tape[cut + p], last.saturating_sub(cut));
    need(left && right, "the opening ends on another tape")
}

// ---------------------------------------------------------------- the whole line [5, 6]

fn check_statements(cert: &Cert) -> Res<()> {
    for l in &cert.lemmas {
        let ctx = context(&l.lowers);
        for r in &l.rank {
            need(r.uses_only(&ctx), "a rank uses a variable that is not in the context")?;
            need(r.entailed(&Int::new(0), &ctx), "a rank part is not entailed to be at least 0")?;
        }
        need(l.from.blank == l.to.blank, "a lemma's two configurations have different ends")?;
        check_counts(&l.from.half, &ctx)?;
        check_counts(&l.to.half, &ctx)?;
    }
    need(cert.node.conf.blank == [true, true], "the node has a frame edge")?;
    check_counts(&cert.node.conf.half, &context(&cert.node.lowers))
}

pub fn check_line(line: &[u8]) -> Res<()> {
    let cert = read_line(line)?;
    check_statements(&cert)?;
    let mut limit = Ok(());
    let mut note = |r: Res<()>, whose: &dyn Fn() -> String| match r {
        Err(Stop::Bad(why)) => bad(format!("{}: {}", whose(), why)),
        Err(Stop::Limit(why)) => {
            limit = Err(Stop::Limit(format!("{}: {}", whose(), why)));
            Ok(())
        }
        Ok(()) => Ok(()),
    };
    for i in 0..cert.lemmas.len() {
        note(check_proof(&cert, Some(i)), &|| format!("lemma {i}"))?;
    }
    note(check_proof(&cert, None), &|| "node".into())?;
    note(check_opening(&cert), &|| "opening".into())?;
    limit
}

fn main() -> std::io::Result<()> {
    let mut input = std::io::stdin().lock();
    let mut output = std::io::stdout().lock();
    let mut line = vec![];
    while input.read_until(b'\n', &mut line)? > 0 {
        if line.last() == Some(&b'\n') {
            line.pop();
        }
        match check_line(&line) {
            Ok(()) => writeln!(output, "ACCEPT")?,
            Err(Stop::Bad(why)) => writeln!(output, "REFUSE\t{why}")?,
            Err(Stop::Limit(why)) => writeln!(output, "LIMIT\t{why}")?,
        }
        output.flush()?;
        line.clear();
    }
    Ok(())
}
