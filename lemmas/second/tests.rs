//! Tests of second.rs. `sim`, `cells` and what builds on them are plain code of their own: they give meaning to the
//! parsed line without using the checker's equality, moves or substitution.
#[path = "second.rs"]
#[expect(dead_code, reason = "its main is not run here")]
mod second;
use second::*;
use std::fmt::Write;

const RIGHT_WALK: &str = "1RA---\tNONHALT_LEMMAS\t0\t0\t-\t0/(1:0+1x0|A>|-)/s1;.1+1x0.";

fn page() -> Vec<String> {
    include_str!("page.txt").lines().map(String::from).collect()
}
fn own() -> Vec<String> {
    include_str!("own.txt").lines().map(String::from).collect()
}
fn verdict(line: &str) -> &'static str {
    match check_line(line.as_bytes()) {
        Ok(()) => "ACCEPT",
        Err(Stop::Bad(_)) => "REFUSE",
        Err(Stop::Limit(_)) => "LIMIT",
    }
}
fn why(line: &str) -> String {
    format!("{:?}", check_line(line.as_bytes()))
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 20) % n as u64) as usize
    }
    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
}

// ------------------------------------------------------------ text

fn count_text(c: &Count) -> String {
    let int = |n: &Int| {
        let zero = Int::new(0);
        if n.at_least(&zero) { n.to_u64().unwrap().to_string() } else { format!("-{}", zero.add(&n.mul(&minus_one())).to_u64().unwrap()) }
    };
    let mut s = int(&c.c);
    for (v, a) in &c.terms {
        let t = int(a);
        write!(s, "{}{}x{}", if t.starts_with('-') { "" } else { "+" }, t, v).unwrap();
    }
    s
}
fn minus_one() -> Int {
    // the module has no public negative constructor: read one
    read_line(b"1RA---\tNONHALT_LEMMAS\t0\t0\t-\t0/(-|A>|-)/.-1.").map(|c| match &c.node.proof[0] {
        Op::Done(Some(a)) => a[0].c.clone(),
        _ => panic!(),
    }).unwrap()
}
fn half_text(h: &Half, side: usize) -> String {
    if h.is_empty() {
        return "-".into();
    }
    let mut parts: Vec<String> = h
        .iter()
        .map(|b| format!("{}:{}", b.word.iter().map(|s| s.to_string()).collect::<String>(), count_text(&b.count)))
        .collect();
    if side == RIGHT {
        parts.reverse();
    }
    parts.join(",")
}
fn conf_text(c: &Conf) -> String {
    let q = (b'A' + c.state) as char;
    let head = if c.dir == RIGHT { format!("{q}>") } else { format!("<{q}") };
    format!("{}{}|{}|{}{}", if c.blank[0] { '(' } else { '[' }, half_text(&c.half[0], 0), head, half_text(&c.half[1], 1), if c.blank[1] { ')' } else { ']' })
}
fn op_text(op: &Op) -> String {
    match op {
        Op::Step(n) => format!("s{};", n.to_u64().unwrap()),
        Op::Sweep => "w;".into(),
        Op::Turn => "f;".into(),
        Op::Rewrite(h) => format!("={}|{};", half_text(&h[0], 0), half_text(&h[1], 1)),
        Op::Use(j, a, h) => format!("u{}:{}@{}|{};", j.to_u64().unwrap(), args_text(a), half_text(&h[0], 0), half_text(&h[1], 1)),
        _ => panic!(),
    }
}
fn args_text(a: &[Count]) -> String {
    if a.is_empty() { "-".into() } else { a.iter().map(count_text).collect::<Vec<_>>().join(",") }
}

// ------------------------------------------------------------ meaning, by writing cells out

fn value(c: &Count, p: &[i64]) -> i64 {
    // through the text, so that the checker's own arithmetic is not what we test it with
    let t = count_text(c);
    let mut total = 0i64;
    let mut term = String::new();
    for ch in t.chars().chain("+".chars()) {
        if (ch == '+' || ch == '-') && !term.is_empty() {
            total += match term.split_once('x') {
                None => term.parse::<i64>().unwrap(),
                Some((a, v)) => a.parse::<i64>().unwrap() * p[v.parse::<usize>().unwrap()],
            };
            term.clear();
        }
        if ch != '+' {
            term.push(ch);
        }
    }
    total
}
/// The half's cells in tape order.
fn cells(h: &Half, side: usize, p: &[i64]) -> Vec<u8> {
    let mut out = vec![];
    let order: Vec<&Block> = if side == LEFT { h.iter().collect() } else { h.iter().rev().collect() };
    for b in order {
        let n = value(&b.count, p);
        assert!(n >= 0, "negative count");
        for _ in 0..n {
            out.extend(&b.word);
        }
    }
    out
}

#[derive(Debug, PartialEq)]
enum Sim { Reached, Halted, Unknown }

/// From P(p), with junk beyond frame edges, does the machine reach Q(p') with the same junk in the same place?
fn sim(m: &Machine, from: &Conf, p: &[i64], to: &Conf, p2: &[i64], rng: &mut Rng, max: usize) -> Sim {
    const M: usize = 1500;
    let (l, r) = (cells(&from.half[0], 0, p), cells(&from.half[1], 1, p));
    let (gl, gr) = (cells(&to.half[0], 0, p2), cells(&to.half[1], 1, p2));
    let mut tape = vec![0u8; 2 * M + l.len() + r.len()];
    let (a, b) = (M, M + l.len() + r.len()); // the edges
    tape[a..a + l.len()].copy_from_slice(&l);
    tape[a + l.len()..b].copy_from_slice(&r);
    let len = tape.len();
    let mut junk = |t: &mut [u8]| t.iter_mut().for_each(|c| *c = rng.below(m.k.min(10)) as u8);
    if !from.blank[0] { junk(&mut tape[..a]) }
    if !from.blank[1] { junk(&mut tape[b..]) }
    let first = tape.clone();
    // where the goal's cut must be
    let cut_l = a + gl.len();
    if !from.blank[0] && !from.blank[1] && cut_l + gr.len() != b { return Sim::Unknown }
    let cut_r = b as i64 - gr.len() as i64;
    let (mut at, mut q) = (if from.dir == RIGHT { a + l.len() } else { a + l.len() - 1 }, from.state);
    for _ in 0..max {
        let Some((w, side, next)) = m.at(q, tape[at]) else { return Sim::Halted };
        tape[at] = w;
        q = next;
        if at < 5 || at + 5 > len { return Sim::Unknown }
        at = if side == RIGHT { at + 1 } else { at - 1 };
        if q != to.state { continue }
        let cut = if to.dir == RIGHT { at } else { at + 1 };
        if !from.blank[0] && cut != cut_l { continue }
        if from.blank[0] && !from.blank[1] && cut as i64 != cut_r { continue }
        // the whole tape must be as wanted
        if cut < gl.len() || cut + gr.len() > len { continue }
        let (ga, gb) = (cut - gl.len(), cut + gr.len());
        let ok = tape[ga..cut] == gl[..] && tape[cut..gb] == gr[..]
            && (0..ga).all(|i| tape[i] == if from.blank[0] { 0 } else { first[i] })
            && (gb..len).all(|i| tape[i] == if from.blank[1] { 0 } else { first[i] });
        if ok { return Sim::Reached }
    }
    Sim::Unknown
}

fn points(lowers: &[Int], span: i64) -> Vec<Vec<i64>> {
    let mut out = vec![vec![]];
    for l in lowers {
        let l = l.to_u64().unwrap().min(1 << 40) as i64;
        out = out.into_iter().flat_map(|p: Vec<i64>| (l..l + span).map(move |x| [p.clone(), vec![x]].concat())).collect();
    }
    out
}

/// The values the node's ending gives on the branch of point p.
fn node_args(n: &Node, p: &[i64]) -> Vec<i64> {
    let mut bound: Vec<i64> = n.lowers.iter().map(|l| l.to_u64().unwrap() as i64).collect();
    let mut i = 0;
    loop {
        match &n.proof[i] {
            Op::Done(a) => return a.as_ref().unwrap().iter().map(|c| value(c, p)).collect(),
            Op::Split(x) if p[*x as usize] > bound[*x as usize] => {
                bound[*x as usize] += 1;
                let mut ends = 1;
                while ends > 0 {
                    i += 1;
                    match n.proof[i] { Op::Split(_) => ends += 1, Op::Done(_) => ends -= 1, _ => {} }
                }
            }
            _ => {}
        }
        i += 1;
    }
}

/// Simulates every lemma and the node at small points. Returns (reached, unknown); panics on a halt.
fn confirm(line: &str, rng: &mut Rng, max: usize) -> (usize, usize) {
    let c = read_line(line.as_bytes()).unwrap();
    let (mut yes, mut unknown) = (0, 0);
    let big = |c: &Conf, p: &[i64]| c.half.iter().flatten().map(|b| value(&b.count, p) * b.word.len() as i64).sum::<i64>() > 1000;
    let mut one = |f: &Conf, p: &[i64], t: &Conf, p2: &[i64]| {
        if big(f, p) || big(t, p2) { return }
        match sim(&c.machine, f, p, t, p2, rng, max) {
            Sim::Reached => yes += 1,
            Sim::Unknown => unknown += 1,
            Sim::Halted => panic!("FALSE CLAIM (halts) at {p:?}: {line}"),
        }
    };
    let span = |n: usize| if n > 2 { 2 } else { 3 };
    for l in &c.lemmas {
        for p in points(&l.lowers, span(l.lowers.len())) { one(&l.from, &p, &l.to, &p) }
    }
    for p in points(&c.node.lowers, span(c.node.lowers.len())) {
        let p2 = node_args(&c.node, &p);
        one(&c.node.conf, &p, &c.node.conf, &p2);
    }
    (yes, unknown)
}

fn long_run(line: &str) {
    let c = read_line(line.as_bytes()).unwrap();
    let mut t = vec![0u8; 40_000];
    let (mut at, mut q) = (20_000usize, 0u8);
    for _ in 0..19_000 {
        let (w, side, n) = c.machine.at(q, t[at]).unwrap_or_else(|| panic!("ACCEPTED A HALTING MACHINE {line}"));
        t[at] = w; q = n;
        at = if side == RIGHT { at + 1 } else { at - 1 };
    }
}

// ------------------------------------------------------------ fixed lines

#[test]
fn the_pages_examples_and_own_lines() {
    let mut rng = Rng(5);
    for l in page().iter().chain(&own()) {
        assert_eq!(why(l), "Ok(())", "{l}");
        long_run(l);
        let (yes, unknown) = confirm(l, &mut rng, 3_000_000);
        assert!(yes > 0 && unknown == 0, "{yes} {unknown} {l}");
    }
}

#[test]
fn the_pages_refusals_and_every_reason() {
    let p = page();
    let swap = |i: usize, a: &str, b: &str| { assert!(p[i].contains(a), "{a}"); p[i].replacen(a, b, 1) };
    let r2 = "2+2x0+2x1,1+2x1/";
    let cases = vec![
        (swap(0, "s1;.1+1x0.", "f;f;.0+1x0."), "no step"),
        (swap(1, "\t0/(", "\t1/("), "start value"),
        (swap(2, r2, "2+2x0+2x1/"), "same rank"),
        (swap(2, "?x1{s1;=1:1,3:0+2x0|1:1;w;s1;=3:1|1:1+2x0;w;.}{u1:0+1x0,0+1x1@-|2:1;u0:0+1x0+1x1,0@-|-;.}", "s1;=1:1,3:0+2x0|1:1;w;s1;=3:1|1:1+2x0;w;."), "may be empty"),
        (swap(2, "&0,1/", "&0,0/"), "may be empty"),
        (swap(3, "405519", "405518"), "opening"),
        (swap(3, "1,0+1x0/(", "1/("), "same rank"),
        (swap(0, "1RA---", "1RB---"), "Bad"),
        (swap(0, ".1+1x0.", ".2+1x0."), "not the goal"),
        (swap(0, ".1+1x0.", ".1+1x1."), "not in the context"),
        (swap(0, ".1+1x0.", ".-."), "number of arguments"),
        (swap(0, ".1+1x0.", ".-1+1x0."), "lower bound"),
        (swap(0, "|-)", "|-]"), "frame edge"),
        (swap(0, "s1;", "w;s1;"), "no block"),
        (swap(0, "s1;", "s1;=1:1+1x0|0:0-1x0;"), "at least 0"),
        (swap(0, "s1;", "s1;=1:2+1x0|-;"), "rewrite"),
        (swap(0, "s1;", "s1;u0:-@-|-;"), "not there"),
        (swap(0, "s1;", "s1;u99999999999999999999999999:-@-|-;"), "not there"),
        (swap(0, "s1;.1+1x0.", "s1;?x1{.1+1x0.}{.1+1x0.}"), "split"),
        (swap(0, "s1;.1+1x0.", "s1;?x0{.1+1x0.}{.1+1x0.}"), "not in the context"),
        (swap(0, "s1;.1+1x0.", "s1;?x0{?x0{.1.}{.1.}}{.1+1x0.}"), "split"),
        (swap(0, "\t0\t0\t", "\t0\t1\t"), "opening"),
        (swap(0, "\t0\t0\t", "\t0\t-\t"), "start has"),
        (swap(0, "\t0\t0\t", "\t0\t0,0\t"), "start has"),
        (swap(0, "|A>|", "|AA>|"), "syntax"),
        (swap(0, "s1;", "s0;"), "syntax"),
        (swap(0, "s1;", "s01;"), "syntax"),
        (swap(0, "1:0+1x0|A>", "1:0+x0|A>"), "syntax"),
        (swap(0, "1:0+1x0|A>", "1:-0+1x0|A>"), "syntax"),
        (swap(0, "1:0+1x0|A>", "1:0+1x0+1x0|A>"), "increase"),
        (swap(0, "1:0+1x0|A>", "2:0+1x0|A>"), "symbol"),
        (swap(0, "1:0+1x0|A>", "1:0+1x1|A>"), "not in the context"),
        (swap(0, "0/(", "0,0,0,0,0,0,0,0,0,0,0/("), "ten"),
        (format!("{RIGHT_WALK} "), "syntax"),
        (format!("{RIGHT_WALK}\t"), "6 fields"),
        (format!("{RIGHT_WALK}\r"), "byte"),
        (String::new(), "kind"),
        (swap(0, "1RA---", "1RA---_1RA"), "different lengths"),
        (swap(0, "1RA---", "1RA--"), "3k"),
        (swap(0, "1RA---", "2RA---"), "symbol"),
        (swap(0, "\t-\t", "\t0/-1/[-|A>|-]/[-|A>|-]/s1;.\t"), "rank"),
        (swap(0, "\t-\t", "\t0/0,0,0,0,0/[-|A>|-]/[-|A>|-]/s1;.\t"), "four"),
        (swap(0, "\t-\t", "\t0/-/[-|A>|-]/[-|A>|-]/s1;.\t"), "syntax"),
        (swap(0, "\t-\t", "\t0/0/[-|A>|-]/[-|A>|-)/s1;.\t"), "different ends"),
        (swap(0, "\t-\t", "\t0/0/[-|A>|-]/[-|A>|-]/s1;.\t"), "frame edge"),
        // a lemma with itself as its only reason
        (swap(0, "\t-\t", "\t0/0+1x0/[-|A>|0:1]/[1:1|A>|-]/u0:0+1x0@-|-;.\t"), "same rank"),
        // a lemma about a blank end used at a frame edge, and with a remainder beyond it
        (swap(0, "\t-\t", "\t-/0/[-|A>|-)/[1:1|A>|-)/s1;.&-/1/[-|A>|-]/[1:1|A>|-]/u0:-@-|-;.\t"), "frame edge"),
        (swap(0, "\t-\t", "\t-/0/[-|A>|-)/[1:1|A>|-)/s1;.&-/1/[-|A>|1:1)/[1:1|A>|1:1)/u0:-@-|1:1;.\t"), "remainder"),
    ];
    for (l, reason) in cases {
        let w = why(&l);
        assert!(w.contains("Bad") && w.contains(reason), "wanted {reason:?}, got {w}: {l}");
    }
    // `first` of a split has the constant everywhere, also in the goal; frame right end met by a blank tape
    let good = [
        swap(0, "s1;.1+1x0.", "s1;?x0{.1.}{.1+1x0.}"),
        swap(0, "\t-\t", "\t-/0/[-|A>|0:1]/[1:1|A>|-]/s1;.&-/1/[-|A>|-)/[1:1|A>|-)/u0:-@-|-;.\t"),
        swap(0, "\t0\t0\t", "\t7\t7\t"),
        swap(0, "1RA---", "1RA---_---1RA_1RZ1LQ"),
        swap(0, "s1;", "=1:0+1x0|0:99999999999999999999999999999999;s1;"),
    ];
    for l in &good[..4] { assert_eq!(why(l), "Ok(())", "{l}") }
    assert_eq!(verdict(&good[4]), "LIMIT");
}

#[test]
fn limits_big_numbers_and_depth() {
    let l = RIGHT_WALK;
    // a fault wins over a limit, whichever comes first
    let huge = "9".repeat(60);
    assert_eq!(verdict(&l.replace("s1;", &format!("s{huge};"))), "LIMIT");
    assert_eq!(verdict(&l.replace("s1;", &format!("s{huge};")).replace("\t0\t0\t", "\t1\t0\t")), "REFUSE");
    assert_eq!(verdict(&l.replace("s1;.1+1x0.", &format!("s1;?x0{{s{huge};.1.}}{{.2+1x0.}}"))), "REFUSE");
    assert_eq!(verdict(&l.replace("s1;.1+1x0.", &format!("s1;?x0{{s{huge};?x9{{.1.}}{{.1.}}}}{{.1+1x0.}}"))), "LIMIT");
    assert_eq!(verdict(&l.replace("1RA---", "1RB---_1RC---").replace("\t0\t0\t", &format!("\t{huge}\t0\t"))), "REFUSE");
    // big numbers are only numbers: a node at x with a huge start, a huge bound
    assert_eq!(verdict(&l.replace("\t0\t0\t", &format!("\t0\t{huge}\t"))), "REFUSE");
    let zeros = l.replace("1RA", "0RA").replace("1:0+1x0", "0:0+1x0");
    assert_eq!(why(&zeros.replace("\t0\t0\t", &format!("\t0\t{huge}\t"))), "Ok(())");
    assert_eq!(why(&zeros.replace("\t0/", &format!("\t{huge}/")).replace("\t0\t0\t", &format!("\t0\t{huge}\t"))), "Ok(())");
    // rank arithmetic beyond 128 bits, off by one
    let big = "340282366920938463463374607431768211456";
    let lemma = |r: &str| l.replace("\t-\t", &format!("\t-/5/[-|A>|0:1]/[1:1|A>|-]/s1;.&0/{big}+{big}x0/[-|A>|0:1]/[1:1|A>|-]/s1;.&0/{r}+{big}x0/[-|A>|0:1]/[1:1|A>|-]/u1:0+1x0@-|-;.\t"));
    assert_eq!(why(&lemma(big)), "Ok(())"); // same rank, earlier lemma
    assert_eq!(verdict(&lemma("340282366920938463463374607431768211455")), "REFUSE");
    // splits 100,000 deep, on either side
    let n = 100_000;
    let deep = format!("s1;{}{}.1+1x0.{}", "", "?x0{.1.}{".repeat(1), "}");
    assert_eq!(verdict(&l.replace("s1;.1+1x0.", &deep)), "ACCEPT");
    let mut t = String::from("s1;");
    for i in 0..n { write!(t, "?x1{{.1+1x0,{}.}}{{", i % 7).unwrap() }
    t += ".1+1x0,0.";
    t += &"}".repeat(n);
    let two = l.replace("\t0\t0\t", "\t0\t0,0\t").replace("\t0/", "\t0,0/");
    assert_eq!(why(&two.replace("s1;.1+1x0.", &t)), "Ok(())");
    let t = format!("s1;{}{}", "?x0{".repeat(n), format!(".1.{}{{", "}").repeat(n));
    assert_eq!(verdict(&l.replace("s1;.1+1x0.", &t)), "REFUSE");
}

// ------------------------------------------------------------ equality

fn count(c: i64, terms: &[(u8, i64)]) -> Count {
    Count { c: Int::new(c as u32), terms: terms.iter().filter(|t| t.1 != 0).map(|t| (t.0, Int::new(t.1 as u32))).collect() }
}
fn random_count(rng: &mut Rng) -> Count {
    let c = rng.below(4) as i64;
    match rng.below(5) {
        0 | 1 => count(c, &[]),
        2 | 3 => { let v = rng.below(2) as u8; count(c, &[(v, 1 + rng.below(2) as i64)]) }
        _ => count(c, &[(0, 1), (1, 1 + rng.below(2) as i64)]),
    }
}
fn random_half(rng: &mut Rng, max: usize, k: usize) -> Half {
    (0..rng.below(max + 1))
        .map(|_| Block { word: (0..1 + rng.below(3)).map(|_| rng.below(k) as u8).collect(), count: random_count(rng) })
        .collect()
}
/// A vector of blocks in tape order changed into another that stands for the same cells.
fn reshape(h: &mut Vec<Block>, rng: &mut Rng) {
    if h.is_empty() { return }
    let i = rng.below(h.len());
    let b = h[i].clone();
    let one = count(1, &[]);
    let less = |c: &Count| { // c - 1 when the constant allows it
        let v = c.c.to_u64()?;
        (v > 0).then(|| Count { c: Int::new(v as u32 - 1), terms: c.terms.clone() })
    };
    match rng.below(7) {
        0 => if let Some(c) = less(&b.count) { // w^(e) = w w^(e-1) or w^(e-1) w
            h[i].count = c;
            h.insert(i + rng.below(2), Block { word: b.word, count: one });
        },
        1 => if !b.count.is_constant() { // w^(c+ax..) = w^c w^(ax..)
            h[i].count.c = Int::new(0);
            h.insert(i + rng.below(2), Block { word: b.word, count: Count::constant(b.count.c) });
        },
        2 => if b.count.terms.len() == 2 {
            h[i].count.terms.pop();
            h.insert(i + rng.below(2), Block { word: b.word, count: Count { c: Int::new(0), terms: vec![b.count.terms[1].clone()] } });
        },
        3 => if b.count == one && b.word.len() > 1 { // cut a word
            let at = 1 + rng.below(b.word.len() - 1);
            h[i].word = b.word[..at].to_vec();
            h.insert(i + 1, Block { word: b.word[at..].to_vec(), count: one });
        },
        4 => if i + 1 < h.len() && h[i + 1].count == one { // (ab)^e a = a (ba)^e
            let mut j = 0;
            while j < h[i + 1].word.len() && h[i + 1].word[j] == b.word[j % b.word.len()] { j += 1 }
            if j == h[i + 1].word.len() {
                h.swap(i, i + 1);
                let n = b.word.len();
                h[i + 1].word.rotate_left(j % n);
            }
        },
        5 => if b.count == one && i + 1 < h.len() { // a (ba)^e = (ab)^e a
            let u = h[i + 1].word.clone();
            let (n, m) = (b.word.len(), u.len());
            if (0..n).all(|j| b.word[n - 1 - j] == u[m - 1 - j % m]) {
                h.swap(i, i + 1);
                h[i].word.rotate_right(n % m);
            }
        },
        _ => if i + 1 < h.len() && h[i + 1].word == b.word { // merge
            h[i].count = b.count.plus(&h[i + 1].count);
            h.remove(i + 1);
        } else if b.count.is_constant() && b.count.c.to_u64() == Some(2) {
            h[i] = Block { word: [b.word.clone(), b.word].concat(), count: one };
        } else if b.count.terms.iter().chain([&(0, b.count.c.clone())]).all(|t| t.1.to_u64().map_or(false, |n| n % 2 == 0)) {
            let half = |n: &Int| Int::new(n.to_u64().unwrap() as u32 / 2);
            h[i] = Block { word: [b.word.clone(), b.word].concat(), count: Count { c: half(&b.count.c), terms: b.count.terms.iter().map(|t| (t.0, half(&t.1))).collect() } };
        },
    }
}
fn to_order(mut h: Vec<Block>, side: usize) -> Half {
    if side == RIGHT { h.reverse() }
    h
}

#[test]
fn equality_against_cells() {
    let mut rng = Rng(0x1234_5678_9abc);
    let (mut same, mut other) = (0, 0);
    let grid: Vec<Vec<i64>> = [(0, 0), (1, 0), (0, 1), (2, 1), (3, 5), (9, 13), (14, 9), (23, 17), (17, 24), (19, 19), (31, 22)]
        .iter().map(|p| vec![p.0, p.1]).collect();
    for round in 0..1_500_000 {
        let k = if rng.chance(70) { 2 } else { 3 };
        let a = random_half(&mut rng, 4, k); // in tape order
        let mut b = if rng.chance(15) { random_half(&mut rng, 4, k) } else { a.clone() };
        for _ in 0..rng.below(12) { reshape(&mut b, &mut rng) }
        if rng.chance(35) && !b.is_empty() { // damage
            let i = rng.below(b.len());
            match rng.below(4) {
                0 => b[i].count = random_count(&mut rng),
                1 => { let j = rng.below(b[i].word.len()); b[i].word[j] = rng.below(k) as u8 }
                2 => { b.remove(i); }
                _ => b.insert(i, Block { word: vec![rng.below(2) as u8], count: random_count(&mut rng) }),
            }
        }
        let side = rng.below(2);
        let blank = rng.chance(50);
        if blank && rng.chance(30) {
            let zero = Block { word: vec![0], count: random_count(&mut rng) };
            if side == RIGHT { b.push(zero) } else { b.insert(0, zero) }
        }
        let (a, b) = (to_order(a, side), to_order(b, side));
        let said = equal(&a, &b, side, blank, &mut Work(1_000_000)).unwrap();
        assert_eq!(said, equal(&b, &a, side, blank, &mut Work(1_000_000)).unwrap());
        let at = |h: &Half, p: &[i64]| {
            let mut c = cells(h, side, p);
            if side == LEFT { c.reverse() }
            while blank && c.last() == Some(&0) { c.pop(); }
            c
        };
        let truth = grid.iter().all(|p| at(&a, p) == at(&b, p));
        assert_eq!(said, truth, "round {round} side {side} blank {blank} {} / {}", half_text(&a, side), half_text(&b, side));
        if said { same += 1 } else { other += 1 }
    }
    println!("equal {same}, not {other}");
    assert!(same > 100_000 && other > 100_000);
}

#[test]
fn the_pages_table_of_equal_halves() {
    let half = |t: &str| read_line(format!("1RA------\tNONHALT_LEMMAS\t0\t0\t-\t0/(-|A>|{t})/.-.").as_bytes()).unwrap().node.conf.half[1].clone();
    for (a, b, on_blank, on_frame) in [
        ("1:0+1x0,1:1", "1:1+1x0", true, true),
        ("11:0+1x0", "1:0+2x0", true, true),
        ("10:0+1x0,1:1", "1:1,01:0+1x0", true, true),
        ("1:74+1x0,1:1,2:1,12:72+1x0", "1:74+1x0,12:73+1x0", true, true),
        ("10:1+1x0", "10:0+1x0,1:1", true, false),
        ("1:0+1x0", "1:0+1x1", false, false),
        ("1:0+1x0,2:1", "1:5,2:1", false, false),
    ] {
        let eq = |blank| equal(&half(a), &half(b), RIGHT, blank, &mut Work(10_000)).unwrap();
        assert_eq!((eq(true), eq(false)), (on_blank, on_frame), "{a} {b}");
    }
}

// ------------------------------------------------------------ random proofs that the checker accepts, simulated

fn context_of(lowers: &[Int]) -> Context { std::array::from_fn(|i| lowers.get(i).cloned()) }

/// A line whose state A walks right for ever and whose lemmas are about the other, random, states.
fn random_line(rng: &mut Rng, uses: &mut usize) -> String {
    let k = 2 + rng.below(2);
    let states = 2 + rng.below(3);
    let mut machine = (0..k).map(|_| "1RA").collect::<String>();
    for _ in 1..states {
        machine.push('_');
        for _ in 0..k {
            if rng.chance(8) { machine += "---" } else {
                write!(machine, "{}{}{}", rng.below(k), ["L", "R"][rng.below(2)], (b'A' + rng.below(states) as u8) as char).unwrap();
            }
        }
    }
    let node = "0/(1:0+1x0|A>|-)/s1;.1+1x0.";
    let mut texts: Vec<String> = vec![];
    for _ in 0..1 + rng.below(3) {
        let i = texts.len();
        let field = if texts.is_empty() { "-".to_string() } else { texts.join("&") };
        let cert = read_line(format!("{machine}\tNONHALT_LEMMAS\t0\t0\t{field}\t{node}").as_bytes()).unwrap();
        let lowers: Vec<Int> = (0..2).map(|_| Int::new(rng.below(3) as u32)).collect();
        let ctx = context_of(&lowers);
        let mut conf = Conf {
            half: [random_half(rng, 3, k), random_half(rng, 3, k)],
            blank: [rng.chance(30), rng.chance(30)],
            state: 1 + rng.below(states - 1) as u8,
            dir: rng.below(2),
        };
        let mut planned = None;
        if i > 0 && rng.chance(70) { // start where an earlier lemma applies, in a frame
            let j = rng.below(i);
            let l = &cert.lemmas[j];
            let args: Vec<Count> = l.lowers.iter().map(|b| random_count(rng).plus(&Count::constant(b.clone()))).collect();
            let inner = l.from.put(&|v| Some(&args[v as usize]));
            let mut rest = [random_half(rng, 2, k), random_half(rng, 2, k)];
            for s in 0..2 {
                if l.from.blank[s] { rest[s].clear(); conf.blank[s] = true }
                conf.half[s] = [rest[s].clone(), inner.half[s].clone()].concat();
            }
            (conf.state, conf.dir) = (inner.state, inner.dir);
            planned = Some(Op::Use(Int::new(j as u32), args, rest));
        }
        let mut place = Place { ctx, c: conf.clone(), goal: None, rank: std::rc::Rc::new(vec![count(9, &[])]), moved: false };
        let mut ops = String::new();
        let mut made = 0;
        for _ in 0..25 {
            let op = match rng.below(8) {
                0..=2 => Op::Step(Int::new(1 + rng.below(2) as u32)),
                3 | 4 => Op::Sweep,
                5 => Op::Turn,
                _ => {
                    let mut h = place.c.half.clone();
                    for s in 0..2 {
                        let mut t = to_order(h[s].clone(), s);
                        for _ in 0..4 { reshape(&mut t, rng) }
                        h[s] = to_order(t, s);
                    }
                    Op::Rewrite(h)
                }
            };
            let op = if planned.is_some() && rng.chance(60) { planned.take().unwrap() } else { op };
            let mut next = place.clone();
            if next.apply(&op, &cert, Some(i), &mut Work(1_000_000)).is_ok() {
                if matches!(op, Op::Use(..)) { *uses += 1 }
                place = next;
                ops += &op_text(&op);
                made += 1;
            }
            if made > 12 { break }
        }
        if !place.moved { continue }
        let bounds = |l: &[Int]| l.iter().map(|n| n.to_u64().unwrap().to_string()).collect::<Vec<_>>().join(",");
        let end = if rng.chance(30) { "?x1{.}{.}" } else { "." };
        texts.push(format!("{}/9/{}/{}/{ops}{end}", bounds(&lowers), conf_text(&conf), conf_text(&place.c)));
    }
    let field = if texts.is_empty() { "-".to_string() } else { texts.join("&") };
    format!("{machine}\tNONHALT_LEMMAS\t0\t0\t{field}\t{node}")
}

fn damage(line: &str, rng: &mut Rng) -> String {
    let mut b = line.as_bytes().to_vec();
    let alphabet = b"0123456789012-+x,:|;/{}[]()<>ABCLRswfu=?.@&";
    for _ in 0..1 + rng.below(2) {
        let i = rng.below(b.len());
        match rng.below(6) {
            0 => { b.remove(i); }
            1 => b.insert(i, alphabet[rng.below(alphabet.len())]),
            2 => { // a piece out, or doubled
                let j = (i + 1 + rng.below(8)).min(b.len());
                let piece: Vec<u8> = b[i..j].to_vec();
                if rng.chance(50) { b.drain(i..j); } else { b.splice(i..i, piece); }
            }
            _ => b[i] = match b[i] {
                b'0'..=b'9' => b'0' + rng.below(4) as u8,
                b'A'..=b'D' => b'A' + rng.below(4) as u8,
                b'L' => b'R', b'R' => b'L',
                b'(' => b'[', b')' => b']', b'[' => b'(', b']' => b')',
                b'+' => b'-',
                b's' | b'w' | b'f' => b"swf"[rng.below(3)],
                _ => alphabet[rng.below(alphabet.len())],
            },
        }
    }
    String::from_utf8(b).unwrap()
}

#[test]
fn random_proofs_against_the_simulator() {
    let mut rng = Rng(0xfeed_beef_77);
    let (mut lines, mut yes, mut unknown, mut uses, mut still, mut tried) = (0, 0, 0, 0, 0, 0);
    for _ in 0..40_000 {
        let l = random_line(&mut rng, &mut uses);
        let w = why(&l);
        assert_eq!(w, "Ok(())", "{l}");
        lines += 1;
        let (y, u) = confirm(&l, &mut rng, 100_000);
        yes += y; unknown += u;
        assert!(u == 0, "not confirmed: {l}");
        for _ in 0..20 {
            let d = damage(&l, &mut rng);
            tried += 1;
            if d != l && verdict(&d) == "ACCEPT" {
                still += 1;
                long_run(&d);
                let (_, u) = confirm(&d, &mut rng, 100_000);
                assert!(u == 0, "not confirmed: {d}\nfrom {l}");
            }
        }
    }
    println!("{lines} lines, {uses} lemma uses, {yes} runs confirmed, {unknown} not; damaged {tried}, still accepted {still}");
}

#[test]
fn damaged_page_lines() {
    let mut rng = Rng(0xabcdef12345);
    let (mut tried, mut still, mut yes) = (0, 0, 0);
    let lines: Vec<String> = page().into_iter().chain(own()).collect();
    for l in &lines {
        // the long opening of 7.4 costs 1 ms a line, so fewer of those
        for _ in 0..if l.contains("405519") { 60_000 } else { 400_000 } {
            let d = damage(l, &mut rng);
            tried += 1;
            if d != *l && verdict(&d) == "ACCEPT" {
                still += 1;
                long_run(&d);
                let (y, u) = confirm(&d, &mut rng, 300_000);
                yes += y;
                if u > 0 { println!("not confirmed at {u} points: {d}") }
            }
        }
    }
    println!("damaged {tried}, still accepted {still}, runs confirmed {yes}");
}

#[test]
fn numbers_against_i128() {
    let mut rng = Rng(99);
    let mk = |n: u64| Int::new((n >> 32) as u32).mul(&Int::new(1 << 31)).mul(&Int::new(2)).add(&Int::new(n as u32));
    let minus = minus_one();
    for _ in 0..300_000 {
        let mut n = || { let bits = rng.below(63); ((rng.below(1 << 31) as u64) << 31 | rng.below(1 << 31) as u64) >> bits };
        let (a, b, c) = (n(), n(), n());
        let (x, y, z) = (mk(a), mk(b), mk(c));
        assert_eq!(x.to_u64(), Some(a));
        assert_eq!(x.at_least(&y), a >= b);
        assert_eq!(y.mul(&minus).at_least(&x.mul(&minus)), a >= b);
        // a*b - c against i128
        let t = a as i128 * b as i128 - c as i128;
        let v = x.mul(&y).add(&z.mul(&minus));
        assert_eq!(v.at_least(&Int::new(0)), t >= 0);
        let back = v.add(&z);
        assert!(back == x.mul(&y));
        let (hi, lo) = ((a as u128 * b as u128 / 1_000_000_007) as u128, (a as u128 * b as u128 % 1_000_000_007) as u32);
        if hi < 1 << 64 { assert!(mk(hi as u64).mul(&Int::new(1_000_000_007)).add(&Int::new(lo)) == x.mul(&y)) }
    }
}

#[test]
fn descent_is_descent_at_every_point() {
    let mut rng = Rng(4242);
    let (mut yes, mut no) = (0, 0);
    for _ in 0..400_000 {
        let lowers: Vec<Int> = (0..2).map(|_| Int::new(rng.below(3) as u32)).collect();
        let mut rank = || (0..1 + rng.below(4)).map(|_| random_count(&mut rng)).collect::<Vec<_>>();
        let (m, r) = (rank(), rank());
        let below = r.len() % 2 == 0;
        if check_descent(&m, &r, below, &context_of(&lowers)).is_err() { no += 1; continue }
        yes += 1;
        for p in points(&lowers, 5) {
            let at = |c: &[Count]| { let mut v: Vec<i64> = c.iter().map(|c| value(c, &p)).collect(); v.resize(4, 0); v };
            assert!((at(&r), !below as u8) < (at(&m), 1), "{m:?} {r:?} {p:?}");
        }
    }
    println!("descents {yes}, refused {no}");
    assert!(yes > 10_000);
}

#[test]
fn a_sweep_of_exactly_ten_thousand_steps() {
    for (n, want) in [(9_999, "ACCEPT"), (10_000, "ACCEPT"), (10_001, "REFUSE")] {
        let w = "1".repeat(n);
        let lemma = format!("0/0/[-|B>|1:1,{w}:0+1x0]/[1:1,{w}:0+1x0|B>|-]/s1;w;.");
        assert_eq!(verdict(&page()[1].replace("\t-\t", &format!("\t{lemma}\t"))), want, "{n}");
    }
}

#[test]
fn claims_that_lean_on_themselves_are_refused() {
    // false or empty claims whose only proof is a circle of uses; the machine's state A halts at once on a 1
    for lemmas in [
        "-/0/[-|A>|1:1]/[1:1|A>|-]/u0:-@-|-;.",
        "-/0/[-|A>|1:1]/[1:1|A>|-]/u1:-@-|-;.&-/0/[-|A>|1:1]/[1:1|A>|-]/u0:-@-|-;.",
        "0/0+1x0/[-|A>|1:1]/[1:1|A>|-]/?x0{u0:0@-|-;.}{u0:-1+1x0@-|-;.}",
        "1/0+1x0/[-|A>|1:1]/[1:1|A>|-]/u0:-1+1x0@-|-;.",
        "0,0/0+1x0,0+1x1/[-|A>|1:1]/[1:1|A>|-]/?x0{?x1{u0:0,0@-|-;.}{u0:0,-1+1x1@-|-;.}}{u0:-1+1x0,7+3x1@-|-;.}",
        "0/0+1x0/[-|A>|1:1]/[1:1|A>|-]/?x0{.}{u0:-1+1x0@-|-;.}",
    ] {
        let l = RIGHT_WALK.replace("\t-\t", &format!("\t{lemmas}\t"));
        let w = why(&l);
        assert!(w.contains("Bad(\"lemma"), "{w} {l}");
    }
}

#[test]
fn the_protocol() {
    use std::process::{Command, Stdio};
    let mut child = Command::new(env!("CARGO_BIN_EXE_second")).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    let mut text = vec![];
    for l in page() { text.extend(l.as_bytes()); text.push(b'\n') }
    text.extend(b"\n\xff\x00\t\n1RA---\tHALT\t3\n");
    text.extend(RIGHT_WALK.replace("s1;", "s99999999999999999999;").as_bytes());
    text.push(b'\n');
    text.extend(RIGHT_WALK.as_bytes()); // no \n at the end
    std::io::Write::write_all(child.stdin.as_mut().unwrap(), &text).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success());
    let out = String::from_utf8(out.stdout).unwrap();
    let words: Vec<&str> = out.lines().map(|l| l.split('\t').next().unwrap()).collect();
    assert_eq!(words, ["ACCEPT", "ACCEPT", "ACCEPT", "ACCEPT", "REFUSE", "REFUSE", "REFUSE", "LIMIT", "ACCEPT"]);
}
