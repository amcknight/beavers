//! Runs the FAR search on a list of machines, one text a line on standard input, and writes one line a machine
//! in the same order: `text NONHALT_FAR side n table e` (tab separated) or `text UNKNOWN`.
//!
//! Written for this release, 2026-12-30. The producer's own command (`bbi9 decide LIST`) tries its other
//! deciders before FAR, and those are not published here. On the BB(2,6) list they decided nothing, so this
//! program's answers on that list should be the producer's. Every line is the same for any number of threads:
//! the search is bounded by counted nodes, never by time.

use std::io::{self, BufRead, Write};

use rayon::prelude::*;

use bbi9_far::far::search;
use bbi9_far::machine::Machine;
use bbi9_far::shape::{boxed, text};

/// The lines decided at a time, the chunk size of the 2026-11-17 run.
const CHUNK: usize = 2000;

const USAGE: &str = "usage: far [--max-n N] [--budget NODES] [--threads J] < list.txt > out.tsv
  --max-n N        try automata of 1 to N states, at most 10 (default 10)
  --budget NODES   search nodes spent on one machine at most (default 1000000)
  --threads J      worker threads (default: all)";

/// The producer's `decide::line_text`, copied: the machine's own trimmed text when that text is the same
/// machine, else the list's text.
fn line_text(m: &Machine, t: &str) -> String {
    let owned = m.owning_states();
    if owned == 0 || owned != (1u32 << owned.count_ones()) - 1 {
        return t.to_string();
    }
    let ours = text(m);
    if boxed(&ours) == *m {
        ours
    } else {
        t.to_string()
    }
}

fn line(t: &str, max_n: usize, budget: u64) -> String {
    let m = boxed(t);
    let name = line_text(&m, t);
    match search(&m, max_n, budget).cert {
        Some(c) => format!("{name}\tNONHALT_FAR\t{}\t{}\t{}\t{}", c.side(), c.n, c.table(), c.e),
        None => format!("{name}\tUNKNOWN"),
    }
}

fn number<T: std::str::FromStr>(flag: &str, value: Option<String>) -> T {
    value.and_then(|v| v.parse().ok()).unwrap_or_else(|| {
        eprintln!("{flag} takes a whole number\n{USAGE}");
        std::process::exit(2)
    })
}

fn main() -> io::Result<()> {
    let (mut max_n, mut budget, mut threads) = (10usize, 1_000_000u64, 0usize);
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--max-n" => max_n = number(&a, args.next()),
            "--budget" => budget = number(&a, args.next()),
            "--threads" => threads = number(&a, args.next()),
            _ => {
                eprintln!("{USAGE}");
                std::process::exit(2)
            }
        }
    }
    if !(1..=10).contains(&max_n) {
        eprintln!("--max-n is 1 to 10\n{USAGE}");
        std::process::exit(2)
    }
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .expect("a thread pool");
    let texts: Vec<String> = io::stdin()
        .lock()
        .lines()
        .collect::<io::Result<Vec<_>>>()?
        .into_iter()
        .map(|l| l.trim().to_string())
        .filter(|l| !l.is_empty())
        .collect();
    let mut out = io::stdout().lock();
    for chunk in texts.chunks(CHUNK) {
        let lines: Vec<String> =
            pool.install(|| chunk.par_iter().map(|t| line(t, max_n, budget)).collect());
        for l in &lines {
            writeln!(out, "{l}")?;
        }
        out.flush()?;
    }
    Ok(())
}
