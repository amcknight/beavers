//! Two machines of the BB(2,6) list with their certificates of the 2026-11-17 run, and a halter, which has none.

use bbi9_far::far::{search, verify};
use bbi9_far::shape::boxed;

const KNOWN: [(&str, bool, usize, &str, u32); 3] = [
    ("1RB0RA3LA4LA5LA4RB_2LA---5LB4LA5LA2RB", false, 3, "010121011010012121", 51),
    ("1RB3LB1LA5LB---2RA_2LA4RA1LB---1RA---", false, 4, "012232211232222222223222", 69),
    ("1RB---_0LA---", false, 0, "", 0),
];

#[test]
fn the_search_gives_the_run_s_certificates() {
    for (text, right, n, table, e) in KNOWN {
        let m = boxed(text);
        match search(&m, 10, 1_000_000).cert {
            Some(c) => {
                assert_eq!((c.right, usize::from(c.n), c.table(), c.e), (right, n, table, e), "{text}");
                assert!(verify(&m, right, n, table, e as usize), "{text}");
            }
            None => assert_eq!(n, 0, "{text} has a certificate in the run"),
        }
    }
}
