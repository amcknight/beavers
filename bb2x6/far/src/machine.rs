//! Turing machine model and the bbchallenge text format. Mirrors beaver/tm/machine.py.
//!
//! A machine is a table indexed by (state, symbol). Each cell is a Transition
//! or None (undefined). Reaching an undefined cell halts without executing a
//! step. A Transition whose `next` is HALT executes (write, move) and then
//! halts: the classic `1RZ` halting instruction.

use std::fmt;

pub const UNDEFINED: &str = "---";
pub const STATE_LETTERS: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZ";
/// `next` of a halting instruction. Any letter at or beyond the state count parses to this.
pub const HALT: u8 = u8::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Transition {
    pub write: u8,
    pub right: bool,
    pub next: u8,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Machine {
    pub states: u8,
    pub symbols: u8,
    table: Vec<Option<Transition>>,
}

impl Machine {
    pub fn empty(states: u8, symbols: u8) -> Machine {
        assert!(
            states >= 1 && symbols >= 1,
            "states and symbols must be >= 1"
        );
        Machine {
            states,
            symbols,
            table: vec![None; states as usize * symbols as usize],
        }
    }

    #[inline]
    fn idx(&self, state: u8, symbol: u8) -> usize {
        state as usize * self.symbols as usize + symbol as usize
    }

    #[inline]
    pub fn cell(&self, state: u8, symbol: u8) -> Option<Transition> {
        self.table[self.idx(state, symbol)]
    }

    /// The instruction of the pair (q, x), None when the pair is undefined. A state the machine does not have,
    /// such as the HALT target of `Machine::parse`, owns no instructions.
    pub fn instruction(&self, q: u8, x: u8) -> Option<Transition> {
        if q < self.states && x < self.symbols {
            self.cell(q, x)
        } else {
            None
        }
    }

    pub fn with_cell(&self, state: u8, symbol: u8, t: Option<Transition>) -> Machine {
        let mut m = self.clone();
        let i = m.idx(state, symbol);
        m.table[i] = t;
        m
    }

    pub fn n_instructions(&self) -> u32 {
        self.table.iter().filter(|t| t.is_some()).count() as u32
    }

    /// Bitmask of states with at least one defined cell.
    pub fn owning_states(&self) -> u32 {
        let mut mask = 0u32;
        for (i, t) in self.table.iter().enumerate() {
            if t.is_some() {
                mask |= 1 << (i / self.symbols as usize);
            }
        }
        mask
    }

    /// Number of states owning at least one instruction.
    pub fn states_used(&self) -> u32 {
        self.owning_states().count_ones()
    }

    /// Highest state index appearing as source or target of any instruction (0 if none).
    pub fn max_state_seen(&self) -> u8 {
        let mut seen = 0u8;
        for (i, t) in self.table.iter().enumerate() {
            if let Some(t) = t {
                seen = seen.max((i / self.symbols as usize) as u8);
                if t.next != HALT {
                    seen = seen.max(t.next);
                }
            }
        }
        seen
    }

    /// Highest symbol written by any instruction (0 if none).
    pub fn max_symbol_seen(&self) -> u8 {
        self.table
            .iter()
            .flatten()
            .map(|t| t.write)
            .max()
            .unwrap_or(0)
    }

    pub fn parse(text: &str) -> Result<Machine, String> {
        let text = text.trim();
        if !text.is_ascii() {
            return Err("machine text must be ASCII".to_string());
        }
        let blocks: Vec<&str> = text.split('_').collect();
        let states = blocks.len();
        if states > STATE_LETTERS.len() {
            return Err(format!("too many states: {states}"));
        }
        let width = blocks[0].len();
        if width == 0 || width % 3 != 0 {
            return Err(format!(
                "block width {width} is not a positive multiple of 3"
            ));
        }
        let symbols = width / 3;
        if symbols > 10 {
            return Err(format!("too many symbols: {symbols}"));
        }
        let mut table = Vec::with_capacity(states * symbols);
        for (s, block) in blocks.iter().enumerate() {
            if block.len() != width {
                return Err(format!(
                    "state {} block has width {}, expected {width}",
                    STATE_LETTERS[s] as char,
                    block.len()
                ));
            }
            let b = block.as_bytes();
            for r in 0..symbols {
                let cell = &block[3 * r..3 * r + 3];
                if cell == UNDEFINED {
                    table.push(None);
                    continue;
                }
                let (w, d, n) = (b[3 * r], b[3 * r + 1], b[3 * r + 2]);
                if !w.is_ascii_digit() || (w - b'0') as usize >= symbols {
                    return Err(format!("bad write symbol in cell {cell:?}"));
                }
                if d != b'L' && d != b'R' {
                    return Err(format!("bad direction in cell {cell:?}"));
                }
                if !n.is_ascii_uppercase() {
                    return Err(format!("bad next state in cell {cell:?}"));
                }
                let idx = (n - b'A') as usize;
                table.push(Some(Transition {
                    write: w - b'0',
                    right: d == b'R',
                    next: if idx < states { idx as u8 } else { HALT },
                }));
            }
        }
        Ok(Machine {
            states: states as u8,
            symbols: symbols as u8,
            table,
        })
    }
}

impl fmt::Display for Machine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for s in 0..self.states {
            if s > 0 {
                f.write_str("_")?;
            }
            for r in 0..self.symbols {
                match self.cell(s, r) {
                    None => f.write_str(UNDEFINED)?,
                    Some(t) => {
                        let nxt = if t.next == HALT {
                            'Z'
                        } else {
                            STATE_LETTERS[t.next as usize] as char
                        };
                        write!(f, "{}{}{}", t.write, if t.right { 'R' } else { 'L' }, nxt)?;
                    }
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const BB5: &str = "1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA";
    const BB5_LIGOCKI: &str = "1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA";
    const HOLDOUT_2CELL: &str = "1RB---_1RC---_1RD1LC_1LE1RF_1LC0LE_1RA0RD";

    #[test]
    fn round_trip() {
        let m = Machine::parse(BB5).unwrap();
        assert_eq!(m.states, 5);
        assert_eq!(m.symbols, 2);
        assert_eq!(m.to_string(), BB5);
        assert_eq!(
            Machine::parse(BB5_LIGOCKI).unwrap().to_string(),
            BB5_LIGOCKI
        );
    }

    #[test]
    fn halting_letter_is_halt() {
        let m = Machine::parse(BB5_LIGOCKI).unwrap();
        assert_eq!(m.cell(4, 0).unwrap().next, HALT);
        assert_eq!(
            Machine::parse("1RH---").unwrap().cell(0, 0).unwrap().next,
            HALT
        );
        assert_eq!(m.n_instructions(), 10);
        assert_eq!(Machine::parse(BB5).unwrap().n_instructions(), 9);
    }

    #[test]
    fn whitespace_and_crlf_tolerated() {
        assert_eq!(
            Machine::parse(&format!("  {BB5}\r\n")).unwrap(),
            Machine::parse(BB5).unwrap()
        );
    }

    #[test]
    fn empty_formats_as_undefined() {
        assert_eq!(Machine::empty(3, 2).to_string(), "------_------_------");
        assert_eq!(Machine::empty(3, 2).n_instructions(), 0);
    }

    #[test]
    fn bad_inputs_are_errors_not_panics() {
        assert!(Machine::parse("1RB--_1LA---").is_err());
        assert!(Machine::parse("2RB---_1LA---").is_err());
        assert!(Machine::parse("1XB---_1LA---").is_err());
        assert!(Machine::parse("1Rb---_1LA---").is_err());
        assert!(Machine::parse("1R\u{00e9}---_1LA---").is_err());
        assert!(Machine::parse("").is_err());
    }

    #[test]
    fn owners_and_seen() {
        let m = Machine::parse("1RB---_------").unwrap();
        assert_eq!(m.owning_states(), 0b01);
        assert_eq!(m.states_used(), 1);
        assert_eq!(m.max_state_seen(), 1);
        assert_eq!(m.max_symbol_seen(), 1);
        assert_eq!(Machine::parse(HOLDOUT_2CELL).unwrap().states_used(), 6);
        assert_eq!(Machine::empty(2, 2).max_state_seen(), 0);
        assert_eq!(Machine::empty(2, 2).max_symbol_seen(), 0);
    }

    #[test]
    fn with_cell_is_functional() {
        let m = Machine::empty(2, 2);
        let n = m.with_cell(
            0,
            0,
            Some(Transition {
                write: 1,
                right: true,
                next: 1,
            }),
        );
        assert_eq!(m.n_instructions(), 0);
        assert_eq!(n.to_string(), "1RB---_------");
    }
}
