# Questions on NONHALT_LEMMAS

**No soundness hole found.** I checked section 9 step by step and found no rule that, as written, could accept a halting
machine. Attempts to build such a line (circles of lemma uses, blank ends used at frame edges, empty blocks counted as
moved, damaged lines) were all refused, or were still true when simulated. That is evidence, not proof.

**Equality (3.3).** I believe it is exact in both directions. The argument in 9 needs the repair in question 1; the procedure does not.

Most serious first.

1. **Section 9, "What is not called equal is not equal": one sentence is false.** It ends "a refusal in 1 to 4 means different cells at
   *all* points with large enough values". `1:0+1x0` against `1:0+1x1` is refused and is equal at every x0 = x1, however large. What
   the argument proves is: "at *some* points with values as large as you like", or, if the halves are equal at all large points, no
   round refuses. That suffices for exactness: in case (c), equality at all large points makes d - e the same number at all of them, hence constant.
   Soundness does not use this. *I follow the procedure as written.*

2. **M1 to M3 of the machine text** are named in HOUSE_RULES.md but are in a file I was not to read. *I use only what
   PAGE.md section 1 says*, so any extra rule there (a limit on rows, for example) is missing from this checker and would be an ACCEPT/REFUSE
   difference.

3. **"The PROOF ends with `.`"** (table, LEMMA and node). A proof that ends in a split ends with `}`, as in 7.3. *I read it as: every
   branch ends with its own `.` or `.ARGS.`.*

4. **What must go on after a limit** (section 6). "The other proofs, the opening" are named; the other branches of the same proof are not. *I go on
   with the other branches too, and leave only the branch that met the limit.* Two checkers may differ here only by REFUSE against LIMIT, which
   the page allows.

5. **A variable not in the context, in an argument or a rank.** The page refuses a COUNT with such a variable anywhere. In
   `first` of a split that includes the split variable itself, also in ARGS of the ending. *Refused.* A second split on the same variable inside
   `first` is refused too, since xI is no longer in the context; inside `second` it is allowed.

6. **Negative coefficients** can be written but never pass: every COUNT of a line must be entailed at least some number. So the sign before
   a term is always `+` in an accepted line. *Read as syntax, refused by entailment.* If this is intended, the grammar could drop it.

7. **An empty line** is never sent (HOUSE_RULES 3). *If one comes it gets REFUSE.* A last line without `\n` is
   answered like any other.

## Limits of this program (LIMIT)

- Work: 400,000,000 units a proof. A single step costs 80, a cell written out in a comparison 1 or 2, so about 5 million
  steps, or constant counts up to some hundred million cells. After a branch that met the limit the others get half as much.
- The opening: 1,000,000,000 steps, about 200,000,000 cells of tape. A halt or another fault before that is still REFUSE.
- No limit on the size of numbers, on the number of lemmas and moves, or on how deep splits stand in splits (no recursion).
