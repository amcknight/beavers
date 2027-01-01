(* Lines on standard input, one answer each (../HOUSE_RULES.md, section 3). A line too deep for the stack is a LIMIT.
   Not proved: this file, Rocq's translation to OCaml, and OCaml itself. *)
let limit = "more than 100000 single steps in a move, a bound or a start value above 100000, an opening of more than 1000000000 steps, or more than 100000 cells of one count or of the node to write out"
let () =
  set_binary_mode_in stdin true;
  try
    while true do
      let line = List.of_seq (String.to_seq (input_line stdin)) in
      print_endline (match (try Checked.lemmas line with Stack_overflow -> Checked.Limit) with
        | Checked.Accept -> "ACCEPT"
        | Checked.Refuse -> "REFUSE\tthe line proves nothing"
        | Checked.Limit -> "LIMIT\t" ^ limit)
    done
  with End_of_file -> ()
