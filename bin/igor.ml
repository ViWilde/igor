(* let () = print_endline "Hello, World!" *)
open Macros.Igor

let () =
  if Array.length Sys.argv = 1 then repl ()
  else Sys.argv.(1) |> evalFile |> print_endline
