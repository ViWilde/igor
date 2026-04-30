open Macros.Igor

let add1 = "((lambda x (+ x 1)) 2)"


let e () = exit 0

let const = "(let-stex const (lambda stx (stex 100)) (const 1 2))"

let p s = print_endline (evalString s)

let _ = p const


let f s = print_endline (evalFile s)


let _ = f "test/let.igor"



