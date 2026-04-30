module S = Core.Sexp
open List

type name = string [@@deriving show]

type pFn =
  | PStexE
  | PList
  | PCons
  | PIf
  | PMkStex
  | PCar
  | PCdr
  | PNth
  | PEq
  | PAdd
  | PMul
  | PSub
  | PDiv
  | PDisplay (* Responsibility of delta *)
[@@deriving show]

(* type uniq = Uniq of name * int | PForm of pForm *)
type uniq = Uniq of name [@@deriving show]

type iVar = Var of uniq [@@deriving show]

(* Plan - primitive forms, and primitive funcs. Primitive forms are handled by expand+parse, and primitive funcs are handled by delta *)
type iVal =
  | IFun of iVar * iAst
  | IList of iVal list
  | IStex of iStex
  | IAtom of string
  | IInt of int
  | IUnit
  | IPrim of pFn
[@@deriving show]

(* Stx is the 'canonical' abbreviation of 'syntax'. But consider. Gay Train Musical *)
and s = StexList of iStex list | StexAtom of string | StexInt of int
(* | StexPrim of pForm *)
[@@deriving show]

and iStex = s * context [@@deriving show]

and iAst = AstVar of iVar | AstApp of iAst * iAst list | AstVal of iVal
[@@deriving show]

and scope = Scope of string * int [@@deriving show]

and phase = int

and scopes = scope list [@@deriving show]

and context = (phase * scopes) list [@@deriving show]

type env = (name * (scopes * uniq) list) list [@@deriving show]

(* A transform.   *)
type trans = TVal of iVal | TVar of name * context
(* | TPrim of pForm *)
(* NOTE: We can delete the last case. We only use it if resolve already gives us a PForm *)

type macroEnv =
  (uniq * trans) list (* Also an accurate description of my friend group. *)

(* DONE: We might need a way to distinguish the string "lambda" from the magical abstract lambda, so that redefining lambda/etc doesn't fail *)

type bindingTable = (uniq * iVal) list [@@deriving show]
(* How to do bindings: A uniq is just a string. We initialise the bindings table with builtins, of the form "lambda"-> AbstractLambda. When we do a function application, we extend the binding table, and evaluate in that scope   *)

let nameCounter = ref 0

and scopeCounter = ref 0

let next counter =
  counter := !counter + 1 ;
  !counter

let allocName var =
  let i = next nameCounter in
  Uniq (var ^ "/" ^ string_of_int i)

let allocScope prefix =
  let i = next scopeCounter in
  Scope (prefix, i)

let rec update (f : context -> context) ((stex, ctx) : iStex) =
  match stex with
  | StexList stexs ->
      (StexList (map (update f) stexs), f ctx)
  | _ ->
      (stex, f ctx)

let rec ofSexp (sexp : S.t) : iStex =
  let empty = [] in
  match sexp with
  | S.Atom s -> begin
    match int_of_string_opt s with
    | Some i ->
        (StexInt i, empty)
    | None ->
        (StexAtom s, empty)
    end
  | S.List exprs ->
      (StexList (map ofSexp exprs), empty)

let string_of_pFn p =
  match p with
  | PStexE ->
      "stex-e"
  | PList ->
      "list"
  | PCons ->
      "cons"
  | PIf ->
      "if"
  | PMkStex ->
      "mk-stex"
  | PCar ->
      "car"
  | PCdr ->
      "cdr"
  | PNth ->
      "nth"
  | PEq ->
      "eq"
  | PAdd ->
      "+"
  | PMul ->
      "*"
  | PSub ->
      "-"
  | PDiv ->
      "/"
  | PDisplay ->
      "display"

let pFn_of_string s =
  match s with
  | "stex-e" ->
      PStexE
  | "list" ->
      PList
  | "cons" ->
      PCons
  | "if" ->
      PIf
  | "mk-stex" ->
      PMkStex
  | "car" ->
      PCar
  | "cdr" ->
      PCdr
  | "nth" ->
      PNth
  | "eq" ->
      PEq
  | "+" ->
      PAdd
  | "*" ->
      PMul
  | "-" ->
      PSub
  | "/" ->
      PDiv
  | "display" ->
      PDisplay
  | _ ->
      failwith ("Unknown primitive: " ^ s)

let all_pFns =
  [ PStexE
  ; PList
  ; PCons
  ; PIf
  ; PMkStex
  ; PCar
  ; PCdr
  ; PNth
  ; PEq
  ; PAdd
  ; PMul
  ; PSub
  ; PDiv
  ; PDisplay ]

let rec toSexp ((stex, _) : iStex) : S.t =
  match stex with
  | StexAtom s ->
      S.Atom s
  | StexInt i ->
      S.Atom (string_of_int i)
  | StexList stexs ->
      S.List (map toSexp stexs)

let toVal ((stex, _) : iStex) =
  match stex with
  | StexAtom a ->
      IAtom a
  | StexList stexs ->
      IList (map (fun x -> IStex x) stexs)
  | StexInt i ->
      IInt i

let rec iEq (a : iVal) (b : iVal) : bool =
  match (a, b) with
  | IInt x, IInt y ->
      x = y
  | IAtom s, IAtom t ->
      s = t
  | IList s, IList t ->
      length s = length t && for_all2 iEq s t
  | IUnit, IUnit ->
      true
  | _ ->
      false (* TODO do we need a case for syntax *)

let rec mkStex (ctx : context) (v : iVal) : iStex =
  match v with
  | IList s ->
      (StexList (map (mkStex ctx) s), ctx)
  | IAtom s ->
      (StexAtom s, ctx)
  | IInt i ->
      (StexInt i, ctx)
  | IStex s ->
      s
  | _ ->
      failwith "Cannot be made into stex"

let delta (prim : pFn) (args : iVal list) : iVal =
  match prim with
  | PList ->
      IList args
  | PIf ->
      let [test; e1; e2] = args in
      begin match test with IInt 0 | IList [] -> e2 | _ -> e1
      end
  | PEq ->
      let [a; b] = args in
      let of_b b = match b with true -> 1 | false -> 0 in
      IInt (of_b (iEq a b))
  | PCar ->
      let [IList (v1 :: _)] = args in
      v1
  | PCdr ->
      let [IList (_ :: rest)] = args in
      IList rest
  | PCons ->
      let [a; IList b] = args in
      IList (a :: b)
  | PNth ->
      let [IInt n; IList s] = args in
      nth s n
  (* Math *)
  | PAdd ->
      let [IInt a; IInt b] = args in
      IInt (a + b)
  | PSub ->
      let [IInt a; IInt b] = args in
      IInt (a - b)
  | PMul ->
      let [IInt a; IInt b] = args in
      IInt (a * b)
  | PDiv ->
      let [IInt a; IInt b] = args in
      IInt (a / b)
  (* Syntax *)
  | PStexE ->
      (* print_endline (show_iVal (hd args)) ; *)
      let [IStex stex] = args in
      toVal stex
  | PMkStex ->
      let [v; IStex (_, ctx)] = args in
      IStex (mkStex ctx v)
  | PDisplay ->
      let [v] = args in
      print_endline (show_iVal v) ;
      IUnit

let rec substitute (var : iVar) (value : iVal) (body : iAst) : iAst =
  match body with
  | AstVar v ->
      if var = v then AstVal value else body
  | AstVal v ->
      AstVal (substInVal var value v)
  | AstApp (fn, args) ->
      AstApp
        (substitute var value fn, map (fun e -> substitute var value e) args)

(* NOTE: There might be a problem here, since nested functions count as AstVals. Think about this. The semantics implies it's fine *)
and substInVal (var : iVar) (value : iVal) (body : iVal) : iVal =
  match body with
  | IFun (v, ast) ->
      IFun (v, substitute var value ast)
  | IList s ->
      IList (map (substInVal var value) s)
  | basic ->
      basic

and eval (ast : iAst) : iVal =
  match ast with
  | AstVal v ->
      v
  | AstApp (fn, args) ->
      (* NOTE: Currently only supports single-arg functions, not 0-arg or multi-arg.*)
      let (arg :: rest as argVals) = map eval args in
      begin match eval fn with
      | IPrim s ->
          delta s argVals
      (* DONE Should we substitute, or extend the binding table? Which is more natural? *)
      | IFun (Var u, body) ->
          (* eval body ((u, arg) :: bindings) *)
          substitute (Var u) arg body |> eval
      | IAtom s ->
          failwith "Applying an atom? Is that allowed?"
      | _ ->
          failwith "inapplicable"
      end
  | AstVar (Var (Uniq u)) ->
      IPrim (pFn_of_string u)
(* print_endline (show_uniq u) ; *)
(* failwith "Should've been handled by substitution" *)
(* match assoc_opt u bindings with *)
(* | Some x -> *)
(*     x *)
(* | None -> *)
(*     print_endline (show_bindingTable bindings) ; *)
(*     (\* print_string (show_uniq u) ; *\) *)
(*     failwith ("Var not found:" ^ show_uniq u) ) *)

let rec toAst ((stex, _) : iStex) : iAst =
  match stex with
  | StexAtom s ->
      AstVal (IAtom s)
  | StexInt i ->
      AstVal (IInt i)
  | StexList [] ->
      failwith "Empty list"
  | StexList (hd :: tl) ->
      AstApp (toAst hd, map toAst tl)

let addToEnv (var : name) (scps : scopes) (uniq : uniq) (sigma : env) =
  let added =
    match assoc_opt var sigma with
    | Some bindings ->
        (scps, uniq) :: bindings
    | None ->
        [(scps, uniq)]
    (* New value of sigma(var)*)
  in
  (var, added) :: sigma

let atPhase (ph : phase) (ctx : context) =
  match assoc_opt ph ctx with Some scps -> scps | None -> []

let subset x y = for_all (fun elem -> mem elem y) x

(* TODO *)
let biggestSubset (scps : scopes) (candidates : scopes list) : scopes option =
  let score (cand : scopes) = length (filter (fun scp -> mem scp scps) cand) in
  let argmax key options =
    fold_left
      (fun (best, bestVal) elem ->
        let x = key elem in
        if x > bestVal then (elem, x) else (best, bestVal) )
      ([], 0) options
  in
  let unambiguous guess cands = for_all (fun cand -> subset cand guess) cands in
  let guess, _ = argmax score candidates in
  if unambiguous guess candidates then Some guess else None

let resolve (ph : phase) (id : name) (ctx : context) (sigma : env) : uniq =
  begin
    let scps = atPhase ph ctx in
    match assoc_opt id sigma with
    | Some bindings -> (
        let candidates = map (fun (a, b) -> a) bindings in
        let subsets = filter (fun cand -> subset cand scps) candidates in
        match biggestSubset scps subsets with
        | Some s -> begin
          match assoc_opt s bindings with
          | Some x ->
              x
          | None ->
              print_endline (show_name id) ;
              print_endline (show_context ctx) ;
              print_endline (show_env sigma) ;
              failwith "error"
          end
        | None ->
            print_endline (show_name id) ;
            print_endline (show_context ctx) ;
            print_endline (show_env sigma) ;
            failwith "Ambiguous reference" )
    | None ->
        Uniq id (* Fallback case - for primitives *)
  end

let xiPrimitives : macroEnv = []

let primitives = ["lambda"; "let-stex"; "quote"; "stex"]

let sigmaPrimitives : env = map (fun kw -> (kw, [([], Uniq kw)])) primitives

let initBindings : bindingTable =
  append
    (map (fun p -> (Uniq (string_of_pFn p), IPrim p)) all_pFns)
    (map
       (fun kw -> (Uniq kw, IAtom kw))
       ["lambda"; "let-stex"; "stex"; "quote"] )
(* Log the primitive keywords/forms as defined, and 'self-evaluating' *)

let rec parse (ph : phase) ((stex, ctx) : iStex) (sigma : env) : iAst =
  let ps stex = parse ph stex sigma
  and lookup id ctx = resolve ph id ctx sigma in
  match stex with
  | StexList stexs -> begin
    match stexs with
    | hd :: tl -> begin
      match hd with
      | StexAtom s, ctx -> begin
        match lookup s ctx with
        | Uniq "lambda" ->
            let [(StexAtom arg, ctx); body] = tl in
            AstVal (IFun (Var (lookup arg ctx), ps body))
        | Uniq "quote" ->
            let [quoted] = tl in
            toAst quoted
        | Uniq "stex" ->
            let [stex] = tl in
            AstVal (IStex stex)
        | Uniq "let-stex" ->
            failwith "Should have been expanded out"
        | _ ->
            AstApp (ps hd, map ps tl)
        end
      | operator ->
          let op = ps operator and args = map ps tl in
          AstApp (op, args)
      end
    | [] ->
        failwith "Empty List"
    end
  | StexAtom id ->
      AstVar (Var (lookup id ctx))
  | StexInt i ->
      AstVal (IInt i)

let prune (ph : phase) (stex : iStex) (scps : scopes) : iStex =
  let newScps inScp = filter (fun scp -> not (mem scp scps)) inScp in
  let newCtx inCtx = (ph, newScps (atPhase ph inCtx)) :: inCtx in
  update newCtx stex

let add (ph : phase) (stex : iStex) (scp : scope) : iStex =
  let newScps inScps = scp :: inScps in
  let newCtx inCtx = (ph, newScps (atPhase ph inCtx)) :: inCtx in
  update newCtx stex

let flip (ph : phase) (stex : iStex) (scp : scope) : iStex =
  let newScps inScps =
    if mem scp inScps then filter (fun s -> s <> scp) inScps else scp :: inScps
  in
  let newCtx inCtx = (ph, newScps (atPhase ph inCtx)) :: inCtx in
  update newCtx stex

let rec expand (ph : phase) ((stex, ctx) : iStex) (xi : macroEnv)
    (prunes : scopes) (sigma : env) : iStex * env =
  (* print_endline (show_iAst (toAst (stex,ctx)) ) ; *)
  let lookup v ctx = resolve ph v ctx sigma in
  match stex with
  | StexList ((hd, hdctx) :: tl as stexs) -> begin
    match hd with
    | StexAtom s -> begin
      match lookup s hdctx with
      | Uniq "quote" ->
          ((stex, ctx), sigma)
      | Uniq "stex" ->
          (prune ph (stex, ctx) prunes, sigma)
      | Uniq "lambda" ->
          expandLambda ph (stex, ctx) xi prunes sigma
      | Uniq "let-stex" ->
          expandLetStex ph (stex, ctx) xi prunes sigma
      | Uniq _ as invocation -> (
        match assoc_opt invocation xi with
        | Some (TVal v) ->
            expandInvocation v ph (stex, ctx) xi prunes sigma
        | Some (TVar _) | None ->
            let expanded, newEnv = expandAll ph [] stexs xi prunes sigma in
            ((StexList expanded, ctx), newEnv) )
      end
    | StexList hdstexs ->
        (* Head is a nested list *)
        let expanded, newEnv = expandAll ph [] stexs xi prunes sigma in
        ((StexList expanded, ctx), newEnv)
    | StexInt i ->
        failwith "Int at head position"
    end
  | StexList [] ->
      failwith "Empty List"
  | StexInt _ ->
      ((stex, ctx), sigma)
  | StexAtom s -> (
    match assoc_opt (lookup s ctx) xi with
    | Some (TVar (name, ctx)) ->
        ((StexAtom name, ctx), sigma)
    | _ ->
        ((StexAtom s, ctx), sigma) (* TODO is this correct *) )

and expandAll (ph : phase) (acc : iStex list) (todo : iStex list)
    (xi : macroEnv) (prunes : scopes) (sigma : env) : iStex list * env =
  match todo with
  | [] ->
      (rev acc, sigma)
  | hd :: tl ->
      let expanded, newEnv = expand ph hd xi prunes sigma in
      expandAll ph (expanded :: acc) tl xi prunes newEnv

and expandLambda (ph : phase) ((stex, ctx) : iStex) (xi : macroEnv)
    (prunes : scopes) (sigma : env) : iStex * env =
  let (StexList [lambda; ((StexAtom param, argCtx) as id); body]) = stex in
  let name = allocName param and scp = allocScope "lambda" in
  let StexAtom _, newCtx = add ph id scp in
  let sigma1 = addToEnv param (assoc ph newCtx) name sigma in
  let xiNew = (name, TVar (param, newCtx)) :: xi in
  let bodyNew, sigma2 =
    expand ph (add ph body scp) xiNew (scp :: prunes) sigma1
  in
  ((StexList [lambda; (StexAtom param, newCtx); bodyNew], ctx), sigma2)

and expandLetStex (ph : phase) ((stex, ctx) : iStex) (xi : macroEnv)
    (prunes : scopes) (sigma : env) : iStex * env =
  let (StexList [letStex; ((StexAtom param, lhsCtx) as id); rhs; body]) =
    stex
  in
  let name = allocName param and scp = allocScope "letStex" in
  let StexAtom _, newCtx = add ph id scp in
  let sigma1 = addToEnv param (assoc ph newCtx) name sigma in
  let macroBody, sigma2 = expand (ph + 1) rhs xiPrimitives [] sigma1 in
  let trans = eval (parse (ph + 1) macroBody sigma2) in
  let xiNew = (name, TVal trans) :: xi in
  let bodyNew = add ph body scp in
  (* print_endline (show_iVal trans) ; *)
  expand ph bodyNew xiNew (scp :: prunes) sigma2

and expandInvocation (trans : iVal) (ph : phase) ((stex, ctx) : iStex)
    (xi : macroEnv) (prunes : scopes) (sigma : env) : iStex * env =
  let (StexList (invoc :: args)) = stex in
  let scpU = allocScope "use" and scpI = allocScope "intro" in
  let scoped = flip ph (add ph (stex, ctx) scpU) scpI in
  let transed = eval (AstApp (AstVal trans, [AstVal (IStex scoped)])) in
  match transed with
  | IStex stex ->
      expand ph (flip ph stex scpI) xi (scpU :: prunes) sigma
  | _ ->
      failwith "Transformer did not return syntax"

(* This is a sufficient signature to handle multi-phase expansion, but not defn contexts or local expansion. Defn contexts are annoying and this language doesn't support them. Local expansion would be a good stretch goal*)

let evalString (s : string) =
  let stex = s |> S.of_string |> ofSexp in
  let expanded, sigma = expand 0 stex xiPrimitives [] sigmaPrimitives in
  let parsed = parse 0 expanded sigma in
  let evalled = eval parsed in
  show_iVal evalled

let evalFile (path : string) =
  let s = In_channel.with_open_bin path In_channel.input_all in
  evalString s
