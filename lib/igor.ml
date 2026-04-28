[@@@ocaml.warnings "-8"]

module S = Core.Sexp
open List

type name = string

type pForm =
  | PLambda
  | PLetStex
  | PQuote
  | PStex (* Desugared by expand+parse *)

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

(* type uniq = Uniq of name * int | PForm of pForm *)
type uniq = Uniq of name | PForm of pForm

type iVar = Var of uniq

(* Plan - primitive forms, and primitive funcs. Primitive forms are handled by expand+parse, and primitive funcs are handled by delta *)
type iVal =
  | IFun of iVar * iAst
  | IList of iVal list
  | IStex of iStex
  | IAtom of string
  | IInt of int
  | IUnit
  | IPrim of pFn

(* Stx is the 'canonical' abbreviation of 'syntax'. But consider. Gay Train Musical *)
and s = StexList of iStex list | StexAtom of string | StexInt of int
(* | StexPrim of pForm *)

and iStex = s * context

and iAst = AstVar of iVar | AstApp of iAst * iAst list | AstVal of iVal

and scope = Scope of string * int

and phase = int

and scopes = scope list

and context = (phase * scopes) list

type env = (name * (scopes * uniq)) list

(* A transform.   *)
type trans = TVal of iVal | TVar of name * context | TPrim of pForm
(* NOTE: We can delete the last case. We only use it if resolve already gives us a PForm *)

type macroEnv =
  (uniq * trans) list (* Also an accurate description of my friend group. *)

(* DONE: We might need a way to distinguish the string "lambda" from the magical abstract lambda, so that redefining lambda/etc doesn't fail *)

type binding_table = (uniq * iVal) list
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

let string_of_prim p =
  match p with
  | PLambda ->
      "lambda"
  | PLetStex ->
      "let-stex"
  | PQuote ->
      "quote"
  | PStex ->
      "stex"

let rec toSexp ((stex, _) : iStex) : S.t =
  match stex with
  | StexAtom s ->
      S.Atom s
  | StexInt i ->
      S.Atom (string_of_int i)
  | StexList stexs ->
      S.List (map toSexp stexs)

let rec toVal ((stex, _) : iStex) =
  match stex with
  | StexAtom a ->
      IAtom a
  | StexList stexs ->
      IList (map toVal stexs)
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
      let [IList s; IInt n] = args in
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
  (* Syntax *)
  | PStexE ->
      let [IStex stex] = args in
      toVal stex
  | PMkStex ->
      let [IStex (s, _); IStex (_, ctx)] = args in
      IStex (s, ctx)
      (* TODO: Recrusively add context to chi *)
  | PDisplay ->
      let [IStex stex] = args in
      print_string (S.to_string (toSexp stex)) ;
      IUnit

let rec substitute (var : iVar) (value : iVal) (body : iAst) : iAst =
  match body with
  | AstVar v ->
      if var = v then AstVal value else body
  | AstVal _ ->
      body
  | AstApp (fn, args) ->
      AstApp
        (substitute var value fn, map (fun e -> substitute var value e) args)
(* NOTE: There might be a problem here, since nested functions count as AstVals. Think about this. The semantics implies it's fine *)

let rec eval (ast : iAst) (bindings : binding_table) : iVal =
  let e = fun b -> eval b bindings in
  match ast with
  | AstVal v ->
      v
  | AstApp (funAst, args) ->
      (* NOTE: Currently only supports single-arg functions, not 0-arg or multi-arg.*)
      let (arg :: rest as argVals) = map e args in
      begin match eval funAst bindings with
      | IPrim s ->
          delta s argVals (* should always be a primitive *)
      | IFun (Var u, body) ->
          eval body ((u, arg) :: bindings)
      (* DONE Should we substitute, or extend the binding table? Which is more natural? *)
      | IAtom s ->
          failwith "Applying an atom? Is that allowed?"
      | _ ->
          failwith "inapplicable"
      end
  | AstVar (Var u) ->
      assoc u bindings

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

let resolve (ph : phase) (id : string) (ctx : context) (sigma : env) : uniq =
  failwith ""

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
        | PForm PLambda ->
            let [(StexAtom arg, ctx); body] = tl in
            AstVal (IFun (Var (lookup arg ctx), ps body))
        | PForm PQuote ->
            let [quoted] = tl in
            toAst quoted
        | PForm PStex ->
            let [stex] = tl in
            AstVal (IStex stex)
        | PForm PLetStex ->
            failwith "Should have been expanded out"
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

let rec update (f : context -> context) ((stex, ctx) : iStex) =
  match stex with
  | StexList stexs ->
      (StexList (map (update f) stexs), f ctx)
  | _ ->
      (stex, f ctx)

let prune (ph : phase) (stex : iStex) (scps : scopes) : iStex =
  let newScps inScp = filter (fun scp -> not (mem scp scps)) inScp in
  let newCtx inCtx = (ph, newScps (assoc ph inCtx)) :: inCtx in
  update newCtx stex

let add (ph : phase) (stex : iStex) (scp : scope) : iStex =
  let newScps inScps = scp :: inScps in
  let newCtx inCtx = (ph, newScps (assoc ph inCtx)) :: inCtx in
  update newCtx stex

let rec flip (ph : phase) (stex : iStex) (scp : scope) : iStex =
  let newScps inScps =
    if mem scp inScps then filter (fun s -> s = scp) inScps else scp :: inScps
  in
  let newCtx inCtx = (ph, newScps (assoc ph inCtx)) :: inCtx in
  update newCtx stex

let rec expand (ph : phase) ((stex, ctx) : iStex) (xi : macroEnv)
    (prunes : scopes) (sigma : env) : iStex * env =
  let lookup v ctx = resolve ph v ctx sigma in
  match stex with
  | StexList ((hd, hdctx) :: tl as stexs) -> begin
    match hd with
    | StexAtom s -> begin
      match lookup s hdctx with
      | PForm PQuote ->
          ((stex, ctx), sigma)
      | PForm PStex ->
          (prune ph (stex, ctx) prunes, sigma)
      | PForm PLambda ->
          expandLambda (stex, ctx)
      | PForm PLetStex ->
          expandLetStex (stex, ctx)
      | Uniq id as invocation -> (
        match assoc_opt invocation xi with
        | Some trans ->
            expandInvocation (stex, ctx)
        | None ->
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
    match assoc (lookup s ctx) xi with
    | TVar (name, ctx) ->
        ((StexAtom name, ctx), sigma)
    | _ ->
        failwith "huh" )

and expandAll (ph : phase) (acc : iStex list) (todo : iStex list)
    (xi : macroEnv) (prunes : scopes) (sigma : env) : iStex list * env =
  match todo with
  | [] ->
      (rev acc, sigma)
  | hd :: tl ->
      let expanded, newEnv = expand ph hd xi prunes sigma in
      expandAll ph (expanded :: acc) tl xi prunes newEnv

(* | StexAtom "lambda" -> *)
(*     let [(StexAtom arg, argctx); body] = tl in *)
(*     () *)
(* | StexAtom "let-syntax" -> *)
(*     let [(StexAtom id, idctx); rhs; body] = tl in *)
(*     () *)
(* | StexAtom s -> *)
(*     let operator = resolve s hdctx sigma in *)
(*     begin match assoc_opt operator xi with *)
(*     | Some trans -> *)
(*         () *)
(*     | None -> *)
(*         () (\*function case*\) *)
(* This is a sufficient signature to handle multi-phase expansion, but not defn contexts or local expansion. Defn contexts are annoying and this language doesn't support them. Local expansion would be a good stretch goal*)

let pipeline (s : string) =
  let stex = s |> S.of_string |> ofSexp in
  let expanded, sigma = expand 0 stex [] [] [] in
  let parsed = parse 0 expanded sigma in
  let evalled = eval parsed [] in
  evalled
