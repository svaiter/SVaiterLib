import Lean

/-!
# `lake exe assumed`: assumed results and axioms of declarations, extracted from Lean

```
lake exe assumed --list [--import M]...           # every Assumed class, its docstring, its instances
lake exe assumed --import M [--import M]... decl...          # per declaration: see below
```

For each declaration, prints a JSON object with
* `hypotheses`: the `SVaiterLib.Assumed` classes appearing in the types of its binders;
* `uses`: the `SVaiterLib.Assumed` classes reachable from its type or proof, transitively;
* `instances`: the instances of `Assumed` classes its proof uses, transitively;
* `axioms`: the axioms it depends on (as `#print axioms`);
* `library`: the SVaiterLib declarations (outside `SVaiterLib.Assumed`) reachable from its type or proof,
  transitively, without compiler-generated auxiliary names, each with its module.

A declaration is fully proved when `axioms` ⊆ {propext, Classical.choice, Quot.sound} and every class in `uses`
is discharged by an instance in `instances`. The explorer reads only this output (CONVENTIONS §3.2.7).
-/

open Lean

namespace AssumedTool

def assumedRoot : Name := `SVaiterLib.Assumed
def proofsRoot : Name := `SVaiterLib.Assumed.Proofs

def isAssumedClass (env : Environment) (n : Name) : Bool :=
  assumedRoot.isPrefixOf n && isClass env n

/-- Head constant of the conclusion of a (possibly dependent) function type. -/
def conclusionHead? (t : Expr) : Option Name :=
  t.getForallBody.getAppFn.constName?

/-- Constants occurring in the binder types (the hypotheses) of a function type, not in its conclusion. -/
partial def binderConstants : Expr → NameSet → NameSet
  | .forallE _ d b _, acc => binderConstants b (d.getUsedConstants.foldl (·.insert ·) acc)
  | .mdata _ e, acc => binderConstants e acc
  | _, acc => acc

def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- A user-facing declaration of SVaiterLib, outside the assumed results. -/
def isLibraryDecl (env : Environment) (n : Name) : Bool :=
  !n.isInternalDetail && !assumedRoot.isPrefixOf n &&
    (moduleOf? env n).any fun m => (`SVaiterLib).isPrefixOf m && !assumedRoot.isPrefixOf m

def isAssumedInstance (env : Environment) (n : Name) : Bool :=
  Meta.isInstanceCore env n &&
    match env.find? n with
    | some ci => (conclusionHead? ci.type).any (isAssumedClass env)
    | none => false

structure State where
  visited : NameSet := {}
  axioms : Array Name := #[]
  classes : NameSet := {}
  instances : NameSet := {}
  library : NameSet := {}

partial def visit (env : Environment) (n : Name) : StateM State Unit := do
  if (← get).visited.contains n then return
  modify fun s => { s with visited := s.visited.insert n }
  if isAssumedClass env n then modify fun s => { s with classes := s.classes.insert n }
  if isAssumedInstance env n then modify fun s => { s with instances := s.instances.insert n }
  if isLibraryDecl env n then modify fun s => { s with library := s.library.insert n }
  let visitExpr (e : Expr) : StateM State Unit := e.getUsedConstants.forM (visit env)
  match env.find? n with
  | some (.axiomInfo v) => modify fun s => { s with axioms := s.axioms.push n }; visitExpr v.type
  | some (.defnInfo v) => visitExpr v.type; visitExpr v.value
  | some (.thmInfo v) => visitExpr v.type; visitExpr v.value
  | some (.opaqueInfo v) => visitExpr v.type; visitExpr v.value
  | some (.inductInfo v) => visitExpr v.type; v.ctors.forM (visit env)
  | some (.ctorInfo v) => visitExpr v.type
  | some (.recInfo v) => visitExpr v.type
  | some (.quotInfo v) => visitExpr v.type
  | none => pure ()

def sortedStrings (ns : List Name) : Json :=
  Json.arr ((ns.map toString).toArray.qsort (· < ·) |>.map Json.str)

def report (env : Environment) (n : Name) : Json :=
  match env.find? n with
  | none => Json.mkObj [("error", Json.str s!"unknown declaration {n}")]
  | some ci =>
    let hyps := (binderConstants ci.type {}).toList.filter (isAssumedClass env)
    let ((), s) := (visit env n).run {}
    Json.mkObj [
      ("hypotheses", sortedStrings hyps.eraseDups),
      ("uses", sortedStrings s.classes.toList),
      ("instances", sortedStrings s.instances.toList),
      ("axioms", sortedStrings s.axioms.toList),
      ("library", Json.arr ((s.library.toList.toArray.qsort (·.toString < ·.toString)).map fun d =>
        Json.mkObj [("name", Json.str d.toString),
          ("module", Json.str ((moduleOf? env d).map toString |>.getD ""))]))]

def listClasses (env : Environment) : IO Json := do
  let mut classes : Array Name := #[]
  let mut insts : NameMap (Array Name) := {}
  for (n, ci) in env.constants.toList do
    if isAssumedClass env n then classes := classes.push n
    else if isAssumedInstance env n then
      if let some c := conclusionHead? ci.type then
        insts := insts.insert c ((insts.getD c #[]).push n)
  let moduleOf (n : Name) : Json :=
    Json.str ((env.getModuleIdxFor? n).map (fun i => (env.header.moduleNames[i.toNat]!).toString) |>.getD "")
  let mut out : Array (String × Json) := #[]
  for c in classes.qsort (·.toString < ·.toString) do
    let doc ← findDocString? env c
    let is := (insts.getD c #[]).qsort (·.toString < ·.toString)
    out := out.push (c.toString, Json.mkObj [
      ("module", moduleOf c),
      ("doc", Json.str (doc.getD "")),
      ("instances", Json.arr (is.map fun i => Json.mkObj [("name", Json.str i.toString), ("module", moduleOf i)]))])
  return Json.mkObj out.toList

end AssumedTool

open AssumedTool in
unsafe def main (args : List String) : IO UInt32 := do
  let rec parse : List String → Array Name → Array Name → Bool → (Array Name × Array Name × Bool)
    | "--import" :: m :: rest, ms, ds, l => parse rest (ms.push m.toName) ds l
    | "--list" :: rest, ms, ds, _ => parse rest ms ds true
    | d :: rest, ms, ds, l => parse rest ms (ds.push d.toName) l
    | [], ms, ds, l => (ms, ds, l)
  let (mods, decls, list) := parse args #[] #[] false
  let mods := if mods.isEmpty then #[`SVaiterLib] else mods
  if decls.isEmpty && !list then
    IO.eprintln "usage: lake exe assumed [--import M]... (--list | decl...)"
    return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.map fun m => { module := m }) {} (trustLevel := 1024) (loadExts := true)
  let out ← if list then listClasses env else
    pure <| Json.mkObj (decls.toList.map fun d => (d.toString, report env d))
  IO.println out.pretty
  let bad := !list && decls.any (env.find? · |>.isNone)
  return if bad then 1 else 0
