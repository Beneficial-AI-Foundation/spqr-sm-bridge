import Lean
import SpqrBridge

/-!
# Check the `SpqrBridge` imports against the constants that each module uses

A `SpqrBridge` module uses another `SpqrBridge` module if one of its declarations names a
constant of that module in its type or value. Run it after `lake build`:

* `lake env lean --run scripts/ImportDeps.lean` prints each direct `SpqrBridge` import that the
  module does not use, and exits with 1 if there is one.
* `lake env lean --run scripts/ImportDeps.lean --all` also prints, for each module, its
  `SpqrBridge` imports and the `SpqrBridge` modules it uses.
* `lake env lean --run scripts/ImportDeps.lean --explain M` prints, for each module that uses
  module `M`, the constants of `M` that it uses.

The check does not see notation, macros or tactics that leave no constant in the term.
`lake shake` sees them, but it works only on files that use the module system.
-/

open Lean

def isOurs (n : Name) : Bool := n.getRoot == `SpqrBridge

def sorted (s : Std.HashSet Name) : List String :=
  (s.toList.map toString).toArray.qsort (· < ·) |>.toList

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `SpqrBridge }] {} (loadExts := false)
  let mods := env.header.moduleNames
  let modOf (c : Name) : Option Name := (env.getModuleIdxFor? c).map (mods[·.toNat]!)
  let explain := match args with
    | ["--explain", m] => some m.toName
    | _ => none
  -- `uses[m]` holds the modules that `m` uses, `consts[(m, d)]` the constants of `d` it uses.
  let mut uses : Std.HashMap Name (Std.HashSet Name) := {}
  let mut consts : Std.HashMap Name (Std.HashSet Name) := {}
  for (c, info) in env.constants.toList do
    let some m := modOf c | continue
    unless isOurs m do continue
    let mut used := info.type.getUsedConstants
    if let some v := info.value? (allowOpaque := true) then
      used := used ++ v.getUsedConstants
    for d in used do
      let some dm := modOf d | continue
      if isOurs dm && dm != m then
        uses := uses.insert m ((uses.getD m {}).insert dm)
        if explain == some dm then
          consts := consts.insert m ((consts.getD m {}).insert d)
  if let some target := explain then
    for (m, s) in consts.toList do
      IO.println s!"{m} uses {target}: {sorted s}"
    return 0
  let mut unused := 0
  for i in [0:mods.size] do
    let m := mods[i]!
    -- The root module `SpqrBridge` imports every module and uses none.
    unless isOurs m && m != `SpqrBridge do continue
    let imps := (env.header.moduleData[i]!.imports.map (·.module)).filter isOurs
    let used := uses.getD m {}
    if args == ["--all"] then
      IO.println s!"{m}\n  imports: {imps.toList}\n  uses:    {sorted used}"
    for imp in imps do
      unless used.contains imp do
        IO.println s!"{m}: unused import {imp}"
        unused := unused + 1
  return if unused == 0 then 0 else 1
