import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

/-! Inspect the actual local kernel proof terms. Local files can share
definitions and structural lemmas with the first proof. The traversal
follows both type and value, irrespective of a local declaration's name.
Imported library declarations predate the new local Splay results. -/
namespace SplayEncounterAudit
open Lean

private def localDeclaration (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some i =>
    let m := (env.header.modules[i.toNat]?.map (·.module)).getD .anonymous
    Name.isPrefixOf `Splay m || Name.isPrefixOf `Audits m

private def dependencies (env : Environment) (n : Name) : Array Name := Id.run do
  let some d := env.find? n | return #[]
  let base := d.type.getUsedConstants
  return match d with
    | .thmInfo v => base++v.value.getUsedConstants
    | .defnInfo v => base++v.value.getUsedConstants
    | .opaqueInfo v => base++v.value.getUsedConstants
    | .inductInfo v => base++v.ctors.toArray
    | _ => base

private partial def close (env : Environment) (next : List Name)
    (seen : Std.HashSet Name) : Std.HashSet Name :=
  match next with
  | [] => seen
  | c::cs =>
    if seen.contains c || !localDeclaration env c then close env cs seen
    else close env ((dependencies env c).toList++cs) (seen.insert c)

def proofClosure (env : Environment) (n : Name) : Std.HashSet Name :=
  close env [n] {}

end SplayEncounterAudit
