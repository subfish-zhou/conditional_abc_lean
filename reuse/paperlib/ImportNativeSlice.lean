import Lean.Elab.Command
import LeanExport.Parse
import Lean.Util.InstantiateLevelParams

/-! Import the non-Mathlib portion of a proof into a differently versioned
TauCeti environment. Each new declaration is checked by Lean's kernel. -/

namespace PaperLibProofImport
open Lean

private abbrev Renaming := Std.HashMap Name Name

private def translated (r : Renaming) (n : Name) : Name := r.getD n n

private partial def translate (r : Renaming) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (r[n]?).map (fun m => .const m us)
    | .proj n i t => (r[n]?).map (fun m => .proj m i (translate r t))
    | _ => none

private def convertible (env : Environment) (a b : Expr) : Bool :=
  a == b || Kernel.isDefEqGuarded env {} a b

private def matchesType (env : Environment) (r : Renaming) (ci old : ConstantInfo) : Bool :=
  ci.levelParams.length == old.levelParams.length &&
    convertible env (translate r ci.type)
      (old.type.instantiateLevelParams old.levelParams (ci.levelParams.map Level.param))

private def canShare (env : Environment) (r : Renaming) (ci old : ConstantInfo) : Bool :=
  matchesType env r ci old && match ci, old with
    | .thmInfo _, .thmInfo _ => true
    | .defnInfo x, .defnInfo y =>
      convertible env (translate r x.value)
        (y.value.instantiateLevelParams y.levelParams (x.levelParams.map Level.param))
    | _, _ => false

private def addChecked (env : Environment) (decl : Declaration) : IO Environment := do
  match env.addDeclCore 0 0 decl none with
  | .ok next => return next
  | .error e => throw <| IO.userError s!"{decl.getTopLevelNames}: {← (e.toMessageData {} |>.toString)}"

private def fresh (n : Name) := `PaperLibPinned ++ n

private def modularityAxiom : Name :=
  Name.num `_private.PaperLib.NumberTheory.ModularityLifting.HilbertEllipticModularity 0 ++
    `PaperLib.HilbertModular.exists_finset_j_not_isStronglyHilbertModular_of_isTotallyReal.megatheoremAx

private def symmetricPowerAxiom : Name :=
  Name.num `_private.PaperLib.NumberTheory.ModularForms.SymmetricPowerAutomorphy 0 ++
    `PaperLib.ModularForm.newform_symmPower_automorphy.megatheoremAx

private def classNumberAxiom : Name :=
  Name.num `_private.PaperLib.NumberTheory.ClassGroup.ClassNumberBounds 0 ++
    `PaperLib.NumberTheory.ClassGroup.effective_imagQuad_classNumber_bounds.megatheoremAx

private def copyOrdinary (r : Renaming) (ci : ConstantInfo) (published : List Name) : IO Declaration := do
  let name := fresh ci.name
  let type := translate r ci.type
  match ci with
  | .thmInfo v => return .thmDecl {v with name, type, value := translate r v.value, all := [name]}
  | .defnInfo v => return .defnDecl {v with name, type, value := translate r v.value, all := [name]}
  | .opaqueInfo v => return .opaqueDecl {v with name, type, value := translate r v.value, all := [name]}
  | .axiomInfo v =>
    unless published.contains ci.name do
      throw <| IO.userError s!"Unexpected upstream axiom {ci.name}"
    return .axiomDecl {v with name, type}
  | _ => throw <| IO.userError s!"Unsupported declaration {ci.name}"

private def integratePart (data : LeanExport.ExportedEnv) (base : Environment)
    (published : List Name) (prior : Renaming) : IO (Environment × Renaming) := do
  let mut env := base
  let mut r := prior
  let mut groups : NameHashSet := {}
  for n in data.constOrder do
    let ci := data.constMap[n]!
    match ci with
    | .inductInfo v =>
      if groups.contains n then continue
      let mut names := #[]
      let mut share := true
      for m in v.all do
        groups := groups.insert m
        let ind := data.constMap[m]!.inductiveVal!
        names := names.push m ++ ind.ctors.toArray
        if let some (.inductInfo old) := env.find? m then
          unless ind.numParams == old.numParams && ind.ctors == old.ctors && ind.all == old.all do
            share := false
        else share := false
      for m in names do
        if let some old := env.find? m then
          unless matchesType env r data.constMap[m]! old do share := false
        else share := false
      if !share then
        for m in names do r := r.insert m (fresh m)
        for m in data.constOrder do
          if let .recInfo recInfo := data.constMap[m]! then
            if recInfo.all == v.all then r := r.insert m (fresh m)
        let types : List InductiveType := v.all.map fun m =>
          let i := data.constMap[m]!.inductiveVal!
          {name := fresh m, type := translate r i.type, ctors := i.ctors.map fun c =>
            {name := fresh c, type := translate r data.constMap[c]!.type}}
        env ← addChecked env (.inductDecl v.levelParams v.numParams types false)
    | .recInfo _ | .ctorInfo _ =>
      let some actual := env.find? (translated r n)
        | throw <| IO.userError s!"Missing generated declaration {n}"
      unless matchesType env r ci actual do
        throw <| IO.userError s!"Generated declaration has a different type: {n}"
    | _ =>
      if let some old := env.find? n then
        if canShare env r ci old then continue
      let decl ← copyOrdinary r ci published
      env ← addChecked env decl
      r := r.insert n (fresh n)
  return (env, r)

private def integrate (data : LeanExport.ExportedEnv) (base : Environment) (published : List Name) :
    IO Environment := do
  let (env, r) ← integratePart data base published {}
  IO.println s!"Checked {data.constOrder.size} upstream declarations; {r.size} have a separate name."
  return env

elab "#import_native_fricke" : command => do
  let some path ← IO.getEnv "ABC_FRICKE_SLICE"
    | throwError "ABC_FRICKE_SLICE must point to the pinned native proof export"
  let data ← IO.FS.withFile path .read (fun f => LeanExport.parseStream (.ofHandle f))
  let env ← integrate data (← getEnv) [modularityAxiom]
  setEnv env

elab "#import_native_fourth" : command => do
  let some path ← IO.getEnv "ABC_FOURTH_SLICE"
    | throwError "ABC_FOURTH_SLICE must point to the pinned fourth-power proof export"
  let data ← IO.FS.withFile path .read (fun f => LeanExport.parseStream (.ofHandle f))
  let env ← integrate data (← getEnv) [modularityAxiom, symmetricPowerAxiom]
  setEnv env

/-- Read the pinned CM proof in dependency order. Bounding the size of each
export bounds the memory used by the JSON parser. -/
elab "#import_native_cm_j" : command => do
  let some dir ← IO.getEnv "ABC_CM_J_PARTS"
    | throwError "ABC_CM_J_PARTS must point to the unpacked rational CM proof"
  let path := System.FilePath.mk dir
  let parts ← IO.FS.lines (path / "parts.txt")
  let mut env ← getEnv
  let mut r : Renaming := {}
  let mut count := 0
  for file in parts do
    let data ← IO.FS.withFile (path / file) .read (fun f => LeanExport.parseStream (.ofHandle f))
    let (next, names) ← integratePart data env [classNumberAxiom] r
    env := next
    r := names
    count := count + data.constOrder.size
  IO.println s!"Checked {count} CM declarations across {parts.size} exports; {r.size} have a separate name."
  setEnv env

end PaperLibProofImport
