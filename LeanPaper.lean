/-
LeanPaper extractor.

    lake env lean --run LeanPaper.lean <File.lean> <Decl.name>

Re-elaborates `File.lean` inside the current project (run it through
`lake env` so the project's imports resolve), finds the command that declares
`Decl.name`, and prints one JSON object on stdout:

* the declaration's signature and docstring;
* the proof as a tree of tactic steps, each with its source range (byte
  offsets), the goals before and after it (hypotheses and target, pretty
  printed), and the library constants its syntax names (with their types and
  docstrings);
* what the proof rests on: every axiom, and every declaration outside the
  standard libraries that it uses.

It makes no judgement about the proof; `leanpaper.py` builds the prose.
-/
import Lean

open Lean Elab Meta Term Command

namespace LeanPaper

/-- Syntax kinds that only group other tactics. They never become steps. -/
def groupingKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Tactic.tacticSeq, ``Lean.Parser.Tactic.tacticSeq1Indented,
   ``Lean.Parser.Tactic.tacticSeqBracketed, ``Lean.Parser.Term.byTactic, nullKind,
   `by, ``Lean.cdotTk, `«]»]

def truncate (s : String) (n : Nat := 2000) : String :=
  if s.length ≤ n then s else (s.take n).toString ++ " …"

def hypName (n : Name) : String :=
  if n.hasMacroScopes then toString n.eraseMacroScopes ++ "✝" else toString n

/-- Pretty-print, showing the target type of every coercion (`(↑x : ZMod 4)`):
a paper proof must not lose which ring a cast lands in. -/
def ppS (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  withOptions (fun o => o.setBool `pp.coercions.types true) do
    return truncate (toString (← ppExpr e))

/-- One goal: its tag, its hypotheses and its target. -/
def goalJson (g : MVarId) : MetaM Json := do
  let some decl := (← getMCtx).findDecl? g
    | return Json.mkObj [("id", toString g.name), ("missing", true)]
  withLCtx decl.lctx decl.localInstances do
    let mut hyps : Array Json := #[]
    for ld in decl.lctx do
      if ld.isImplementationDetail then continue
      let isProp ← try Meta.isProp ld.type catch _ => pure false
      let mut fields : List (String × Json) :=
        [("name", toJson (hypName ld.userName)), ("type", toJson (← ppS ld.type)),
         ("fvar", toJson (toString ld.fvarId.name)), ("prop", toJson isProp)]
      if let some v := ld.value? then
        fields := fields ++ [("value", toJson (← ppS v))]
      hyps := hyps.push (Json.mkObj fields)
    return Json.mkObj [("id", toString g.name), ("tag", hypName decl.userName),
      ("hyps", Json.arr hyps), ("target", ← ppS decl.type)]

def goalsJson (mctx : MetavarContext) (gs : List MVarId) : MetaM Json := do
  setMCtx mctx
  return Json.arr (← gs.toArray.mapM fun g => do
    try goalJson g catch e => return Json.mkObj [("id", toString g.name), ("error", ← e.toMessageData.toString)])

/-- Names of the hypotheses that the finished proof of each goal this step
closes (or replaces) mentions. `fin` is the metavariable context at the end
of the proof, where every goal is assigned. -/
def usedHyps (fin : MetavarContext) (ti : TacticInfo) : MetaM Json := do
  setMCtx fin
  let mut acc : Array String := #[]
  for g in ti.goalsBefore do
    if ti.goalsAfter.contains g then continue
    let some decl := (← getMCtx).findDecl? g | continue
    let pf ← instantiateMVars (mkMVar g)
    for fv in (collectFVars {} pf).fvarIds do
      if let some ld := decl.lctx.find? fv then
        let n := hypName ld.userName
        unless acc.contains n do acc := acc.push n
  return toJson acc

/-- Hypotheses (propositions) that this step adds to a goal and that the
finished proof of that goal never mentions. -/
def unusedNew (fin : MetavarContext) (ti : TacticInfo) : MetaM Json := do
  setMCtx fin
  let some g0 := ti.goalsBefore.head? | return toJson (#[] : Array String)
  let some d0 := fin.findDecl? g0 | return toJson (#[] : Array String)
  let mut acc : Array String := #[]
  for g in ti.goalsAfter do
    if ti.goalsBefore.contains g then continue
    let some decl := fin.findDecl? g | continue
    unless ← g.isAssigned <||> g.isDelayedAssigned do continue
    let pf ← instantiateMVars (mkMVar g)
    if pf.hasExprMVar then continue   -- not finished (error or `sorry`): say nothing
    for ld in decl.lctx do
      if ld.isImplementationDetail || d0.lctx.contains ld.fvarId then continue
      -- reverted and reintroduced unchanged (`rw ... at`, `subst`): not new
      if let some od := d0.lctx.findFromUserName? ld.userName then
        if (← instantiateMVars od.type) == (← instantiateMVars ld.type) then continue
      let isProp ← withLCtx decl.lctx decl.localInstances (try Meta.isProp ld.type catch _ => pure false)
      if isProp && !pf.containsFVar ld.fvarId then
        let n := hypName ld.userName
        unless acc.contains n do acc := acc.push n
  return toJson acc

/-- The metavariable context at the end of the proof: the state after the
last top-level tactic block (one not nested in another tactic step). Nested
steps can record speculative states, so they are not used. -/
partial def finalMCtx (t : InfoTree) : MetavarContext :=
  (go t).getD {}
where
  go : InfoTree → Option MetavarContext
    | .context _ t => go t
    | .hole _ => none
    | .node (.ofTacticInfo ti) _ => some ti.mctxAfter
    | .node _ cs => cs.foldl (fun acc c => (go c).orElse fun _ => acc) none

def constJson (n : Name) : MetaM Json := do
  let env ← getEnv
  let some ci := env.find? n | return Json.mkObj [("name", toString n)]
  let ty ← try ppS ci.type catch _ => pure "?"
  let doc ← findDocString? env n
  let mod := (env.getModuleIdxFor? n).map fun i => toString env.header.moduleNames[i.toNat]!
  return Json.mkObj [("name", toString n), ("type", ty), ("doc", doc.getD ""),
    ("module", mod.getD ""), ("theorem", ci matches .thmInfo _)]

/-- Walk an info tree. Returns the steps found at this level and the
constants named by identifiers that are not yet claimed by a step. -/
partial def walk (fin : MetavarContext) (ctx? : Option ContextInfo) : InfoTree → IO (Array Json × Array Name)
  | .context i t => walk fin (i.mergeIntoOuter? ctx?) t
  | .hole _ => return (#[], #[])
  | .node i cs => do
    let inner? := i.updateContext? ctx?
    let mut steps := #[]
    let mut consts := #[]
    for ch in cs do
      let (s, k) ← walk fin inner? ch
      steps := steps ++ s
      consts := consts ++ k
    match i, ctx? with
    | .ofTermInfo ti, some _ =>
      if ti.stx.isIdent && (ti.stx.getPos? true).isSome then
        if let .const n _ := ti.expr.getAppFn then
          consts := consts.push n
      return (steps, consts)
    | .ofTacticInfo ti, some ctx =>
      if groupingKinds.contains ti.stx.getKind then return (steps, consts)
      let some pos := ti.stx.getPos? true | return (steps, consts)
      let some tail := ti.stx.getTailPos? true | return (steps, consts)
      -- A macro whose expansion keeps the same source range: keep one step.
      if steps.size == 1 then
        if let some s := steps[0]? then
          if s.getObjValD "start" == toJson pos.byteIdx && s.getObjValD "end" == toJson tail.byteIdx then
            steps := (s.getObjValD "children").getArr?.toOption.getD #[]
      let before ← ctx.runMetaM {} (goalsJson ti.mctxBefore ti.goalsBefore)
      let after ← ctx.runMetaM {} (goalsJson ti.mctxAfter ti.goalsAfter)
      let uniq := consts.foldl (fun (acc : Array Name) n => if acc.contains n then acc else acc.push n) #[]
      let cj ← ctx.runMetaM {} (uniq.mapM constJson)
      let used ← ctx.runMetaM {} (try usedHyps fin ti catch _ => pure (Json.arr #[]))
      let unused ← ctx.runMetaM {} (try unusedNew fin ti catch _ => pure (Json.arr #[]))
      let step := Json.mkObj [
        ("kind", toString ti.stx.getKind), ("start", pos.byteIdx), ("end", tail.byteIdx),
        ("before", before), ("after", after), ("consts", Json.arr cj), ("used", used), ("unused", unused),
        ("children", Json.arr steps)]
      return (#[step], #[])
    | _, _ => return (steps, consts)

/-- The first (outermost) tactic step of a tree. -/
partial def firstTactic? : InfoTree → Option (ContextInfo × TacticInfo)
  | t => (t.foldInfo (init := none) fun ctx i acc =>
      match acc, i with
      | none, .ofTacticInfo ti => some (ctx, ti)
      | _, _ => acc)

/-- Hypotheses of the statement (propositions) that the finished proof never uses. -/
def unusedStatementHyps (fin : MetavarContext) (ti : TacticInfo) : MetaM Json := do
  setMCtx fin
  let some g := ti.goalsBefore.head? | return toJson (#[] : Array String)
  let some decl := fin.findDecl? g | return toJson (#[] : Array String)
  let pf ← instantiateMVars (mkMVar g)
  if pf.hasExprMVar then return toJson (#[] : Array String)
  let mut acc : Array String := #[]
  for ld in decl.lctx do
    if ld.isImplementationDetail then continue
    let isProp ← withLCtx decl.lctx decl.localInstances (try Meta.isProp ld.type catch _ => pure false)
    if isProp && !pf.containsFVar ld.fvarId then acc := acc.push (hypName ld.userName)
  return toJson acc

/-- Names bound by the binders of a declaration's signature (before the colon). -/
def sigBinderNames (cmd : Syntax) : Array Name :=
  let binderKinds := [``Lean.Parser.Term.explicitBinder, ``Lean.Parser.Term.implicitBinder,
    ``Lean.Parser.Term.strictImplicitBinder, ``Lean.Parser.Term.instBinder]
  match cmd.find? (fun s => s.getKind == ``Lean.Parser.Command.declSig ||
      s.getKind == ``Lean.Parser.Command.optDeclSig) with
  | none => #[]
  | some sig => sig[0].getArgs.foldl (init := #[]) fun acc b =>
      if binderKinds.contains b.getKind then
        acc ++ (b[1].getArgs.filter (·.isIdent)).map (·.getId) ++ (if b[1].isIdent then #[b[1].getId] else #[])
      else acc

/-- Hypotheses of the signature (propositions) that the finished proof term
never uses, read off the declaration's value: exact, and the same for tactic
and term proofs. `none` if the value is missing or contains `sorry`. -/
def unusedSigHyps (declName : Name) (names : Array Name) : MetaM (Option (Array String)) := do
  let some ci := (← getEnv).find? declName | return none
  let some v := ci.value? (allowOpaque := true) | return none
  if v.hasSorry then return none
  lambdaTelescope v fun xs body => do
    let mut acc : Array String := #[]
    for i in [0:xs.size] do
      let x := xs[i]!
      let ld ← x.fvarId!.getDecl
      unless names.contains ld.userName do continue
      unless ← (try Meta.isProp ld.type catch _ => pure false) do continue
      let mut later := false
      for y in xs.extract (i + 1) xs.size do
        if (← inferType y).containsFVar x.fvarId! then later := true
      if !later && !body.containsFVar x.fvarId! then acc := acc.push (hypName ld.userName)
    return some acc

def rootStx? : InfoTree → Option Syntax
  | .context _ t => rootStx? t
  | .node (.ofCommandInfo ci) _ => some ci.stx
  | _ => none

def rootCtx? : InfoTree → Option ContextInfo
  | .context i _ => i.mergeIntoOuter? none
  | _ => none

end LeanPaper

namespace LeanPaper

def errJson (decl : Name) (msg : String) : Json :=
  Json.mkObj [("decl", toString decl), ("error", msg)]

/-- Libraries whose declarations are not listed one by one in `trust`; their axioms still count. -/
def libraryRoots : List Name :=
  [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph,
   `LeanSearchClient, `Cli]

/-- Constants a declaration mentions in its statement, its value or its constructors. -/
def directUses (ci : ConstantInfo) : Array Name :=
  let v := match ci.value? (allowOpaque := true) with
    | some v => v.getUsedConstants
    | none => #[]
  let c := match ci with
    | .inductInfo i => i.ctors.toArray
    | .ctorInfo i => #[i.induct]
    | .recInfo i => i.all.toArray
    | _ => #[]
  ci.type.getUsedConstants ++ v ++ c

/-- What the proof of `declName` rests on, read off the checked environment and so independent
of which declarations were asked for: all axioms (`sorryAx` if anything below it is unproved),
and every declaration outside the standard libraries that it uses, directly or not. The modules
under the roots in `$LEANPAPER_EXTERNAL` are other packages: of those only what the project itself
uses is listed, with its doc comment, and not what lies below it. -/
def trustJson (declName : Name) : MetaM Json := do
  let env ← getEnv
  let axioms ← collectAxioms declName
  let extRoots := (((← IO.getEnv "LEANPAPER_EXTERNAL").getD "").splitOn ",").map String.toName
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let isLocal (n : Name) : Bool := match modOf n with
    | some m => !libraryRoots.contains m.getRoot
    | none => true
  let isExternal (n : Name) : Bool := match modOf n with
    | some m => extRoots.contains m.getRoot
    | none => false
  let mut seen : NameSet := NameSet.empty.insert declName
  let mut todo := #[declName]
  let mut out : Array Json := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    let some ci := env.find? n | continue
    let external := isExternal n
    let used := if external then #[] else directUses ci
    let mut uses : Array Name := #[]
    for u in used do
      if u != n && isLocal u && env.contains u && !uses.contains u then
        uses := uses.push u
        unless seen.contains u do
          seen := seen.insert u
          todo := todo.push u
    let range ← findDeclarationRanges? n
    let kind := match ci with
      | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .quotInfo _ => "quot"
    let sig ← if range.isSome then (try pure (toString (← PrettyPrinter.ppSignature n).fmt) catch _ => pure "") else pure ""
    -- a gap inside another package shows only in the axioms
    let below ← if external && axioms.contains ``sorryAx then collectAxioms n else pure #[]
    let gap := used.contains ``sorryAx || below.contains ``sorryAx
    let doc ← if external then findDocString? env n else pure none
    let doc := doc.getD ""
    out := out.push <| Json.mkObj [("id", toString n), ("name", toString (privateToUserName n)), ("kind", kind),
      ("module", ((modOf n).map toString).getD ""), ("signature", sig),
      ("line", toJson (range.map (·.range.pos.line))), ("endLine", toJson (range.map (·.range.endPos.line))),
      ("sorry", gap), ("external", external), ("doc", doc), ("uses", toJson (uses.map toString))]
  return Json.mkObj [("lean", Lean.versionString), ("axioms", toJson (axioms.map toString)), ("decls", Json.arr out)]

/-- The JSON record for one declaration of the processed file. -/
def extractDecl (file : String) (inputCtx : Parser.InputContext) (env : Environment)
    (trees : Array InfoTree) (errors : Json) (declName : Name) : IO Json := do
  -- `private` declarations live under a mangled name.
  -- `private` declarations live under a mangled name; a short name (no
  -- namespace) is resolved against the declarations of this file.
  let declName := if env.contains declName then declName
    else if env.contains (mkPrivateName env declName) then mkPrivateName env declName
    else
      let suffix := declName.components
      let hits := env.constants.foldStage2 (fun (acc : Array Name) n _ =>
        let c := (privateToUserName n).components
        if !(privateToUserName n).isInternal && c.length ≥ suffix.length && c.drop (c.length - suffix.length) == suffix
        then acc.push n else acc) #[]
      if hits.size == 1 then hits[0]! else declName
  let ranges? ← match ← ((findDeclarationRanges? declName : CoreM _).run' { fileName := file, fileMap := inputCtx.fileMap } { env }).toBaseIO with
    | .ok r => pure r
    | .error _ => pure none
  let some ranges := ranges? | return errJson declName s!"declaration {declName} not found in {file}"
  let declPos := inputCtx.fileMap.ofPosition ranges.range.pos
  let some tree := trees.find? fun t =>
      match rootStx? t with
      | some stx => match stx.getPos? true, stx.getTailPos? true with
        | some a, some b => a ≤ declPos && declPos < b
        | _, _ => false
      | none => false
    | return errJson declName s!"no info tree for {declName}"
  let cmdStx := (rootStx? tree).get!
  let some ctx := rootCtx? tree | return errJson declName "no command context"
  let ctx := { ctx with env }
  let sig ← ctx.runMetaM {} (do return toString (← PrettyPrinter.ppSignature declName).fmt)
  let doc ← findDocString? env declName
  let fin := finalMCtx tree
  let (steps, consts) ← walk fin none tree
  -- constants named outside any tactic step (term-mode proofs)
  let uniq := consts.foldl (fun (acc : Array Name) n => if acc.contains n then acc else acc.push n) #[]
  let cj ← ctx.runMetaM {} ((uniq.extract 0 40).mapM constJson)
  let fromValue ← ctx.runMetaM {} (try unusedSigHyps declName (sigBinderNames cmdStx) catch _ => pure none)
  let (unusedHyps, how) ← match fromValue with
    | some a => pure (toJson a, "value")
    | none => match firstTactic? tree with
      | some (c, ti) => do
        let j ← c.runMetaM {} (try unusedStatementHyps fin ti catch _ => pure (Json.arr #[]))
        pure (j, "tactic")
      | none => pure (Json.arr #[], "none")
  let trust ← ctx.runMetaM {} (try trustJson declName catch _ => pure Json.null)
  return Json.mkObj [
    ("trust", trust), ("decl", toString (privateToUserName declName)), ("file", file), ("signature", sig), ("doc", doc.getD ""),
    ("start", (cmdStx.getPos? true).get!.byteIdx), ("end", (cmdStx.getTailPos? true).get!.byteIdx),
    ("steps", Json.arr steps), ("consts", Json.arr cj), ("unusedHyps", unusedHyps), ("unusedHypsFrom", how),
    ("errors", errors)]

end LeanPaper

open LeanPaper in
/-- `lean --run LeanPaper.lean --trust Module Decl`: only what `Decl` rests on, read from the
compiled project with every proof loaded (a file that begins with `module` does not see the
proofs of what it imports, so elaborating it is not enough). -/
def trustMain (mod decl : Name) : IO UInt32 := do
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := mod, importAll := true }] {} (trustLevel := 1024) (loadExts := true)
  let name? := if env.contains decl then some decl else
    env.constants.map₁.fold (fun acc n _ =>
      if acc.isNone && isPrivateName n && privateToUserName n == decl then some n else acc) none
  let some name := name? | IO.eprintln s!"{decl} is not in {mod}"; return 1
  let (j, _) ← ((trustJson name).run'.toIO { fileName := "<trust>", fileMap := default } { env })
  IO.println (Json.compress j)
  return 0

open LeanPaper in
/-- `lean --run LeanPaper.lean File.lean Decl1 Decl2 ...`: one JSON line per declaration. -/
def main (args : List String) : IO UInt32 := do
  if let ["--trust", m, d] := args then return ← trustMain m.toName d.toName
  let (file, decls) ← match args with
    | f :: d :: ds => pure (f, d :: ds)
    | _ => throw (IO.userError "usage: lake env lean --run LeanPaper.lean <File.lean> <Decl.name> ...")
  let input ← IO.FS.readFile file
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx (trustLevel := 1024)
    (mainModule := `LeanPaperTarget)
  let s ← IO.processCommands inputCtx parserState (Command.mkState env messages {})
  let msgs ← s.commandState.messages.toList.filterMapM fun m => do
    if m.severity == .error then
      let p := m.pos
      return some (Json.mkObj [("line", p.line), ("col", p.column), ("text", truncate (← m.data.toString) 600)])
    else return none
  let trees := s.commandState.infoState.trees.toArray
  for d in decls do
    let j ← try extractDecl file inputCtx s.commandState.env trees (Json.arr msgs.toArray) d.toName
      catch e => pure (errJson d.toName (toString e))
    IO.println (Json.compress j)
  return 0
