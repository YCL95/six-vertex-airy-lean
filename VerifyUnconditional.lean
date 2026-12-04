import SixVertexJams
import AggarwalHuang
import Lean
import Lean.Util.CollectAxioms

/-!
# Unconditional Verification of the Six-Vertex Airy Line Ensemble Limit and Aggarwal–Huang Characterization

This audit module imports the full `SixVertexJams` and `AggarwalHuang` libraries and verifies:
1. `SixVertexJams.LineEnsemble.aggarwalHuang_characterization` is a kernel-checked `theorem` (not an `axiom`).
2. Neither `SixVertexJams` nor `AggarwalHuang` declares any custom `axiom`.
3. Every single `SixVertexJams.*` and `AggarwalHuang.*` declaration in the environment (and every
   target listed in `AxiomAudit.lean` and `Audit.lean`), together with its full transitive kernel
   dependency closure, exists in `env.toKernelEnv` and depends exclusively on subsets of Lean's
   three standard logical axioms `[propext, Classical.choice, Quot.sound]`.
-/

open Lean Elab Command

private def parsePrintAxiomTargets (contents : String) : IO (Array Name) := do
  let mut targets : Array Name := #[]
  for (raw, i) in (contents.splitOn "\n").zipIdx do
    let line := raw.trim
    if line.isEmpty then continue
    let words := (line.splitOn " ").filter (· != "")
    match words with
    | ["import", _] => pure ()
    | ["#print", "axioms", name] => targets := targets.push name.toName
    | _ => throw <| IO.userError s!"Unexpected line {i + 1}: {line}"
  return targets

#eval show CommandElabM Unit from do
  let env ← getEnv
  let kenv := env.toKernelEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

  -- 1. Verify bridge theorem status (must be TheoremInfo, not AxiomInfo)
  match kenv.find? ``SixVertexJams.LineEnsemble.aggarwalHuang_characterization with
  | some (.thmInfo _) =>
    IO.println "PASS [1/4]: SixVertexJams.LineEnsemble.aggarwalHuang_characterization is a kernel TheoremInfo."
  | some _ =>
    throwError "FAIL: aggarwalHuang_characterization is not a TheoremInfo!"
  | none =>
    throwError "FAIL: aggarwalHuang_characterization not found in kernel environment!"

  -- 2. Enumerate all project declarations and check for any custom axioms
  let mut svjDecls : Array Name := #[]
  let mut ahDecls : Array Name := #[]
  let mut customProjectAxioms : Array Name := #[]
  for (name, cinfo) in env.constants.toList do
    let isSVJ := (`SixVertexJams).isPrefixOf name
    let isAH := (`AggarwalHuang).isPrefixOf name
    if isSVJ then svjDecls := svjDecls.push name
    if isAH then ahDecls := ahDecls.push name
    if (isSVJ || isAH) then
      if let .axiomInfo _ := cinfo then
        customProjectAxioms := customProjectAxioms.push name
  unless customProjectAxioms.isEmpty do
    throwError s!"FAIL: Custom project axioms found: {customProjectAxioms}"
  IO.println s!"PASS [2/4]: 0 custom project axioms across {svjDecls.size} SixVertexJams and {ahDecls.size} AggarwalHuang declarations."

  -- 3. Parse AxiomAudit.lean and Audit.lean targets and verify all exist in kernel env
  let svjTargets ← liftIO <| parsePrintAxiomTargets (← IO.FS.readFile "AxiomAudit.lean")
  let ahTargets ← liftIO <| parsePrintAxiomTargets (← IO.FS.readFile "Audit.lean")
  for n in svjTargets ++ ahTargets do
    unless (kenv.find? n).isSome do
      throwError s!"FAIL: Listed audit target missing from kernel env: {n}"
  IO.println s!"PASS [3/4]: All {svjTargets.size} AxiomAudit.lean targets and {ahTargets.size} Audit.lean targets exist in kernel env."

  -- 4. Run official CollectAxioms with shared state over ALL project declarations + all audit targets
  let allTargets := svjDecls ++ ahDecls ++ svjTargets ++ ahTargets
  let collectAll : CollectAxioms.M Unit := do
    for n in allTargets do
      CollectAxioms.collect n
  let (_, state) := (collectAll.run env).run {}
  for n in state.visited do
    unless (kenv.find? n).isSome do
      throwError s!"FAIL: Visited dependency missing from kernel env: {n}"
  for ax in state.axioms do
    unless allowed.contains ax do
      throwError s!"FAIL: Disallowed axiom in dependency closure: {ax}"
  IO.println s!"PASS [4/4]: Visited {state.visited.toList.length} total kernel declarations; axiom union is strictly {state.axioms}."

-- Headline unconditional Six-Vertex Airy Limit & Tracy–Widom theorems:
#print axioms SixVertexJams.LineEnsemble.aggarwalHuang_characterization
#print axioms SixVertexJams.Airy.exists_stationaryAiryLaw
#print axioms SixVertexJams.Airy.stationaryAiryLaw_unique
#print axioms SixVertexJams.LineEnsemble.lintegral_stationaryAiryProbe_eq_one
#print axioms SixVertexJams.LineEnsemble.exists_parabolicAiryShift_of_gibbs
#print axioms SixVertexJams.LineEnsemble.tendsto_arcticEnsemble
#print axioms SixVertexJams.ArcticCorner.tendsto_ensembleLaw
#print axioms SixVertexJams.ArcticCorner.tendsto_paperEnsembleLaw
#print axioms SixVertexJams.LineEnsemble.tendsto_normalizedArcticRowLaw_tracyWidom
#print axioms SixVertexJams.LineEnsemble.tracyWidomGUELaw_cdf
#print axioms SixVertexJams.ArcticCorner.interpolatedShape_tendsto_zero
#print axioms SixVertexJams.WindowLowerTail.exists_arctic_row_twoSided_tail
#print axioms SixVertexJams.ArcticCorner.tendsto_fixedRowLogTail_arcticRate
#print axioms SixVertexJams.Inhomogeneous.partition_eq_izergin

-- Headline unconditional Aggarwal–Huang Strong Characterization theorems:
#print axioms AggarwalHuang.strongCharacterization
#print axioms AggarwalHuang.characterization_atCurvature
#print axioms AggarwalHuang.characterization_atSlope
#print axioms AggarwalHuang.zeroSlopeCharacterization
#print axioms AggarwalHuang.characterization_atCurvatureAndSlope
#print axioms AggarwalHuang.sixVertexCharacterization
