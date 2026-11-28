/-
Per-declaration axiom ledger: for every theorem in the imported module cone,
write `name <TAB> axiom,axiom,...` to a TSV file, so the axiom set of each
declaration is data that can be diffed across commits instead of a pass/fail
log line.

`axiom_gate.lean` already computes the same transitive closure and prints
`BAD` for anything outside {propext, Classical.choice, Quot.sound}.  Its output
is a run log: it answers "is the tree clean *now*", not "did the axiom set of
*this* declaration change".  This file is the second question.  The whitelist
check lives in `scripts/axiom-audit`, which runs this ledger and diffs it.

Coverage is the import cone below, exactly as for `axiom_gate.lean`: a module is
gated if it is imported here AND its name starts with one of the gated
prefixes.  Widening the audit means adding imports, not editing the walk.

Run:  lake env lean axiom_ledger.lean           (writes evidence/axiom-ledger.tsv)
      AXIOM_LEDGER_OUT=path lake env lean axiom_ledger.lean
-/
import Mathlib
import BookProof.ChapterBRSTNilpotent
import BookProof.ChapterNavierStokes
import BookProof.ChapterGaugeFixing
import BookProof.ChapterMassGap
import BookProof.ChapterGhostField
import BookProof.FieldStrength.ChapterYangMillsFieldStrength
import BookProof.Sirk.ChapterSirkFinitePrecision
-- Waves S0–S6 of `pcnl.md` (target, prior refresh, SWA, PAC-Bayes, distillation,
-- return stability, correlated-MC error):
import BookProof.MCMC.SatisficingTarget
import BookProof.MCMC.PriorRefreshDoeblin
import BookProof.MCMC.GaussianProductGap
import BookProof.MCMC.IntraBasinSWA
import BookProof.MCMC.PacBayesBasin
import BookProof.MCMC.PosteriorDistillation
import BookProof.MCMC.PolicyDistillationReturn
import BookProof.MCMC.PredictiveErrorFromGap
import BookProof.MCMC.ApproximateKernelError
-- The `BookProof.Qym` Yang-Mills chapters (all 52 tracked top-level modules;
-- `ChapterYangMillsOuterFockFL` imports its `Part1`/`Part2` itself).  These
-- were previously outside the cone: only the magnetic packet was gated, so a
-- `sorry` or a foreign axiom in any other Qym chapter reached `BookProof`
-- without this gate noticing.
import BookProof.Qym.ChapterShiftedVacuumEquivalence
import BookProof.Qym.ChapterYangMillsAbelianEsa
import BookProof.Qym.ChapterYangMillsAbelianFockEsa
import BookProof.Qym.ChapterYangMillsAbelianNoGap
import BookProof.Qym.ChapterYangMillsBandBounds
import BookProof.Qym.ChapterYangMillsCertificateSeam
import BookProof.Qym.ChapterYangMillsCoreBasisGates
import BookProof.Qym.ChapterYangMillsFieldStrengthSplit
import BookProof.Qym.ChapterYangMillsFockFriedrichs
import BookProof.Qym.ChapterYangMillsFockGapChain
import BookProof.Qym.ChapterYangMillsFriedrichs
import BookProof.Qym.ChapterYangMillsFriedrichsLimit
import BookProof.Qym.ChapterYangMillsGaussBosonic
import BookProof.Qym.ChapterYangMillsGaussCasimir
import BookProof.Qym.ChapterYangMillsGaussClosure
import BookProof.Qym.ChapterYangMillsGaussFlow
import BookProof.Qym.ChapterYangMillsGaussForm
import BookProof.Qym.ChapterYangMillsGaussFormComplex
import BookProof.Qym.ChapterYangMillsGaussFormReal
import BookProof.Qym.ChapterYangMillsGaussGenerator
import BookProof.Qym.ChapterYangMillsGaussHamiltonianClosure
import BookProof.Qym.ChapterYangMillsGaussHamiltonianDomain
import BookProof.Qym.ChapterYangMillsGaussParity
import BookProof.Qym.ChapterYangMillsGaussRotationFlow
import BookProof.Qym.ChapterYangMillsGaussSkew
import BookProof.Qym.ChapterYangMillsGaussSkewAdjoint
import BookProof.Qym.ChapterYangMillsGaussSkewAdjointDomain
import BookProof.Qym.ChapterYangMillsGhostSector
import BookProof.Qym.ChapterYangMillsHermite
import BookProof.Qym.ChapterYangMillsHermiteAnalytic
import BookProof.Qym.ChapterYangMillsHermiteSpectrum
import BookProof.Qym.ChapterYangMillsIdxDBound
import BookProof.Qym.ChapterYangMillsMagneticPacket
import BookProof.Qym.ChapterYangMillsMehlerBridge
import BookProof.Qym.ChapterYangMillsMehlerLp
import BookProof.Qym.ChapterYangMillsMehlerProduct
import BookProof.Qym.ChapterYangMillsNonAbelianEsa
import BookProof.Qym.ChapterYangMillsOuterFockFL
import BookProof.Qym.ChapterYangMillsPacketCharge
import BookProof.Qym.ChapterYangMillsPacketFloor
import BookProof.Qym.ChapterYangMillsPolyAnnulus
import BookProof.Qym.ChapterYangMillsPolyBasis
import BookProof.Qym.ChapterYangMillsPolyCore
import BookProof.Qym.ChapterYangMillsPolyCutoff
import BookProof.Qym.ChapterYangMillsPolyGraphNorm
import BookProof.Qym.ChapterYangMillsPolyLpNorm
import BookProof.Qym.ChapterYangMillsPolySelfAdjoint
import BookProof.Qym.ChapterYangMillsPolyTail
import BookProof.Qym.ChapterYangMillsQuarticCoeff
import BookProof.Qym.ChapterYangMillsQuarticEntry
import BookProof.Qym.ChapterYangMillsResolventBudget
import BookProof.Qym.ChapterYangMillsSoftDirections
import BookProof.Qym.ChapterYangMillsSU3
import BookProof.Qym.ChapterYangMillsWeightedGates
import BookProof.Phi4.ChapterScalarPacketFamily

open Lean

/-- The folders the ledger covers.  `Book.` is deliberately excluded (prose
chapters, user rule: never publish from `Book/`). -/
def gateModule (m : Name) : Bool :=
  let s := m.toString
  s.startsWith "BookProof." || s.startsWith "PnpProof." || s.startsWith "UsedRoute."
    || s.startsWith "UnusedRoute." || s.startsWith "RandomMap."

/-- The axioms a declaration may depend on.  `sorryAx` is not in the list, so a
`sorry` shows up in the ledger as a foreign axiom rather than as a separate
finding. -/
def allowedAxiom (n : Name) : Bool :=
  n == `propext || n == `Classical.choice || n == `Quot.sound

run_meta do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let getMod : Name → Option Name := fun n =>
    match env.getModuleIdxFor? n with
    | some idx => modNames[idx.toNat]?
    | none => none
  -- Post-order DFS that memoizes the axiom set of *every* constant it visits,
  -- not only of the gated theorems.  The pre-2026-11-28 walk recomputed a
  -- declaration's whole cone per declaration, which was linear only because
  -- the cone was narrow: with the 51 `BookProof.Qym` chapters gated, adjacent
  -- theorems share almost their entire cone and the run went past 90 minutes
  -- (killed, no ledger written).  Each constant is expanded once here, so the
  -- total work is proportional to the size of the import cone.
  --
  -- A `let rec` inside `Id.run` trips Lean v4.28's evaluator sorry-guard
  -- (`axiom_gate.lean` carries the same note), so the stack is explicit:
  -- `(node, deps, expanded)`, where the `expanded = true` entry is pushed
  -- under its dependencies and popped only after each of them is memoized.
  let closeAll (memo0 : Std.HashMap Name (List Name)) (seeds : List Name) :
      Std.HashMap Name (List Name) := Id.run do
    let mut memo := memo0
    let mut stack : List (Name × List Name × Bool) := seeds.map fun s => (s, [], false)
    while !stack.isEmpty do
      let (u, deps, expanded) := stack.head!
      stack := stack.tail!
      if (memo.get? u).isSome then continue
      if expanded then
        let ax := deps.foldl (fun acc d => acc ++ (memo.get? d).getD []) []
        memo := memo.insert u (ax.eraseDups.mergeSort (fun a b => a.toString < b.toString))
      else
        match env.find? u with
        | some (.axiomInfo _) => memo := memo.insert u [u]
        | none => memo := memo.insert u []
        | some (.thmInfo t) =>
            let ds := t.type.getUsedConstants.toList ++ t.value.getUsedConstants.toList
            stack := ds.map (fun d => (d, [], false)) ++ (u, ds, true) :: stack
        | some (.defnInfo d) =>
            let ds := d.type.getUsedConstants.toList ++ d.value.getUsedConstants.toList
            stack := ds.map (fun d => (d, [], false)) ++ (u, ds, true) :: stack
        | some (.opaqueInfo o) =>
            let ds := o.type.getUsedConstants.toList ++ o.value.getUsedConstants.toList
            stack := ds.map (fun d => (d, [], false)) ++ (u, ds, true) :: stack
        | _ => memo := memo.insert u []
    memo
  let gated :=
    (env.constants.toList.filter fun (n, _) =>
        match getMod n with | some m => gateModule m | none => false).filter fun (_, ci) =>
      match ci with | .thmInfo _ => true | _ => false
  let acc0 : Std.HashMap Name (List Name) × List (Name × List Name) := ({}, [])
  let (_, pairs) := gated.foldl
    (fun acc nci =>
      let out := acc.2
      let n := nci.1
      let memo := closeAll acc.1 [n]
      (memo, out ++ [(n, (memo.get? n).getD [])]))
    acc0
  -- One row per declaration, name first, axioms after a tab.  A clean
  -- declaration gets an empty second field, so the file has one line per
  -- theorem regardless of its footprint and a diff is a line-for-line change.
  --
  -- Rendering is not injective: distinct internal names can print the same
  -- user name — the equation lemmas of a `match` (`pow.match_1.eq_1`) are
  -- generated per wrapper module, and a `_private` name renders as its public
  -- one.  Collisions are merged, not dropped: the row keeps the position of
  -- its first occurrence and the *union* of the closures, so deduplication
  -- can never hide an axiom that one of the colliding names depends on.
  let userOf (n : Name) : String := ((privateToUserName? n).getD n).toString
  let merged : Std.HashMap String (List Name) := pairs.foldl
    (fun m (n, ax) =>
      let un := userOf n
      m.insert un ((((m.get? un).getD []) ++ ax).eraseDups.mergeSort
        (fun a b => a.toString < b.toString)))
    {}
  let names := (pairs.map fun (n, _) => userOf n).eraseDups
  let rows := names.map fun un =>
    s!"{un}\t{",".intercalate (((merged.get? un).getD []).map (·.toString))}"
  let nDecl := names.length
  let nForeign := pairs.foldl (fun k (_, ax) => k + if ax.all allowedAxiom then 0 else 1) 0
  let body := String.intercalate "\n" rows ++ "\n"
  let target ← match ← IO.getEnv "AXIOM_LEDGER_OUT" with
    | some p => pure p
    | none => pure "evidence/axiom-ledger.tsv"
  let path : System.FilePath := target
  if let some dir := path.parent then
    IO.FS.createDirAll dir
  IO.FS.writeFile path body
  logInfo s!"LEDGER: wrote {nDecl} declarations to {path}"
  logInfo s!"LEDGER: {nForeign} with axioms outside the allowed three"
