# Local modifications to selected Tau Ceti source

All selected originals come from commit `3358033ba2fd35f321356dceaf2372a0fd6c0bfd`; SOURCE_MAP.json records exact source hashes. Unified patches reproduce every active implementation and native split. DECLARATION_MAP.json records per-declaration origins and detailed changes.

- Remove Lean 4.34 module/public syntax for the repository's pinned Lean 4.33.1 environment; do not change the dependency/toolchain pins. Preserve original copyright headers and selected declaration documentation.
- Equal-dimensional Sard keeps the established `MeasureTheory.addHaar_image_eq_zero_of_not_surjective_fderivWithin` name and signature. Construct the source Borel structure locally and inline the adapted Haar measure transport proof from `MeasureTheory/Measure/Haar/NormedSpace.lean`. Leave native full Sard and locally Lipschitz regular-value results in their mathematical home.
- Morse genericity exposes selected derivative-bijectivity engines under `TauCeti`, without introducing competing critical-point or Morse definitions. Its dual-dimension helper adapts the finite-dimension source recorded in the map. Native Hessian conversion and the three existing public theorem names remain in `Topology/Morse/Generic`.
- The slice-chart proof keeps the existing `Manifold.IsImmersionAtOfComplement.exists_contMDiffOn_slice_chart` API, native pinned Mathlib immersion charts, source corners and a boundaryless ambient model. Extract its original immersion-coordinate identity and smoothness calculation into shared external lemmas. Both local and parameterized native extension proofs now consume those lemmas. The smooth-embedding corollary and all native extension/gluing theorems remain native.
- Upstream umbrella definitions, unused declarations, unsupported embedding vocabulary, examples and unrelated dependency modules are not copied into the active library. The archive preserves the selected complete original source files for attribution and exact comparison.

## Integral-curve and ODE files from Tau Ceti `680bd1855971` (ported in `41fb0afc97`)

Eight further files come from TauCetiProject/TauCeti commit `680bd1855971` (2026-10-04), at the same paths under
`TauCeti/` (recorded under `integral_curve_port` in SOURCE_MAP.json):

- Vendored here unchanged apart from the module prefix: `Geometry/Manifold/IntegralCurve/{Basic, Extension,
  Maximal}.lean`, `Geometry/Manifold/MFDeriv/Curve.lean`, `Analysis/ODE/{Regularity, UniformTime}.lean`.
- Moved out of this vendor directory to `DifferentialGeometry/Geometry/Manifold/IntegralCurve/` (owner decision
  2026-11-11), each with its Tau Ceti Apache-2.0 header and a modification notice:
  - `Flow.lean`: module-system import and section syntax and module paths adapted; mathematics unchanged.
  - `SmoothDependence.lean`: the local flow comes from DifferentialGeometry's
    `DifferentialGeometry.Analysis.ODE.exists_contDiffAt_integralCurve_family` instead of Tau Ceti's
    `ODE.exists_contDiffAt_localFlow`; Tau Ceti's `Analysis/ODE/InitialCondition` chain is not vendored, so the
    library keeps a single ODE smooth-dependence theory.

### 2026-12-06 — Lean 4.36.0 / Mathlib v4.36.0 migration

**Files** (each carries a change notice at its top):
- `Analysis/Calculus/Sard/EqualDimension.lean`: imports `Mathlib.Analysis.Calculus.FDeriv.Comp` (Mathlib v4.36.0 moved or renamed the modules holding the lemmas it uses)
- `Geometry/Manifold/IntegralCurve/Basic.lean`: elaborates some arguments with `by exact` against their expected type; adjusts proof steps to the changed lemma forms
- `Geometry/Manifold/MFDeriv/Curve.lean`: follows Mathlib v4.36.0 renamings / API replacements `contMDiffAt_totalSpace` → `contMDiffAt_totalSpace_iff`

**Change**: adapted to Lean 4.36.0 and Mathlib v4.36.0 (the project's move from Lean 4.35.0 and the Mathlib release it pinned). Proofs were repaired for the changed Mathlib API; no theorem, definition or mathematical argument was changed in meaning.
Statements whose meaning changes: none. Original copyright, license headers, NOTICE and attribution are unchanged.


**Tau Ceti-derived files outside this directory**: `DifferentialGeometry/Analysis/Calculus/Sard.lean`,
`DifferentialGeometry/Geometry/Manifold/IntegralCurve/Flow.lean` and `DifferentialGeometry/Topology/Morse/Generic.lean` were adapted to
Lean 4.36.0 / Mathlib v4.36.0 in the same way (proofs only, statements unchanged); each now carries a change notice below its original
header.
