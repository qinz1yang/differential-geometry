# Modifications Log — GrushkoNeumannTheorem (Marshall Hall / Grushko port)

Tracks modifications made in this project to the ported GrushkoNeumannTheorem sources, per Apache License 2.0 §4(b)
where applicable.

## Provenance (as recorded in the file headers)

- "Ported for the team Lake library; proof bodies and declaration names retained. Module imports, diagnostic #print
  commands, and original autoImplicit setting adapted. See docs/geometrization/BASELINE_PROVENANCE.json."
- **Gap (reported to the owner, 2026-11-07):** `docs/geometrization/BASELINE_PROVENANCE.json` is not in this
  repository (absent since the files were added in commit `6c91191991`); the upstream source, authors and license
  record must be supplied from the original source.

## Entries

### 2026-11-07 — compiler-warning cleanup (owner authorization 2026-11-07)

**Files**:
- `MarshallHall/Grushko.lean` (unnecessarySimpa 1)
- `MarshallHall/GrushkoEdge.lean` (letI/haveI 4, unusedSectionVars 2)
- `MarshallHall/GrushkoFold.lean` (unnecessarySimpa 1, unusedSectionVars 7, unusedVar 1)
- `MarshallHall/GrushkoFoldStep.lean` (classDefReducible 2, deprecated 17, letI/haveI 5, unnecessarySimpa 2, unusedSectionVars 27, unusedSimpArg 1, unusedVar 4)
- `MarshallHall/GrushkoFull.lean` (letI/haveI 16, unusedSectionVars 3, unusedVar 2)
- `MarshallHall/GrushkoGraph.lean` (letI/haveI 1, unusedSectionVars 2, unusedSimpArg 2)
- `MarshallHall/GrushkoInvariant.lean` (unusedSectionVars 4)
- `MarshallHall/GrushkoReduction.lean` (deprecated 2, unusedSectionVars 7, unusedSimpArg 6)
- `MarshallHall/GrushkoReductionChain.lean` (letI/haveI 8, unusedVar 4)
- `MarshallHall/GrushkoRemove.lean` (classDefReducible 2, letI/haveI 9, unnecessarySimpa 2, unusedSectionVars 10, unusedSimpArg 8)
- `MarshallHall/GrushkoRose.lean` (unusedSectionVars 5, unusedSimpArg 1)
- `MarshallHall/GrushkoUnfold.lean` (classDefReducible 2, letI/haveI 49, unnecessarySimpa 1, unusedSectionVars 10, unusedSimpArg 9)
- `MarshallHall/GrushkoUnsafe.lean` (letI/haveI 15)

**Change**: warnings of the Lean/Mathlib linters removed at their reported positions; no conclusion, object,
declaration name or module changed: `let`/`have` for `letI`/`haveI` in proofs; current names for deprecated
lemmas; unused simp arguments and no-op tactics removed; `simp` for `simpa` where `simp` already closes the goal;
`omit ... in` for section instance variables a
theorem does not use (those theorems lose the unused instance arguments — recorded as `generalized` rows of the
project's statement gate); `@[instance_reducible]` on class-typed definitions; `theorem` for a proposition-valued
`def`; unused proof-local names prefixed with `_`. Each modified file carries a dated change notice. Tool:
`tools/xdiag.py` (positions from the build of the DifferentialGeometry tree `57401c9aaad0`). Original authors,
copyright and license terms are unchanged.

### 2026-11-07 — compiled linter repairs (worker packets, round c1)

**Files**:
- `MarshallHall/Grushko.lean` (packet x-ext-008): statements changed only as the declaration linters require (unused arguments removed; a simp lemma's left-hand side in simp normal form), each recorded in the project's statement gate; no object or declaration name changed; proof edits for the remaining compiler warnings
- `MarshallHall/GrushkoEdge.lean` (packet x-ext-009): statements changed only as the declaration linters require (unused arguments removed; a simp lemma's left-hand side in simp normal form), each recorded in the project's statement gate; no object or declaration name changed; proof edits for the remaining compiler warnings
- `MarshallHall/GrushkoFold.lean` (packet x-ext-010): statements changed only as the declaration linters require (unused arguments removed; a simp lemma's left-hand side in simp normal form), each recorded in the project's statement gate; no object or declaration name changed; proof edits for the remaining compiler warnings
- `MarshallHall/GrushkoFoldStep.lean` (packet x-ext-011): further `omit ... in` lines (theorems lose instance arguments they do not use); `@[simp]` removed from lemmas the simpNF linter rejects; statements changed only as the declaration linters require (unused arguments removed; a simp lemma's left-hand side in simp normal form), each recorded in the project's statement gate; no object or declaration name changed; proof edits for the remaining compiler warnings
- `MarshallHall/GrushkoFull.lean` (packet x-ext-012): the unscoped `maxHeartbeats` option removed (the proofs run within the default limit); proof edits for the remaining compiler warnings
- `MarshallHall/GrushkoGeneral.lean` (packet x-ext-013): statements changed only as the declaration linters require (unused arguments removed; a simp lemma's left-hand side in simp normal form), each recorded in the project's statement gate; no object or declaration name changed; proof edits for the remaining compiler warnings
- `MarshallHall/GrushkoReduction.lean` (packet x-ext-016): proof edits for the remaining compiler warnings
- `MarshallHall/GrushkoReductionChain.lean` (packet x-ext-017): the unscoped `maxHeartbeats` option removed (the proofs run within the default limit); proof edits for the remaining compiler warnings
- `MarshallHall/GrushkoRemove.lean` (packet x-ext-018): further `omit ... in` lines (theorems lose instance arguments they do not use); statements changed only as the declaration linters require (unused arguments removed; a simp lemma's left-hand side in simp normal form), each recorded in the project's statement gate; no object or declaration name changed; proof edits for the remaining compiler warnings
- `MarshallHall/GrushkoRose.lean` (packet x-ext-019): statements changed only as the declaration linters require (unused arguments removed; a simp lemma's left-hand side in simp normal form), each recorded in the project's statement gate; no object or declaration name changed; proof edits for the remaining compiler warnings
- `MarshallHall/GrushkoUnfold.lean` (packet x-ext-020): further `omit ... in` lines (theorems lose instance arguments they do not use); statements changed only as the declaration linters require (unused arguments removed; a simp lemma's left-hand side in simp normal form), each recorded in the project's statement gate; no object or declaration name changed; proof edits for the remaining compiler warnings
- `MarshallHall/GrushkoUnsafe.lean` (packet x-ext-021): further `omit ... in` lines (theorems lose instance arguments they do not use); statements changed only as the declaration linters require (unused arguments removed; a simp lemma's left-hand side in simp normal form), each recorded in the project's statement gate; no object or declaration name changed; proof edits for the remaining compiler warnings

**Change**: the remaining compiler warnings and declaration-linter findings of these files removed after native compilation and linting of each file; no conclusion, object, declaration name or module changed. Statement-level changes (removed unused arguments) are recorded as `generalized`/`argdrop` rows of the project's statement gate. Original authors, copyright and license terms are unchanged.

### 2026-11-07 — integration repairs (batch 2, round 3; each file compiled natively before integration)

**Files**:
- `MarshallHall/GrushkoEdge.lean`: `[Fintype …]` instance arguments the statement does not use replaced by `[Finite …]` (`Fintype.ofFinite` in the proof; the statement becomes more general)
- `MarshallHall/GrushkoFull.lean`: a call adapted to the removed unused argument `hcard₁` of `exists_removed_of_unfold_fold`
- `MarshallHall/GrushkoInvariant.lean`: `omit … in` for section instance variables a theorem does not use
- `MarshallHall/GrushkoRemove.lean`: further `omit … in` lines for section instance variables theorems no longer use
- `MarshallHall/GrushkoUnfold.lean`: `[∀ a b, Fintype (a ⟶ b)]` the statement does not use replaced by `[∀ a b, Finite (a ⟶ b)]` (`Fintype.ofFinite` in the proof; the statement becomes more general)
- `MarshallHall/GrushkoUnsafe.lean`: `[Fintype …]` instance arguments the statement does not use replaced by `[Finite …]` (`Fintype.ofFinite` in the proof); `hV` added to an `omit … in` line

No conclusion, object or declaration name changed; statement-level changes (Fintype → Finite, removed arguments) are recorded as rows of the project's statement gate. Original authors, copyright and license terms are unchanged.

### 2026-11-07 — integration repairs (batch 2, round 4; compiled natively before integration)

- `MarshallHall/GrushkoRemove.lean`: in `removeReverseFree`, the `[Fintype …]` instance arguments the statement does not use replaced by `[Finite …]` (`Fintype.ofFinite` in the proof); recorded in the project's statement gate. Original authors, copyright and license terms are unchanged.

### 2026-12-06 — Lean 4.36.0 / Mathlib v4.36.0 migration

**Files** (each carries a change notice at its top):
- `MarshallHall/Grushko.lean`: follows Mathlib v4.36.0 renamings / API replacements `Abelianization.of` → `Group.Abelianization.of`
- `MarshallHall/GrushkoFull.lean`: adjusts proof steps to the changed lemma forms
- `MarshallHall/GrushkoReductionChain.lean`: adjusts proof steps to the changed lemma forms

**Change**: adapted to Lean 4.36.0 and Mathlib v4.36.0 (the project's move from Lean 4.35.0 and the Mathlib release it pinned). Proofs were repaired for the changed Mathlib API; no theorem, definition or mathematical argument was changed in meaning.
Statements whose meaning changes: none. Original copyright, license headers, NOTICE and attribution are unchanged.

