# Modifications Log — GraphCoveringTheory (Kurosh subgroup theorem port)

Tracks modifications made in this project to the ported GraphCoveringTheory sources, per Apache License 2.0 §4(b).

## Provenance (as recorded in the file headers)

- Ported for the team Lake library from the GraphCoveringTheory development, "GC revision197 compatibility port"
  (explicit product eta, fixed initial path vertex, legacy definitional transparency), original commit
  `c918a72c5170503c98fd66a0f3116b7bfcd1250c`, license Apache-2.0.
- **Gap (reported to the owner, 2026-11-07):** the headers cite `../LICENSE-GraphCoveringTheory` and
  `docs/geometrization/BASELINE_PROVENANCE.json`; neither file is in this repository (both absent since the files were
  added in commit `6c91191991`). The upstream LICENSE/NOTICE text, authors and source URL must be supplied from the
  original source; nothing here replaces them.

## Entries

### 2026-11-07 — compiler-warning cleanup (owner authorization 2026-11-07)

**Files**:
- `Kurosh.lean` (classDefReducible 2, deprecated 11, letI/haveI 5, unnecessarySimpa 7, unusedSimpArg 1)
- `KuroshActive.lean` (deprecated 1, letI/haveI 1)
- `KuroshCover.lean` (letI/haveI 2, unusedSimpArg 3)
- `KuroshFreeCorollary.lean` (letI/haveI 1)
- `KuroshFreeFiber.lean` (unusedSimpArg 1)
- `KuroshFreePart.lean` (defProp 1, letI/haveI 3, unusedSimpArg 2, unusedTactic 2)
- `KuroshKernel.lean` (unnecessarySimpa 1)
- `KuroshPathEndpoint.lean` (letI/haveI 1)
- `KuroshPathInjective.lean` (letI/haveI 2)
- `KuroshTree.lean` (classDefReducible 1, deprecated 2, letI/haveI 23, unnecessarySimpa 2, unusedVar 1)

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
- `Kurosh.lean` (packet x-ext-001): statements changed only as the declaration linters require (unused arguments removed; a simp lemma's left-hand side in simp normal form), each recorded in the project's statement gate; no object or declaration name changed; proof edits for the remaining compiler warnings
- `KuroshCover.lean` (packet x-ext-002): proof edits for the remaining compiler warnings
- `KuroshCoverLocal.lean` (packet x-ext-003): proof edits for the remaining compiler warnings
- `KuroshFreePart.lean` (packet x-ext-004): proof edits for the remaining compiler warnings
- `KuroshKernel.lean` (packet x-ext-005): proof edits for the remaining compiler warnings
- `KuroshPathRelationInvariant.lean` (packet x-ext-006): statements changed only as the declaration linters require (unused arguments removed; a simp lemma's left-hand side in simp normal form), each recorded in the project's statement gate; no object or declaration name changed; proof edits for the remaining compiler warnings
- `KuroshTree.lean` (packet x-ext-007): proof edits for the remaining compiler warnings

**Change**: the remaining compiler warnings and declaration-linter findings of these files removed after native compilation and linting of each file; no conclusion, object, declaration name or module changed. Statement-level changes (removed unused arguments) are recorded as `generalized`/`argdrop` rows of the project's statement gate. Original authors, copyright and license terms are unchanged.

### 2026-11-07 — integration repairs (batch 2, round 3; each file compiled natively before integration)

**Files**:
- `KuroshActive.lean`: an empty line inside a command removed
- `KuroshCoverConnected.lean`: `simp` followed by `exact h` replaced by the equivalent `simpa using h`
- `KuroshCoverStar.lean`: `simp [mul_assoc]` followed by `exact e` replaced by the equivalent `simpa [mul_assoc] using e`

No conclusion, object or declaration name changed; statement-level changes (Fintype → Finite, removed arguments) are recorded as rows of the project's statement gate. Original authors, copyright and license terms are unchanged.
