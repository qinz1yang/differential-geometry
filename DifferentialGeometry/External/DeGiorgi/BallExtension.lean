/- Modified 2026-11-07 by the DifferentialGeometry project (Apache-2.0 §4(b) change notice): compiler-warning and declaration-lint cleanup. Further 2026-11-07 changes (compiled linter repairs): statements changed only as the declaration linters require (unused arguments removed; a simp lemma's left-hand side in simp normal form), each recorded in the project's statement gate; no object or declaration name changed; proof edits for the remaining compiler warnings. See MODIFICATIONS.md. -/
-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
module

public import DifferentialGeometry.External.DeGiorgi.BallExtension.SmoothApproximation

@[expose] public section

/-!
# Chapter 02: Ball Extension

This file collects the main extension estimates built from the core, geometry,
rough-input, and smooth-approximation layers.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DeGiorgi

-- === Main extension estimates ===
-- Pre-compiled in the geometry file where PiLp instance synthesis is already resolved.


end DeGiorgi
