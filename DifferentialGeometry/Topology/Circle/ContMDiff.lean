/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Diffeomorph

public section

open scoped Manifold ContDiff

namespace Circle

theorem contMDiff_zpow (n : ℤ) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle => z ^ n) := by
  cases n with
  | ofNat k =>
      change ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle => z ^ (k : ℤ))
      simp only [zpow_natCast]
      exact contMDiff_id.pow k
  | negSucc k =>
      simp only [zpow_negSucc]
      exact (contMDiff_id.pow (k + 1)).inv

end Circle
