module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldEuclidCorners

public section

set_option autoImplicit false
noncomputable section

open Set
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace DifferentialGeometry.Analysis

theorem strictMonoOn_innerRadial {p : ℕ} (hp : 1 ≤ p) {a b r₀ : ℝ} (hab : a < b) (hb : b ≤ 1)
    (hr₀ : r₀ < 1) : StrictMonoOn (innerRadial p a b r₀) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (Geometry.Euclidean.EuclidShape.contDiff_innerRadial p a b r₀).continuous.continuousOn (fun x hx => ?_)
  rw [interior_Ici] at hx
  obtain ⟨S', hS', h⟩ := exists_hasDerivAt_innerRadial hp hab hb hr₀ hx
  rw [h.deriv]
  exact hS'

end DifferentialGeometry.Analysis
