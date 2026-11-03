module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.SphereChord
public import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderMetric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

local instance chordSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem sphere2_exists_chord_controlled_curve (p q : SpatialNeckSphere) :
    ∃ (L : ℝ) (γ : ℝ → SpatialNeckSphere),
      L ∈ Icc 0 Real.pi ∧ L ≤ Real.pi / 2 * ‖(p : EuclideanSpace ℝ (Fin 3)) - q‖ ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ t : ℝ, (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
        (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = L ^ 2 :=
  DifferentialGeometry.Geometry.roundSphere_exists_chord_controlled_geodesic p q

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
