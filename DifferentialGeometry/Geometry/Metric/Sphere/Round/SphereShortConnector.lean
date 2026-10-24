import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderMetric
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Basic
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Intrinsic
import DifferentialGeometry.Geometry.Metric.Sphere.Round.SphereChord

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff _root_.Topology RealInnerProductSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

private local instance shortSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem sphere2_exists_unit_orthogonal (p : SpatialNeckSphere) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ ⟪(p : EuclideanSpace ℝ (Fin 3)), v⟫ = 0 :=
  DifferentialGeometry.Geometry.roundSphere_exists_unit_orthogonal p

theorem sphere2_greatCircle_rescaled_speed
    (p : SpatialNeckSphere) (v : EuclideanSpace ℝ (Fin 3))
    (hv : ‖v‖ = 1) (hpv : ⟪(p : EuclideanSpace ℝ (Fin 3)), v⟫ = 0)
    (L t : ℝ) :
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
        (greatCircle p v hv hpv (L * t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => greatCircle p v hv hpv (L * s)) t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => greatCircle p v hv hpv (L * s)) t 1) =
      L ^ 2 :=
  DifferentialGeometry.Geometry.roundSphere_greatCircle_rescaled_speed p v hv hpv L t

theorem sphere2_exists_short_constant_speed_curve (p q : SpatialNeckSphere) :
    ∃ (L : ℝ) (γ : ℝ → SpatialNeckSphere),
      L ∈ Icc 0 Real.pi ∧ ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ ∧
      γ 0 = p ∧ γ 1 = q ∧
      ∀ t : ℝ, (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
        (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = L ^ 2 := by
  obtain ⟨L, γ, hL, -, hγ, h0, h1, hs⟩ :=
    DifferentialGeometry.Geometry.roundSphere_exists_chord_controlled_geodesic p q
  exact ⟨L, γ, hL, hγ, h0, h1, hs⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
