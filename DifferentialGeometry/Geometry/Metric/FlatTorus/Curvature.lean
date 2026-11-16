module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBound
public import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.FlatTorus

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem torMetric_rm04 (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (y : DifferentialGeometry.FlatTorus.Tor Λ)
    (v w : TangentSpace 𝓘(ℝ, E3) y) :
    metricRm04StandardAt (DifferentialGeometry.FlatTorus.torMetric Λ) y v w w v = 0 := by
  obtain ⟨x, rfl⟩ := DifferentialGeometry.FlatTorus.torPi_surjective Λ y
  let hD := (DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ).mfderivToContinuousLinearEquiv (n := ∞)
    (by decide : (∞ : WithTop ℕ∞) ≠ 0) x
  have hcoe : (hD : TangentSpace 𝓘(ℝ, E3) x →L[ℝ] TangentSpace 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ x)) =
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) x :=
    (DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ).mfderivToContinuousLinearEquiv_coe (n := ∞)
      (by decide : (∞ : WithTop ℕ∞) ≠ 0) x
  have hv : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) x (hD.symm v) = v := by
    rw [← hcoe]; exact hD.apply_symm_apply v
  have hw : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) x (hD.symm w) = w := by
    rw [← hcoe]; exact hD.apply_symm_apply w
  have h := metricRm04StandardAt_localPullMetric (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torPi Λ)
    (DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ) x (hD.symm v) (hD.symm w) (hD.symm w) (hD.symm v)
  rw [hv, hw, DifferentialGeometry.FlatTorus.torMetric_localPull] at h
  rw [← h]
  simp only [metricRm04StandardAt_apply, euclideanMetric_metricRm04At_eq_zero]
  rfl

theorem torMetric_sectional (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (y : DifferentialGeometry.FlatTorus.Tor Λ) {K : ℝ} (hK : K ≤ 0) :
    SectionalBoundedBelowAt (DifferentialGeometry.FlatTorus.torMetric Λ) y K := by
  have h0 : SectionalBoundedBelowAt (DifferentialGeometry.FlatTorus.torMetric Λ) y 0 := by
    intro v w
    rw [zero_mul, torMetric_rm04 Λ y v w]
  exact h0.mono hK

end DifferentialGeometry.FlatTorus
