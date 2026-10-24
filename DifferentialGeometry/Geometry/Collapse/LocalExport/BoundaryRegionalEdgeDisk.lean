import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalPacketsOn
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySelections
import DifferentialGeometry.Geometry.Collapse.LocalExport.EdgeDiskPacketFamilySection

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem normalized_volume_and_derivatives {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [SigmaCompactSpace X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E3) x)] [IsRiemannianManifold 𝓘(ℝ, E3) X]
    [IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x)]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hEnorm : IsMetricNorm (I := 𝓘(ℝ, E3)) g) {p : X} {r v b : ℝ} (hr : 0 < r) {K : ℕ}
    (Acurv : ℝ → ℝ)
    (hvol0 : v ≤ (ballVolume (normalizedCenterMetric g r hr) p 1).toReal)
    (hder0 : ∀ R, 0 < R → R < b⁻¹ → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (normalizedCenterMetric g r hr) p R,
        curvatureDerivativeNorm (normalizedCenterMetric g r hr) k y ≤ Acurv R) :
    have hmetric' := riemannianEDistOf_eq_ofReal_dist g hEnorm
    letI := mX.rescale r⁻¹ (inv_pos.mpr hr)
    letI := radialScaledBundle g r⁻¹ (inv_pos.mpr hr)
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      radialScaledContinuous g r⁻¹ (inv_pos.mpr hr)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric' r⁻¹ (inv_pos.mpr hr)
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X := scaleMetric (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g
    ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) X gR (ball p 1) ∧
      ∀ R, 0 < R → R < b⁻¹ → ∀ k ≤ K, ∀ y ∈ ball p R, curvDerivNorm k gR y ≤ Acurv R := by
  intro hmetric'
  let mR : MetricSpace X := mX.rescale r⁻¹ (inv_pos.mpr hr)
  let bR := radialScaledBundle g r⁻¹ (inv_pos.mpr hr)
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    radialScaledContinuous g r⁻¹ (inv_pos.mpr hr)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric' r⁻¹ (inv_pos.mpr hr)
  intro gR
  have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
  have hmeq : normalizedCenterMetric g r hr = gR := by
    have key : ∀ (c d : ℝ) (hc : 0 < c) (hd : 0 < d), c = d →
        scaleMetric c hc g = scaleMetric d hd g := by
      rintro c d hc hd rfl
      rfl
    exact key _ _ _ _ (inv_pow r 2).symm
  have hball : ∀ ρ', riemannianBallOf gR p ρ' = ball p ρ' := fun ρ' =>
    DifferentialGeometry.Geometry.Metric.riemannianBallOf_eq_ball_of_isMetricNorm gR hnR p ρ'
  refine ⟨?_, ?_⟩
  · rw [hmeq] at hvol0
    rw [← hball 1]
    exact (ENNReal.ofReal_le_ofReal hvol0).trans ENNReal.ofReal_toReal_le
  · intro R hR hRb k hk y hy
    have hy' : y ∈ riemannianBallOf (normalizedCenterMetric g r hr) p R := by
      rw [hmeq, hball]
      exact hy
    have hd := hder0 R hR hRb k hk y hy'
    rw [hmeq, curvatureDerivativeNorm_eq_curvDerivNorm] at hd
    exact hd

end DifferentialGeometry.Geometry.Collapse
