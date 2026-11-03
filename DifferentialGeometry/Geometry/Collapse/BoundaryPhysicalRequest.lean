module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRequestParameters
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPhysical

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def BoundaryRequestParameters.withPhysical (Rq : BoundaryRequestParameters) (ϑ c₃ : ℝ)
    (hϑ : 0 < ϑ) (hc₃ : 0 ≤ c₃) : BoundaryRequestParameters :=
  { Rq with
    rd := fun P V a e => min (Rq.rd P V a e)
      (cuspPhysicalScale (bdryβdOfRequests Rq P V) (1000000 * P.Δ) (bdryH Rq P V) ϑ c₃)
    rd_pos := fun P V a e => lt_min (Rq.rd_pos P V a e)
      (cuspPhysicalScale_pos (bdryβdOfRequests_pos Rq P V) (by linarith [P.Δ_gt6])
        (one_pos.trans_le (one_le_bdryH Rq P V)) hϑ hc₃) }

theorem bdryRd_withPhysical_le (Rq : BoundaryRequestParameters) {ϑ c₃ : ℝ} (hϑ : 0 < ϑ)
    (hc₃ : 0 ≤ c₃) (P : LocalChartFamilyParameters) (V : ℝ) :
    bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V ≤
      cuspPhysicalScale (bdryβdOfRequests Rq P V) (1000000 * P.Δ) (bdryH Rq P V) ϑ c₃ :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem bdryRd_withPhysical_bounds (Rq : BoundaryRequestParameters) {ϑ c₃ : ℝ} (hϑ : 0 < ϑ)
    (hc₃ : 0 ≤ c₃) (P : LocalChartFamilyParameters) (V : ℝ) :
    bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 / (1000 * (1000000 * P.Δ)) ∧
      bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 / 10000 ∧
      100 * bdryH Rq P V * bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 ∧
      bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V <
        ϑ ^ 2 / (4 * 10 ^ 8 * (12 * (1000000 * P.Δ) + 1000)) ∧
      bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 / 1000000 / (20 * (c₃ + 1)) ∧
      20 * c₃ * bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 / 1000000 ∧
      bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V <
        bdryβdOfRequests Rq P V ^ 3 / (2000 * (1 + bdryH Rq P V)) := by
  have hβ := bdryβdOfRequests_pos Rq P V
  have hL : 0 < 1000000 * P.Δ := by linarith [P.Δ_gt6]
  have hH : 0 < bdryH Rq P V := one_pos.trans_le (one_le_bdryH Rq P V)
  have hs := cuspPhysicalScale_pos hβ hL hH hϑ hc₃
  have hle := bdryRd_withPhysical_le Rq hϑ hc₃ P V
  have hr := bdryRdOfRequests_pos (Rq.withPhysical ϑ c₃ hϑ hc₃) P V
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := two_mul_cuspPhysicalScale_le (bdryβdOfRequests Rq P V)
    (1000000 * P.Δ) (bdryH Rq P V) ϑ c₃
  have heps := cuspPhysicalScale_eps hβ hL hH hϑ hc₃
  refine ⟨by linarith, by linarith,
    bdryH_mul_bdryRd_lt (Rq.withPhysical ϑ c₃ hϑ hc₃) P V, by linarith, by linarith,
    ?_, by linarith⟩
  calc 20 * c₃ * bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V
      ≤ 20 * c₃ * cuspPhysicalScale (bdryβdOfRequests Rq P V) (1000000 * P.Δ)
          (bdryH Rq P V) ϑ c₃ := mul_le_mul_of_nonneg_left hle (by positivity)
    _ < 1 / 1000000 := heps

end DifferentialGeometry.Geometry.Collapse
