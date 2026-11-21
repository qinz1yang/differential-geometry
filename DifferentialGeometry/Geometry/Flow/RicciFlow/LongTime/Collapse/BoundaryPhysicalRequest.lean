module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRequestParameters
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPhysical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRequestAssignment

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

theorem exists_bdry_staged_physical_request (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δStar : ℝ, 0 < δStar ∧ ∀ (t : LocalChartFamilyTolerances) (ϑ₃ ϑ c₃ : ℝ), 0 < ϑ₃ → ∀ (hϑ : 0 < ϑ)
      (hc₃ : 0 ≤ c₃) (Rq : BoundaryRequestParameters),
    ∃ P : LocalChartFamilyParameters, P.toLocalChartFamilyTolerances = t ∧ Rq.toStagedRequestParameters.toStagedRequests.Meets P ∧ 3 * P.βc ≤ P.β 2 ∧
      P.w < boundaryVolumeCap ∧ P.vs < ϑ₃ / 4 ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) →
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1))) →
      ∃ V : ℝ, P.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < P.δ' ∧
        400 * V < c14Lmax Rq.toStagedRequestParameters.toStagedRequests P V ∧ bdryβdOfRequests Rq P V < P.β 1 ∧
        bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 / (1000 * (1000000 * P.Δ)) ∧
        bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 / 10000 ∧
        100 * bdryH Rq P V * bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 ∧
        bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V <
          ϑ ^ 2 / (4 * 10 ^ 8 * (12 * (1000000 * P.Δ) + 1000)) ∧
        bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 / 1000000 / (20 * (c₃ + 1)) ∧
        bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V <
          bdryβdOfRequests Rq P V ^ 3 / (2000 * (1 + bdryH Rq P V)) ∧
        ∀ᶠ n in atTop,
          BoundaryCollarCompletion (W n) (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1)) (B n)
            ((n + 1 : ℕ) : ℝ) P.Λ P.w P.β P.Δ P.σs P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc
            (c14Lmax Rq.toStagedRequestParameters.toStagedRequests P V) P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz
            (bdryβdOfRequests Rq P V) (bdryεNOfRequests Rq P V) ∧
          1000 * boundaryCounterexampleRatio δ₀ (n + 1) ^ 2 <
            P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3) *
              min (1 / 2) (bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V / 4) ^ 2 := by
  obtain ⟨δStar, hδStar, h⟩ := exists_bdry_staged_assignment K hK A hA
  refine ⟨δStar, hδStar, fun t ϑ₃ ϑ c₃ hϑ₃ hϑ hc₃ Rq => ?_⟩
  obtain ⟨P, hPt, hM, h3, hw, hvs, hP⟩ := h t ϑ₃ hϑ₃ (Rq.withPhysical ϑ c₃ hϑ hc₃)
  refine ⟨P, hPt, hM, h3, hw, hvs, ?_⟩
  intro δ₀ hδ₀ hδ₀S W _ g B hcoll hder
  obtain ⟨V, hTV, δ, hδ, hδδ', hV⟩ := hP δ₀ hδ₀ hδ₀S W g B hcoll hder
  have hb := bdryRd_withPhysical_bounds Rq hϑ hc₃ P V
  refine ⟨V, hTV, δ, hδ, hδδ', hV.1, hV.2.2.2.1, ?_⟩
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.2,
    hV.2.2.2.2.2.2.2⟩

end DifferentialGeometry.Geometry.Collapse
