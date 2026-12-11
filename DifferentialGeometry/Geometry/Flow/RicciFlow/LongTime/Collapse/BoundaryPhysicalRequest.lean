module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRequestParameters
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPhysical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRequestAssignment

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_bdry_staged_physical_request (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δStar : ℝ, 0 < δStar ∧ ∀ (t : Collapse.LocalChartFamilyTolerances) (ϑ₃ ϑ c₃ : ℝ), 0 < ϑ₃ → ∀ (hϑ : 0 < ϑ)
      (hc₃ : 0 ≤ c₃) (Rq : Collapse.BoundaryRequestParameters),
    ∃ P : Collapse.LocalChartFamilyParameters, P.toLocalChartFamilyTolerances = t ∧ Rq.toStagedRequestParameters.toStagedRequests.Meets P ∧ 3 * P.βc ≤ P.β 2 ∧
      P.w < Collapse.boundaryVolumeCap ∧ P.vs < ϑ₃ / 4 ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, Collapse.NearlyCuspidalBoundary (W n) (g n) K (Collapse.boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, Collapse.boundaryVolumeCollapsed (W n) (g n) (Collapse.boundaryCounterexampleRatio δ₀ (n + 1))) →
        (∀ n, curvatureDerivativesControlled (g n) K A (Collapse.boundaryCounterexampleRatio δ₀ (n + 1))) →
      ∃ V : ℝ, P.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < P.δ' ∧
        400 * V < Collapse.c14Lmax Rq.toStagedRequestParameters.toStagedRequests P V ∧ Collapse.bdryβdOfRequests Rq P V < P.β 1 ∧
        Collapse.bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 / (1000 * (1000000 * P.Δ)) ∧
        Collapse.bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 / 10000 ∧
        100 * Collapse.bdryH Rq P V * Collapse.bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 ∧
        Collapse.bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V <
          ϑ ^ 2 / (4 * 10 ^ 8 * (12 * (1000000 * P.Δ) + 1000)) ∧
        Collapse.bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V < 1 / 1000000 / (20 * (c₃ + 1)) ∧
        Collapse.bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V <
          Collapse.bdryβdOfRequests Rq P V ^ 3 / (2000 * (1 + Collapse.bdryH Rq P V)) ∧
        ∀ᶠ n in atTop,
          Collapse.BoundaryCollarCompletion (W n) (g n) K A (Collapse.boundaryCounterexampleRatio δ₀ (n + 1)) (B n)
            ((n + 1 : ℕ) : ℝ) P.Λ P.w P.β P.Δ P.σs P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc
            (Collapse.c14Lmax Rq.toStagedRequestParameters.toStagedRequests P V) P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz
            (Collapse.bdryβdOfRequests Rq P V) (Collapse.bdryεNOfRequests Rq P V) ∧
          1000 * Collapse.boundaryCounterexampleRatio δ₀ (n + 1) ^ 2 <
            P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3) *
              min (1 / 2) (Collapse.bdryRdOfRequests (Rq.withPhysical ϑ c₃ hϑ hc₃) P V / 4) ^ 2 := by
  obtain ⟨δStar, hδStar, h⟩ := exists_bdry_staged_assignment K hK A hA
  refine ⟨δStar, hδStar, fun t ϑ₃ ϑ c₃ hϑ₃ hϑ hc₃ Rq => ?_⟩
  obtain ⟨P, hPt, hM, h3, hw, hvs, hP⟩ := h t ϑ₃ hϑ₃ (Rq.withPhysical ϑ c₃ hϑ hc₃)
  refine ⟨P, hPt, hM, h3, hw, hvs, ?_⟩
  intro δ₀ hδ₀ hδ₀S W _ g B hcoll hder
  obtain ⟨V, hTV, δ, hδ, hδδ', hV⟩ := hP δ₀ hδ₀ hδ₀S W g B hcoll hder
  have hb := Collapse.bdryRd_withPhysical_bounds Rq hϑ hc₃ P V
  refine ⟨V, hTV, δ, hδ, hδδ', hV.1, hV.2.2.2.1, ?_⟩
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.2,
    hV.2.2.2.2.2.2.2⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
