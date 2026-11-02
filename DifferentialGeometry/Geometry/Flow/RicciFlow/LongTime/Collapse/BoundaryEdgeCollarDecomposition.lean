import DifferentialGeometry.Geometry.Collapse.BoundaryRequestParameters
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeCollarCoordinateBound
import DifferentialGeometry.Geometry.Collapse.LocalExport.EdgeCollarConorm
import DifferentialGeometry.Geometry.Collapse.BoundaryStagedEdgeCollar
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRequestAssignment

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

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

theorem exists_boundary_edge_collar_decomposition (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δStar : ℝ, 0 < δStar ∧ ∀ (t : LocalChartFamilyTolerances) (ϑ₃ : ℝ), 0 < ϑ₃ → ∀ Rq : BoundaryRequestParameters,
    ∃ P : LocalChartFamilyParameters, P.toLocalChartFamilyTolerances = t ∧ Rq.toStagedRequestParameters.toStagedRequests.Meets P ∧ 3 * P.βc ≤ P.β 2 ∧
      P.w < boundaryVolumeCap ∧ P.vs < ϑ₃ / 4 ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) →
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1))) →
      ∃ V : ℝ, P.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < P.δ' ∧
        ∀ᶠ n in atTop,
          BoundaryCollarCompletion (W n) (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1)) (B n)
            ((n + 1 : ℕ) : ℝ) P.Λ P.w P.β P.Δ P.σs P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc
            (c14Lmax Rq.toStagedRequestParameters.toStagedRequests P V) P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz
            (bdryβdOfRequests Rq P V) (bdryεNOfRequests Rq P V) ∧
          letI := interiorChartedT (W n)
          haveI := interiorManifoldT (W n)
          ∀ (ρ : (W n).Carrier → ℝ) (hρpos : ∀ p, 0 < ρ p)
            (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) ((W n).pieceInterior ⊤)),
          letI := inducedMetricSpace ĝ
          ∀ (hXc : CompleteSpace ((W n).pieceInterior ⊤))
            (F : LocalChartFamilyWithRankBoundOn ((W n).pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
              (fun x => ρ x) (fun x => hρpos x) P.Λ P.β P.Δ P.σs K P.σc P.μ P.b P.s P.b' P.s' P.ε
              P.γc P.βc (c14Lmax Rq.toStagedRequestParameters.toStagedRequests P V) P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz
              {x | ENNReal.ofReal 10 < distanceToBoundary (W n) (g n) x}
              {x | ENNReal.ofReal 20 ≤ distanceToBoundary (W n) (g n) x}
              {x | ENNReal.ofReal 20 < distanceToBoundary (W n) (g n) x}
              {x | ENNReal.ofReal 35 ≤ distanceToBoundary (W n) (g n) x})
            (h : ℝ), h ≤ 1 / 1000 →
          ∀ (j : (W n).pieceInterior ⊤) (hj : j ∈ F.edgeB.centres) (x : (W n).pieceInterior ⊤),
            dist x j < 100 * P.Δ * ρ j →
            (let c := F.edgeB.chart j hj;
              let hMc : CompleteSpace ((W n).pieceInterior ⊤) := hXc;
              letI := (inducedMetricSpace ĝ).rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j));
              letI := radialScaledBundle ĝ (ρ j)⁻¹ (inv_pos.mpr (hρpos j));
              letI : IsContinuousRiemannianBundle E3
                  (fun x : (W n).pieceInterior ⊤ => TangentSpace 𝓘(ℝ, E3) x) :=
                radialScaledContinuous ĝ (ρ j)⁻¹ (inv_pos.mpr (hρpos j));
              letI : IsRiemannianManifold 𝓘(ℝ, E3) ((W n).pieceInterior ⊤) :=
                radialScaledManifold (m := inducedMetricSpace ĝ) ĝ
                  (inducedMetricSpace_hmetric ĝ) (ρ j)⁻¹ (inv_pos.mpr (hρpos j));
              letI : CompleteSpace ((W n).pieceInterior ⊤) :=
                ((inducedMetricSpace ĝ).rescale_completeSpace_iff (ρ j)⁻¹
                  (inv_pos.mpr (hρpos j))).mpr hMc;
              |c.coord x| < 401 / 100 * P.Δ) →
            |F.edgeB.smoothing x / ρ x - 4 * P.Δ| < h →
            x ∈ scaledSplittingStratum.{0, 0} (fun y : (W n).pieceInterior ⊤ => ρ y)
                (fun y => hρpos y) P.β 2 ∧
              ENNReal.ofReal 10 < distanceToBoundary (W n) (g n) x ∧
              ∃ a, ∃ ha : a ∈ F.circle.centres, ball x (ρ x) ⊆ ball a (2 * ρ a) ∧
                dist x a < 2 * ρ a ∧
                (let c := F.circle.chart a ha;
                  letI := (inducedMetricSpace ĝ).rescale (ρ a)⁻¹ (inv_pos.mpr (hρpos a));
                  ‖c.coord x‖ < 2 * (1 + P.γ)) := by
  obtain ⟨δStar, hδStar, hall⟩ := exists_bdry_staged_assignment K hK A hA
  refine ⟨δStar, hδStar, fun t ϑ₃ hϑ₃ Rq => ?_⟩
  obtain ⟨P, hPt, hM, h3, hw, hvs, hP⟩ := hall t ϑ₃ hϑ₃ Rq
  refine ⟨P, hPt, hM, h3, hw, hvs, ?_⟩
  intro δ₀ hδ₀ hδ₀S W _ g B hcoll hder
  obtain ⟨V, hTV, δ, hδ, hδδ', -, -, -, -, -, -, -, hev⟩ := hP δ₀ hδ₀ hδ₀S W g B hcoll hder
  have hβ2 : P.β 2 < 1 := by
    rw [P.β_two]
    exact P.β₂_lt.trans (by norm_num)
  have hΔ : 1 ≤ P.Δ := (by norm_num : (1 : ℝ) ≤ 1000000).trans P.Δ_gt6.le
  refine ⟨V, hTV, δ, hδ, hδδ', hev.mono fun n hn => ⟨hn.1, ?_⟩⟩
  intro ρ hρpos ĝ hXc F h hh j hj x hx hη ht
  let instM_BSTG : MetricSpace ((W n).pieceInterior ⊤) := inducedMetricSpace ĝ
  obtain ⟨hη', hF1, hF2⟩ := band_mem_band hΔ hh hη ht
  exact F.edgeB_collar_circle_of_coord_bound h3 hβ2 P.γ_pos.le hΔ hj hx hη' hF1 hF2

end DifferentialGeometry.Geometry.Collapse
