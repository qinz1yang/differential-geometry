module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRequestParameters
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryCollapseRankTwoIndex

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

private def BdrySeqTail_BSTG (K : ℕ) (A : ℝ → ℝ) (δStar : ℝ) (Rq : Collapse.BoundaryRequestParameters)
    (P : Collapse.LocalChartFamilyParameters) : Prop :=
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, Collapse.NearlyCuspidalBoundary (W n) (g n) K (Collapse.boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, Collapse.boundaryVolumeCollapsed (W n) (g n) (Collapse.boundaryCounterexampleRatio δ₀ (n + 1))) →
        (∀ n, curvatureDerivativesControlled (g n) K A (Collapse.boundaryCounterexampleRatio δ₀ (n + 1))) →
      ∃ V : ℝ, P.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < P.δ' ∧
        400 * V < Collapse.c14Lmax Rq.toStagedRequestParameters.toStagedRequests P V ∧ Rq.toStagedRequestParameters.Lmax P V ≤ Collapse.c14Lmax Rq.toStagedRequestParameters.toStagedRequests P V ∧
        Collapse.bdryβdOfRequests Rq P V ≤ Rq.βd P V ∧ Collapse.bdryβdOfRequests Rq P V < P.β 1 ∧
        Rq.H P V (Collapse.bdryβdOfRequests Rq P V) (Collapse.bdryεNOfRequests Rq P V) ≤ Collapse.bdryH Rq P V ∧
        Collapse.bdryRdOfRequests Rq P V ≤ Rq.rd P V (Collapse.bdryβdOfRequests Rq P V) (Collapse.bdryεNOfRequests Rq P V) ∧
        100 * Collapse.bdryH Rq P V * Collapse.bdryRdOfRequests Rq P V < 1 ∧
        ∀ᶠ n in atTop,
          Collapse.BoundaryCollarCompletion (W n) (g n) K A (Collapse.boundaryCounterexampleRatio δ₀ (n + 1)) (B n)
            ((n + 1 : ℕ) : ℝ) P.Λ P.w P.β P.Δ P.σs P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc
            (Collapse.c14Lmax Rq.toStagedRequestParameters.toStagedRequests P V) P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz
            (Collapse.bdryβdOfRequests Rq P V) (Collapse.bdryεNOfRequests Rq P V) ∧
          1000 * Collapse.boundaryCounterexampleRatio δ₀ (n + 1) ^ 2 <
            P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3) * min (1 / 2) (Collapse.bdryRdOfRequests Rq P V / 4) ^ 2

theorem exists_bdry_staged_assignment (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) :
    ∃ δStar : ℝ, 0 < δStar ∧ ∀ (t : Collapse.LocalChartFamilyTolerances) (ϑ₃ : ℝ), 0 < ϑ₃ → ∀ Rq : Collapse.BoundaryRequestParameters,
    ∃ P : Collapse.LocalChartFamilyParameters, P.toLocalChartFamilyTolerances = t ∧ Rq.toStagedRequestParameters.toStagedRequests.Meets P ∧ 3 * P.βc ≤ P.β 2 ∧
      P.w < Collapse.boundaryVolumeCap ∧ P.vs < ϑ₃ / 4 ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δStar →
      ∀ (W : ℕ → CompactCarrier.{0}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, Collapse.NearlyCuspidalBoundary (W n) (g n) K (Collapse.boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, Collapse.boundaryVolumeCollapsed (W n) (g n) (Collapse.boundaryCounterexampleRatio δ₀ (n + 1))) →
        (∀ n, curvatureDerivativesControlled (g n) K A (Collapse.boundaryCounterexampleRatio δ₀ (n + 1))) →
      ∃ V : ℝ, P.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < P.δ' ∧
        400 * V < Collapse.c14Lmax Rq.toStagedRequestParameters.toStagedRequests P V ∧ Rq.toStagedRequestParameters.Lmax P V ≤ Collapse.c14Lmax Rq.toStagedRequestParameters.toStagedRequests P V ∧
        Collapse.bdryβdOfRequests Rq P V ≤ Rq.βd P V ∧ Collapse.bdryβdOfRequests Rq P V < P.β 1 ∧
        Rq.H P V (Collapse.bdryβdOfRequests Rq P V) (Collapse.bdryεNOfRequests Rq P V) ≤ Collapse.bdryH Rq P V ∧
        Collapse.bdryRdOfRequests Rq P V ≤ Rq.rd P V (Collapse.bdryβdOfRequests Rq P V) (Collapse.bdryεNOfRequests Rq P V) ∧
        100 * Collapse.bdryH Rq P V * Collapse.bdryRdOfRequests Rq P V < 1 ∧
        ∀ᶠ n in atTop,
          Collapse.BoundaryCollarCompletion (W n) (g n) K A (Collapse.boundaryCounterexampleRatio δ₀ (n + 1)) (B n)
            ((n + 1 : ℕ) : ℝ) P.Λ P.w P.β P.Δ P.σs P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc
            (Collapse.c14Lmax Rq.toStagedRequestParameters.toStagedRequests P V) P.τ P.γ δ P.εr P.e P.T V P.vs P.ζ P.Λz
            (Collapse.bdryβdOfRequests Rq P V) (Collapse.bdryεNOfRequests Rq P V) ∧
          1000 * Collapse.boundaryCounterexampleRatio δ₀ (n + 1) ^ 2 <
            P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3) * min (1 / 2) (Collapse.bdryRdOfRequests Rq P V / 4) ^ 2 := by
  obtain ⟨δStar, hδStar, a₂, ha₂, h0⟩ := eventually_boundary_decomposition_rank_le_two K hK A hA
  refine ⟨δStar, hδStar, fun t ϑ₃ hϑ₃ Rq => ?_⟩
  change ∃ P : Collapse.LocalChartFamilyParameters, P.toLocalChartFamilyTolerances = t ∧ Rq.toStagedRequestParameters.toStagedRequests.Meets P ∧ 3 * P.βc ≤ P.β 2 ∧
      P.w < Collapse.boundaryVolumeCap ∧ P.vs < ϑ₃ / 4 ∧ BdrySeqTail_BSTG K A δStar Rq P
  let S : Collapse.LocalChartFamilyCollarScaleToleranceBounds := Rq.toStagedRequestParameters.withBdryCaps ϑ₃ hϑ₃
  obtain ⟨p1, rfl, rfl, h1γ, h⟩ :=
    Collapse.c14_stage_circ t ha₂ (S.γ_pos t) h0
  obtain ⟨p2, rfl, h2βc, h2γc, h⟩ := Collapse.exists_collar_parameter_refinement p1
    (fun g => min (S.βc g.toLocalChartFamilyCircleParameters)
      (Collapse.c14β₂Value S g / 3))
    (fun g => lt_min (S.βc_pos _)
      (div_pos (Collapse.c14β₂Value_pos _ g) zero_lt_three))
    (S.γc_pos p1) h
  have h2 : p2.βc ≤ min p2.β₀ (min (S.β₂ p2.toGc)
      (min (1 / 10000000) (p2.γT / 20))) / 3 :=
    h2βc.trans (min_le_right _ _)
  obtain ⟨p3, rfl, h3β₂, h3v, h⟩ :=
    Collapse.exists_exclusion_parameter_refinement p2 (S.β₂_pos p2.toGc) h
  have h3βc : 3 * p3.βc ≤ p3.β₂ := by
    rw [h3v]
    linarith only [h2]
  obtain ⟨p4, rfl, h4Δ, h⟩ :=
    Collapse.c14_stage_scale p3 (S.Δ p3) h
  obtain ⟨p5, rfl, h5σc, h5ε, h5μ, h5τ, h5s, h5b', h5s', h⟩ := Collapse.c14_stage_edge p4
    (S.σc_pos p4) (S.ε_pos p4)
    (S.μ_pos p4) (S.τ_pos p4)
    (S.s_pos p4) (S.b'_pos p4)
    (S.s'_pos p4) h
  obtain ⟨p6, rfl, h6Λ, h⟩ :=
    Collapse.c14_stage_lip p5 (S.Λ_pos p5) h
  obtain ⟨p7, rfl, h7w, h⟩ :=
    Collapse.c14_stage_vol p6 (S.w_pos p6) h
  obtain ⟨p8, rfl, h8b, h⟩ :=
    Collapse.c14_stage_split p7 (S.b_pos p7) h
  obtain ⟨p9, rfl, h9σs, h9vs, h⟩ := Collapse.c14_stage_slim p8
    (S.σs_pos p8) (S.vs_pos p8)
    h
  obtain ⟨p10, rfl, h10ζ, h10β, h⟩ := Collapse.c14_stage_beta p9
    (S.ζ_pos p9) (S.β₁_pos p9)
    h
  obtain ⟨p11, rfl, h11cap, h⟩ :=
    Collapse.c14_stage_zero p10 (S.cap_pos p10) h
  obtain ⟨P, rfl, h12T, h12e, h⟩ := Collapse.c14_stage p11
    (S.T p11) (S.e_pos p11) h
  have hM : (Rq.toStagedRequestParameters.withBdryCaps ϑ₃ hϑ₃).toStagedRequests.Meets P :=
    ⟨h1γ, h2γc, h2βc.trans (min_le_left _ _), h3β₂, h4Δ, h5σc, h5ε, h5μ, h5τ, h5s, h5b', h5s',
      h6Λ, h7w, h8b, h9σs, h9vs, h10ζ, h10β, h11cap, h12T, h12e⟩
  obtain ⟨hMR, hw2, hvs8⟩ := Collapse.LocalChartFamilyCollarScaleToleranceBounds.meets_of_withBdryCaps hM
  have hcap := Collapse.boundaryVolumeCap_pos
  refine ⟨P, rfl, hMR, by rw [P.β_two]; exact h3βc,
    by linarith only [hw2, hcap], by linarith only [hvs8, hϑ₃], ?_⟩
  intro δ₀ hδ₀ hδ₀S W _ g B hcoll hder
  obtain ⟨V, hTV, δ, hδ, hδδ', hV⟩ := h δ₀ hδ₀ hδ₀S W g B hcoll hder
  have hw' : 0 < P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3) :=
    div_pos P.w_pos
      (mul_pos two_pos (pow_pos (add_pos one_pos (mul_pos two_pos (inv_pos.mpr P.Λ_pos))) 3))
  have hr := Collapse.bdryRdOfRequests_pos Rq P V
  have hX : 0 < P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3) * min (1 / 2) (Collapse.bdryRdOfRequests Rq P V / 4) ^ 2 :=
    mul_pos hw' (pow_pos (lt_min (half_pos one_pos) (div_pos hr (by norm_num))) 2)
  refine ⟨V, hTV, δ, hδ, hδδ', Collapse.c14Lmax_gt Rq.toStagedRequestParameters.toStagedRequests P V, Collapse.c14Lmax_ge Rq.toStagedRequestParameters.toStagedRequests P V,
    min_le_left _ _, Collapse.bdryβdOfRequests_lt Rq P V, le_max_right _ _, min_le_left _ _,
    Collapse.bdryH_mul_bdryRd_lt Rq P V, ?_⟩
  exact (hV _ (Collapse.c14Lmax_pos Rq.toStagedRequestParameters.toStagedRequests P V) _ _ (Collapse.bdryβdOfRequests_pos Rq P V)
    (Collapse.bdryεN_pos Rq P V)).and (Collapse.eventually_bdry_ratio_sq_lt hδ₀ hX)

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
