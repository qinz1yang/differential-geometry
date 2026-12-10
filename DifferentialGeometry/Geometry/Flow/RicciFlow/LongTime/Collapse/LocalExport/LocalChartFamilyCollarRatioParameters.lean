module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCollarScaleTolerances
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.LocalChartFamilyWeakEdgeDensity

public section


set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_staged_localChartFamily_of_requests (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v) (t : Collapse.LocalChartFamilyTolerances)
    (Rq : Collapse.LocalChartFamilyCollarScaleToleranceBounds) :
    ∃ P : Collapse.LocalChartFamilyParameters, P.toLocalChartFamilyTolerances = t ∧ Rq.toStagedRequests.Meets P ∧ 3 * P.βc ≤ P.β 2 ∧
      ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
        [∀ i, IsManifold 𝓘(ℝ, E3) ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E3) (X i))
        (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
        (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
          CurvatureRadius.curvatureRadius (g i) p) →
        (∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
          ∀ C, 0 < C → C < α i → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (g i) p (C * Comparison.Volume.firstVolumeScale (g i) p v),
            curvatureDerivativeNorm (g i) k y ≤
              A C v * (Comparison.Volume.firstVolumeScale (g i) p v ^ (k + 2))⁻¹) →
        (∀ i, ManifoldOrientation (𝓡 3) (X i) 3) →
      ∃ V : ℝ, P.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < P.δ' ∧
        400 * V < Collapse.c14Lmax Rq.toStagedRequests P V ∧ Rq.Lmax P V ≤ Collapse.c14Lmax Rq.toStagedRequests P V ∧
        ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
        (∀ p, Comparison.Volume.firstVolumeScale (g i) p P.w / 2 < ρ p ∧
          ρ p < 2 * Comparison.Volume.firstVolumeScale (g i) p (P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3))) ∧
        Nonempty (Collapse.LocalChartFamilyWithWeakEdgeDensity (X i) (g i) (hmetric i) ρ hρpos P.Λ P.β P.Δ P.σs K
          P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc (Collapse.c14Lmax Rq.toStagedRequests P V) P.τ P.γ δ P.εr
          P.e P.T V P.vs P.ζ P.Λz) := by
  obtain ⟨a₂, ha₂, h⟩ := eventually_nonempty_localChartFamily_with_weak_edge_density K hK A hA
  obtain ⟨p1, rfl, rfl, h1γ, h⟩ := Collapse.c14_stage_circ t ha₂ (Rq.γ_pos t) h
  obtain ⟨p2, rfl, h2βc, h2γc, h⟩ := Collapse.exists_collar_parameter_refinement p1
    (fun g => min (Rq.βc g.toLocalChartFamilyCircleParameters) (Collapse.c14β₂Value Rq g / 3))
    (fun g => lt_min (Rq.βc_pos _) (div_pos (Collapse.c14β₂Value_pos Rq g) zero_lt_three))
    (Rq.γc_pos p1) h
  have h2 : p2.βc ≤ min p2.β₀ (min (Rq.β₂ p2.toGc) (min (1 / 10000000) (p2.γT / 20))) / 3 :=
    h2βc.trans (min_le_right _ _)
  obtain ⟨p3, rfl, h3β₂, h3v, h⟩ := Collapse.exists_exclusion_parameter_refinement p2 (Rq.β₂_pos p2.toGc) h
  have h3βc : 3 * p3.βc ≤ p3.β₂ := by
    rw [h3v]
    linarith
  obtain ⟨p4, rfl, h4Δ, h⟩ := Collapse.c14_stage_scale p3 (Rq.Δ p3) h
  obtain ⟨p5, rfl, h5σc, h5ε, h5μ, h5τ, h5s, h5b', h5s', h⟩ := Collapse.c14_stage_edge p4
    (Rq.σc_pos p4) (Rq.ε_pos p4) (Rq.μ_pos p4) (Rq.τ_pos p4) (Rq.s_pos p4) (Rq.b'_pos p4)
    (Rq.s'_pos p4) h
  obtain ⟨p6, rfl, h6Λ, h⟩ := Collapse.c14_stage_lip p5 (Rq.Λ_pos p5) h
  obtain ⟨p7, rfl, h7w, h⟩ := Collapse.c14_stage_vol p6 (Rq.w_pos p6) h
  obtain ⟨p8, rfl, h8b, h⟩ := Collapse.c14_stage_split p7 (Rq.b_pos p7) h
  obtain ⟨p9, rfl, h9σs, h9vs, h⟩ := Collapse.c14_stage_slim p8 (Rq.σs_pos p8) (Rq.vs_pos p8) h
  obtain ⟨p10, rfl, h10ζ, h10β, h⟩ := Collapse.c14_stage_beta p9 (Rq.ζ_pos p9) (Rq.β₁_pos p9) h
  obtain ⟨p11, rfl, h11cap, h⟩ := Collapse.c14_stage_zero p10 (Rq.cap_pos p10) h
  obtain ⟨P, rfl, h12T, h12e, h⟩ := Collapse.c14_stage p11 (Rq.T p11) (Rq.e_pos p11) h
  refine ⟨P, rfl, ⟨h1γ, h2γc, h2βc.trans (min_le_left _ _), h3β₂, h4Δ, h5σc, h5ε, h5μ, h5τ, h5s,
    h5b', h5s', h6Λ, h7w, h8b, h9σs, h9vs, h10ζ, h10β, h11cap, h12T, h12e⟩,
    by rw [P.β_two]; exact h3βc, ?_⟩
  intro X _ _ _ _ g hmetric α hα hstand hder hor
  obtain ⟨V, hTV, δ, hδ, hδδ', hV⟩ := h X g hmetric α hα hstand hder hor
  exact ⟨V, hTV, δ, hδ, hδδ', Collapse.c14Lmax_gt Rq.toStagedRequests P V, Collapse.c14Lmax_ge Rq.toStagedRequests P V,
    hV _ (Collapse.c14Lmax_pos Rq.toStagedRequests P V)⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport
