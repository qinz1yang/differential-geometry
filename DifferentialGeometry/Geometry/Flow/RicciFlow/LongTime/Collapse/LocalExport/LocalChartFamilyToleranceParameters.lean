import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyParameterBounds
import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyParameterRefinement
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.LocalChartFamilyZeroCurvatureEdgeSections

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

theorem exists_c14_staged_assignment (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v) (t : LocalChartFamilyTolerances)
    (Rq : LocalChartFamilyToleranceBounds) :
    ∃ P : LocalChartFamilyParameters, P.toLocalChartFamilyTolerances = t ∧ Rq.Meets P ∧
      ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
        [∀ i, IsManifold 𝓘(ℝ, E3) ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E3) (X i))
        (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
        (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * firstVolumeScale (g i) p (α i)⁻¹) ≤
          curvatureRadius (g i) p) →
        (∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
          ∀ C, 0 < C → C < α i → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (g i) p (C * firstVolumeScale (g i) p v),
            curvatureDerivativeNorm (g i) k y ≤
              A C v * (firstVolumeScale (g i) p v ^ (k + 2))⁻¹) →
        (∀ i, ManifoldOrientation (𝓡 3) (X i) 3) →
      ∃ V : ℝ, P.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < P.δ' ∧
        400 * V < c14Lmax Rq P V ∧ Rq.Lmax P V ≤ c14Lmax Rq P V ∧
        ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
        (∀ p, firstVolumeScale (g i) p P.w / 2 < ρ p ∧
          ρ p < 2 * firstVolumeScale (g i) p (P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3))) ∧
        Nonempty (LocalChartFamilyWithZeroCurvatureAndEdgeSections (X i) (g i) (hmetric i) ρ hρpos P.Λ P.β P.Δ P.σs K
          P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc (c14Lmax Rq P V) P.τ P.γ δ P.εr
          P.e P.T V P.vs P.ζ P.Λz) := by
  obtain ⟨a₂, ha₂, h⟩ := eventually_nonempty_localChartFamily_with_zero_curvature_and_edge_sections K hK A hA
  obtain ⟨p1, hp1t, hp1a, h1γ, h⟩ := c14_stage_circ t ha₂ (Rq.γ_pos t) h
  rw [← hp1a] at h
  obtain ⟨p2, hp2, h2βc, h2γc, h⟩ := c14_stage_collar p1 (Rq.βc_pos p1) (Rq.γc_pos p1) h
  rw [← hp2] at h
  obtain ⟨p3, hp3, h3β₂, h⟩ := c14_stage_excl p2 (Rq.β₂_pos p2) h
  rw [← hp3] at h
  obtain ⟨p4, hp4, h4Δ, h⟩ := c14_stage_scale p3 (Rq.Δ p3) h
  rw [← hp4] at h
  obtain ⟨p5, hp5, h5σc, h5ε, h5μ, h5τ, h5s, h5b', h5s', h⟩ := c14_stage_edge p4
    (Rq.σc_pos p4) (Rq.ε_pos p4) (Rq.μ_pos p4) (Rq.τ_pos p4) (Rq.s_pos p4) (Rq.b'_pos p4)
    (Rq.s'_pos p4) h
  rw [← hp5] at h
  obtain ⟨p6, hp6, h6Λ, h⟩ := c14_stage_lip p5 (Rq.Λ_pos p5) h
  rw [← hp6] at h
  obtain ⟨p7, hp7, h7w, h⟩ := c14_stage_vol p6 (Rq.w_pos p6) h
  rw [← hp7] at h
  obtain ⟨p8, hp8, h8b, h⟩ := c14_stage_split p7 (Rq.b_pos p7) h
  rw [← hp8] at h
  obtain ⟨p9, hp9, h9σs, h9vs, h⟩ := c14_stage_slim p8 (Rq.σs_pos p8) (Rq.vs_pos p8) h
  rw [← hp9] at h
  obtain ⟨p10, hp10, h10ζ, h10β, h⟩ := c14_stage_beta p9 (Rq.ζ_pos p9) (Rq.β₁_pos p9) h
  rw [← hp10] at h
  obtain ⟨p11, hp11, h11cap, h⟩ := c14_stage_zero p10 (Rq.cap_pos p10) h
  rw [← hp11] at h
  obtain ⟨P, hp12, h12T, h12e, h⟩ := c14_stage p11 (Rq.T p11) (Rq.e_pos p11) h
  rw [← hp12] at h
  have hpre10 : P.toLocalChartFamilyBetaParameters = p10 :=
    (congrArg LocalChartFamilyZeroParameters.toLocalChartFamilyBetaParameters hp12).trans hp11
  have hpre9 : P.toLocalChartFamilySlimParameters = p9 :=
    (congrArg LocalChartFamilyBetaParameters.toLocalChartFamilySlimParameters hpre10).trans hp10
  have hpre8 : P.toLocalChartFamilySplitParameters = p8 :=
    (congrArg LocalChartFamilySlimParameters.toLocalChartFamilySplitParameters hpre9).trans hp9
  have hpre7 : P.toLocalChartFamilyVolumeParameters = p7 :=
    (congrArg LocalChartFamilySplitParameters.toLocalChartFamilyVolumeParameters hpre8).trans hp8
  have hpre6 : P.toLocalChartFamilyLipschitzParameters = p6 :=
    (congrArg LocalChartFamilyVolumeParameters.toLocalChartFamilyLipschitzParameters hpre7).trans hp7
  have hpre5 : P.toLocalChartFamilyEdgeParameters = p5 :=
    (congrArg LocalChartFamilyLipschitzParameters.toLocalChartFamilyEdgeParameters hpre6).trans hp6
  have hpre4 : P.toLocalChartFamilyScaleParameters = p4 :=
    (congrArg LocalChartFamilyEdgeParameters.toLocalChartFamilyScaleParameters hpre5).trans hp5
  have hpre3 : P.toLocalChartFamilyExclusionParameters = p3 :=
    (congrArg LocalChartFamilyScaleParameters.toLocalChartFamilyExclusionParameters hpre4).trans hp4
  have hpre2 : P.toLocalChartFamilyCollarParameters = p2 :=
    (congrArg LocalChartFamilyExclusionParameters.toLocalChartFamilyCollarParameters hpre3).trans hp3
  have hpre1 : P.toLocalChartFamilyCircleParameters = p1 :=
    (congrArg LocalChartFamilyCollarParameters.toLocalChartFamilyCircleParameters hpre2).trans hp2
  have hpre0 : P.toLocalChartFamilyTolerances = t :=
    (congrArg LocalChartFamilyCircleParameters.toLocalChartFamilyTolerances hpre1).trans hp1t
  refine ⟨P, hpre0, ⟨
    by simpa only [← hpre0, ← hpre1] using h1γ,
    by simpa only [← hpre1, ← hpre2] using h2γc,
    by simpa only [← hpre1, ← hpre2] using h2βc,
    by simpa only [← hpre2, ← hpre3] using h3β₂,
    by simpa only [← hpre3, ← hpre4] using h4Δ,
    by simpa only [← hpre4, ← hpre5] using h5σc,
    by simpa only [← hpre4, ← hpre5] using h5ε,
    by simpa only [← hpre4, ← hpre5] using h5μ,
    by simpa only [← hpre4, ← hpre5] using h5τ,
    by simpa only [← hpre4, ← hpre5] using h5s,
    by simpa only [← hpre4, ← hpre5] using h5b',
    by simpa only [← hpre4, ← hpre5] using h5s',
    by simpa only [← hpre5, ← hpre6] using h6Λ,
    by simpa only [← hpre6, ← hpre7] using h7w,
    by simpa only [← hpre7, ← hpre8] using h8b,
    by simpa only [← hpre8, ← hpre9] using h9σs,
    by simpa only [← hpre8, ← hpre9] using h9vs,
    by simpa only [← hpre9, ← hpre10] using h10ζ,
    by simpa only [← hpre9, ← hpre10] using h10β,
    by simpa only [← hpre10, ← hp12] using h11cap,
    by simpa only [← hp12] using h12T,
    by simpa only [← hp12] using h12e⟩, ?_⟩
  intro X _ _ _ _ g hmetric α hα hstand hder hor
  obtain ⟨V, hTV, δ, hδ, hδδ', hV⟩ := h X g hmetric α hα hstand hder hor
  exact ⟨V, hTV, δ, hδ, hδδ', c14Lmax_gt Rq P V, c14Lmax_ge Rq P V,
    hV _ (c14Lmax_pos Rq P V)⟩

end DifferentialGeometry.Geometry.Collapse
