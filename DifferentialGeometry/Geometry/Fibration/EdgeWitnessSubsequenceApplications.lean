module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Fibration.EdgeBuffer
public import DifferentialGeometry.Geometry.Fibration.EdgeGraphBlocks
public import DifferentialGeometry.Geometry.Fibration.EdgeWitnessSubsequence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem exists_edge_centre_limit_of_bounded_coordinates
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8) {qs : ℕ → X} {q : X} (hq : Tendsto qs atTop (𝓝 q))
    {w : ℕ → X} (hw : ∀ n, w n ∈ P.edge.centres)
    (hU : ∀ n, qs n ∈ ball (w n) (100 * Δ * ρ (w n)))
    (hη : ∀ n, |P.edge.coord (w n) (qs n)| ≤ 401 / 100 * Δ)
    (ht : ∀ n, P.edge.smoothing (qs n) / ρ (qs n) ≤ 401 / 100 * Δ) :
    ∃ i ∈ P.edge.centres, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, w (φ n) = i) ∧
      Tendsto (qs ∘ φ) atTop (𝓝 q) ∧ dist q i ≤ 6 * Δ * ρ i ∧ q ∈ ball i (100 * Δ * ρ i) ∧
      |P.edge.coord i q| ≤ 401 / 100 * Δ ∧ P.edge.smoothing q / ρ q ≤ 401 / 100 * Δ := by
  obtain ⟨i, hi, φ, hφ, hφi, hlim⟩ := witness_subsequence P.toLocalChartFamily hq hw
  have hUi : ∀ n, qs (φ n) ∈ ball i (100 * Δ * ρ i) := fun n => by
    have h := hU (φ n)
    rwa [hφi n] at h
  have hηi : ∀ n, |P.edge.coord i (qs (φ n))| ≤ 401 / 100 * Δ := fun n => by
    have h := hη (φ n)
    rwa [hφi n] at h
  have henc : ∀ n, dist (qs (φ n)) i < 6 * Δ * ρ i := fun n =>
    (P.toLocalChartFamilyE.edge_enclosure hΔ hμ hτ hlam hi (a := 401 / 100) (by norm_num)
      (by norm_num) (hUi n) (hηi n) (ht (φ n))).2 (by norm_num)
  have hdist : dist q i ≤ 6 * Δ * ρ i :=
    le_of_tendsto' (hlim.dist tendsto_const_nhds) fun n => (henc n).le
  have hball : q ∈ ball i (100 * Δ * ρ i) := by
    rw [mem_ball]
    have := mul_pos hΔ (hρ i)
    linarith
  have hc0 : 0 ≤ max (1 + σc) 0 / ρ i := div_nonneg (le_max_right _ _) (hρ i).le
  have hLc : LipschitzWith (Real.toNNReal (max (1 + σc) 0 / ρ i)) (P.edge.coord i) :=
    LipschitzWith.of_dist_le_mul fun y z => by
      rw [Real.coe_toNNReal _ hc0, Real.dist_eq]
      exact P.edge.coord_lipschitz_max hi y z
  have hcoord : |P.edge.coord i q| ≤ 401 / 100 * Δ :=
    le_of_tendsto' (((continuous_abs.comp hLc.continuous).tendsto q).comp hlim) hηi
  have hF := (P.edge.lipschitz_smoothing.continuous.tendsto q).comp hlim
  have hR := (P.lipschitz_scale.continuous.tendsto q).comp hlim
  have hheight : P.edge.smoothing q / ρ q ≤ 401 / 100 * Δ :=
    le_of_tendsto' (hF.div hR (hρ q).ne') fun n => ht (φ n)
  exact ⟨i, hi, φ, hφ, hφi, hlim, hdist, hball, hcoord, hheight⟩

end DifferentialGeometry.Geometry.Collapse
