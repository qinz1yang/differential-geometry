module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Fibration.EdgeHeightFactors
public import DifferentialGeometry.Geometry.Fibration.ReplacementEdgeBall

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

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

theorem exists_edge_centre_of_mem_stratum_and_not_slim
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (hΔ : 0 < Δ) (hσc : σc ≤ 1 / 2) (hμ : μ ≤ 1 / 100) (hΛ : 0 ≤ Λ)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) {x : X} (hx : x ∈ scaledSplittingStratum.{0, 0} ρ hρ β 1)
    (hns : ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
      Nonempty (@KleinerLottApprox X (WithLp 2 (ℝ × Z))
        (mX.rescale (ρ x)⁻¹ (inv_pos.mpr (hρ x))) _ x (WithLp.toLp 2 ((0 : ℝ), z)) (β 1)))) :
    ∃ j ∈ P.edge.centres, dist x j < 2 * Δ * ρ j ∧ |P.edge.coord j x| < 31 / 10 * Δ ∧
      cgpHeight P.toLocalChartFamily x < 31 / 10 * Δ ∧ P.edge.cutoff j x = 1 ∧
      1 ≤ cgpEdgeSum P.toLocalChartFamily x := by
  let L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc :=
    P.toLocalChartFamily
  obtain ⟨j, hj, hd, hη, ht, hζ⟩ :=
    nonslim_edge_ball L hΔ hσc hμ hΛ hΔΛ hx hns
  refine ⟨j, hj, hd, hη, ht, hζ, ?_⟩
  have hsum := le_cgpEdgeSum L hΔ ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ x
  rw [hζ] at hsum
  exact hsum

end DifferentialGeometry.Geometry.Collapse
