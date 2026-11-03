module

public import DifferentialGeometry.Geometry.Fibration.SlimComparisonList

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
  {σc μ b s b' s' ε γc βc : ℝ}

theorem slimSlab_eq (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (hΔ : 0 < Δ) (i : L.slim.finite_centres.toFinset) {a : ℝ} (ha : a ≤ 905 * 10 ^ 3 * Δ) :
    {p | p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1) ∧
        |(L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤ a} =
      closedBall i.1 (91 / 100 * (10 ^ 6 * Δ) * ρ i.1) ∩
        (L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord ⁻¹' Icc (-a) a := by
  have hri := hρ i.1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Icc, ← abs_le]
  constructor
  · rintro ⟨hp, hη⟩
    exact ⟨mem_closedBall.mpr (SlimCentre.dist_lt_of_abs_coord_le _ hp (hη.trans ha)).le, hη⟩
  · rintro ⟨hp, hη⟩
    refine ⟨mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hp) ?_), hη⟩
    have : 0 < 10 ^ 6 * Δ * ρ i.1 := by positivity
    nlinarith

theorem isCompact_slimSlab
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (hΔ : 0 < Δ) (i : L.slim.finite_centres.toFinset) {a : ℝ} (ha : a ≤ 905 * 10 ^ 3 * Δ) :
    IsCompact {p | p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1) ∧
        |(L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤ a} := by
  have hri := hρ i.1
  rw [slimSlab_eq L hΔ i ha]
  have hsub : closedBall i.1 (91 / 100 * (10 ^ 6 * Δ) * ρ i.1) ⊆
      ball i.1 (10 ^ 6 * Δ * ρ i.1) := by
    apply closedBall_subset_ball
    have : 0 < 10 ^ 6 * Δ * ρ i.1 := by positivity
    nlinarith
  have hcont : ContinuousOn
      (L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord
      (closedBall i.1 (91 / 100 * (10 ^ 6 * Δ) * ρ i.1)) :=
    ((SlimCentre.contMDiffOn_coord _).mono hsub).continuousOn
  have hclosed : IsClosed (closedBall i.1 (91 / 100 * (10 ^ 6 * Δ) * ρ i.1) ∩
      (L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord ⁻¹' Icc (-a) a) :=
    hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Icc
  simpa using isCompact_univ.inter_right hclosed

theorem isCompact_iUnion_slimSlab
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (hΔ : 0 < Δ) {a : ℝ} (ha : a ≤ 905 * 10 ^ 3 * Δ) :
    IsCompact (⋃ i : L.slim.finite_centres.toFinset,
      {p | p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1) ∧
        |(L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤ a}) :=
  isCompact_iUnion fun i => isCompact_slimSlab L hΔ i ha

end DifferentialGeometry.Geometry.Collapse
