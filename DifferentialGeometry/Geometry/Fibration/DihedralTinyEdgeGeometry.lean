module

public import DifferentialGeometry.Geometry.Fibration.EdgeHeightProperties
public import DifferentialGeometry.Geometry.Fibration.StageChainRowsInhabitant

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem itemB_row {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    (PZ : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (Ĉ : StageChainWithPlanes PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hΔ : 2 ≤ Δ) : type_of% (Ĉ.itemB_row hΔ) :=
  Ĉ.itemB_row hΔ

section Dihedral

attribute [local instance] dihedralTinyMetricSpace

theorem exists_dihedralTiny_edge_coordinate_and_fibre_properties (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound
        (dihedralRowZ β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
        Kj Ξ Γ S eg c cw (1 / 100000)),
      (dihedralRowZ β₂ γc Lmax σs ζ h).circle.centres = ∅ ∧
        (dihedralRowZ β₂ γc Lmax σs ζ h).edge.centres = ∅ ∧
        (dihedralRowZ β₂ γc Lmax σs ζ h).slim.centres = ∅ ∧
        type_of% (C.toStageChainWithPlanes.itemB_row (by norm_num : (2 : ℝ) ≤ 1200)) := by
  exact (exists_dihedralTiny_chain Kj).imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun β₂ h =>
    h.imp fun γc h => h.imp fun Lmax h => h.imp fun σs h => h.imp fun ζ h => h.imp fun hβ₂ h =>
    h.imp fun C _ => ⟨
      Set.eq_empty_of_forall_notMem fun p hp =>
        dihedralTiny_not_mem_stratum (dihedralTinyRowBeta_le hβ₂) (k := 2) (by decide) p
          ((dihedralRowZ β₂ γc Lmax σs ζ hβ₂).circle.centres_subset hp),
      Set.eq_empty_of_forall_notMem fun p hp =>
        dihedralTiny_not_isEdgePoint (by norm_num : (0 : ℝ) ≤ 1 / 4) p
          ((dihedralRowZ β₂ γc Lmax σs ζ hβ₂).edge.strong p hp),
      Set.eq_empty_of_forall_notMem fun p hp =>
        dihedralTiny_not_mem_stratum (dihedralTinyRowBeta_le hβ₂) (k := 1) (by decide) p
          (((dihedralRowZ β₂ γc Lmax σs ζ hβ₂).slim.centres_subset hp).1),
      C.toStageChainWithPlanes.itemB_row (by norm_num : (2 : ℝ) ≤ 1200)⟩

end Dihedral

section DihedralWhole

attribute [local instance] dihedralTinyMetricSpace

variable {β₂ γc Lmax σs ζ : ℝ}
  (PZ : LocalChartFamilyWithZeroSublevelTypes dihedralZeroSource dihedralTinyMetric dihedralTiny_hmetric
    dihedralTinyRho dihedralTinyRho_pos 0 (dihedralTinyRowBeta β₂) 1200 σs 0 0 0 0 0 0 0
    0 γc 0 Lmax 0 0 (1 / 2) 0 (1 / 1000) (1600 * (1000000 * 1200)) (1600 * (1000000 * 1200)) 0 ζ 0
    dihedralTinyOrientation)

theorem row_dihedralTiny {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChainWithAdjustmentBound PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw
      (1 / 100000)) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) :
    type_of% (C.toStageChainWithPlanes.edge_height_row (by norm_num : (2 : ℝ) ≤ 1200) C.c_lt_adj
      (by rw [mul_zero, zero_mul]; norm_num) le_rfl (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8)
      (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num : (0 : ℝ) * (1000 * 1200) ≤ 1) hγc hγc1
      (by norm_num : (0 : ℝ) ≤ 1 / 100000)) :=
  C.toStageChainWithPlanes.edge_height_row (by norm_num : (2 : ℝ) ≤ 1200) C.c_lt_adj
    (by rw [mul_zero, zero_mul]; norm_num) le_rfl (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8)
    (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num : (0 : ℝ) * (1000 * 1200) ≤ 1) hγc hγc1
    (by norm_num : (0 : ℝ) ≤ 1 / 100000)

end DihedralWhole

end DifferentialGeometry.Geometry.Collapse
