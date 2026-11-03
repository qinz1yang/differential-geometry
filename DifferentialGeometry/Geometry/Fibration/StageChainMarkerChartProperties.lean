module

public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeSlimCharts
public import DifferentialGeometry.Geometry.Fibration.StageChainRowsInhabitant

@[expose] public section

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

theorem marker_chart_properties {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    (PZ : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}
    (C : StageChainWithAdjustmentBound PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj) :
    type_of% (StageChainWithPlanes.stageChain_marker_chart_row C.toStageChainWithPlanes) :=
  C.toStageChainWithPlanes.stageChain_marker_chart_row

section Dihedral

attribute [local instance] dihedralTinyMetricSpace

theorem exists_dihedralTiny_marker_chart_properties (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound
        (dihedralRowZ β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
        Kj Ξ Γ S eg c cw (1 / 100000)),
      (dihedralRowZ β₂ γc Lmax σs ζ h).circle.centres = ∅ ∧
        (dihedralRowZ β₂ γc Lmax σs ζ h).edge.centres = ∅ ∧
        (dihedralRowZ β₂ γc Lmax σs ζ h).slim.centres = ∅ ∧
        type_of% (StageChainWithPlanes.stageChain_marker_chart_row C.toStageChainWithPlanes) := by
  refine (exists_dihedralTiny_chain Kj).imp fun Ξ h => h.imp fun Γ h =>
    h.imp fun S h => h.imp fun eg h => h.imp fun c h => h.imp fun cw h =>
    h.imp fun β₂ h => h.imp fun γc h => h.imp fun Lmax h => h.imp fun σs h =>
    h.imp fun ζ h => h.imp fun hβ h => h.imp fun C _ =>
      ⟨?_, ?_, ?_, by exact C.toStageChainWithPlanes.stageChain_marker_chart_row⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact dihedralTiny_not_mem_stratum (dihedralTinyRowBeta_le hβ) (by decide) p
      ((dihedralRowZ β₂ γc Lmax σs ζ hβ).circle.centres_subset hp)
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact dihedralTiny_not_isEdgePoint (by norm_num) p
      ((dihedralRowZ β₂ γc Lmax σs ζ hβ).edge.strong p hp)
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact dihedralTiny_not_mem_stratum (dihedralTinyRowBeta_le hβ) (by decide) p
      ((dihedralRowZ β₂ γc Lmax σs ζ hβ).slim.centres_subset hp).1

end Dihedral

end DifferentialGeometry.Geometry.Collapse
