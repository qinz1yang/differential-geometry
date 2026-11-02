import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainOrientedRowsSource
import DifferentialGeometry.Geometry.Fibration.StageChainEdgeSlimCharts
import DifferentialGeometry.Geometry.Fibration.StageChainRowsInhabitant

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
  exact (exists_dihedralTiny_chain Kj).imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun C _ => ⟨rfl, rfl, rfl, by exact C.toStageChainWithPlanes.stageChain_marker_chart_row⟩

end Dihedral

end DifferentialGeometry.Geometry.Collapse
