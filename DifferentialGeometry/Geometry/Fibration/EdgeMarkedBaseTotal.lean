module

public import DifferentialGeometry.Geometry.Fibration.EdgeBaseTotal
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

theorem edgeMarkedBase_and_edgeTotal_properties {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    (PZ : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (Ĉ : StageChainWithPlanes PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hΔ : 2 ≤ Δ) : type_of% (Ĉ.row hΔ) :=
  Ĉ.row hΔ

section Dihedral

attribute [local instance] dihedralTinyMetricSpace

theorem exists_dihedralTiny_edgeMarkedBase_and_edgeTotal_properties (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound
        (dihedralRowZ β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
        Kj Ξ Γ S eg c cw (1 / 100000)),
      (dihedralRowZ β₂ γc Lmax σs ζ h).circle.centres = ∅ ∧
        (dihedralRowZ β₂ γc Lmax σs ζ h).edge.centres = ∅ ∧
        (dihedralRowZ β₂ γc Lmax σs ζ h).slim.centres = ∅ ∧
        type_of% (C.toStageChainWithPlanes.row (by norm_num : (2 : ℝ) ≤ 1200)) := by
  exact (exists_dihedralTiny_chain Kj).imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun β₂ h => h.imp fun γc h => h.imp fun Lmax h => h.imp fun σs h =>
    h.imp fun ζ h => h.imp fun hβ h => h.imp fun C _ => ⟨by
      ext p
      constructor
      · intro hp
        exact dihedralTiny_not_mem_stratum (dihedralTinyRowBeta_le hβ)
          (by decide : (2 : Fin 4) ≠ 0) p
          ((dihedralRowZ β₂ γc Lmax σs ζ hβ).circle.centres_subset hp)
      · intro hp
        exact hp.elim,
    by
      ext p
      constructor
      · intro hp
        exact dihedralTiny_not_isEdgePoint (by norm_num : (0 : ℝ) ≤ 1 / 4) p
          ((dihedralRowZ β₂ γc Lmax σs ζ hβ).edge.strong p hp)
      · intro hp
        exact hp.elim,
    by
      ext p
      constructor
      · intro hp
        exact dihedralTiny_not_mem_stratum (dihedralTinyRowBeta_le hβ)
          (by decide : (1 : Fin 4) ≠ 0) p
          (((dihedralRowZ β₂ γc Lmax σs ζ hβ).slim.centres_subset hp).1)
      · intro hp
        exact hp.elim,
      C.toStageChainWithPlanes.row (by norm_num : (2 : ℝ) ≤ 1200)⟩

end Dihedral

end DifferentialGeometry.Geometry.Collapse
