module

public import DifferentialGeometry.Geometry.Fibration.EdgeZeroFaceLocal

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

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChainWithAdjustmentBound

theorem edge_zero_face_local_and_fibre {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    (PZ : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}
    (C : StageChainWithAdjustmentBound PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2)
    (Kb : Set (BlockSpace (fun _ : GlobalBlockIndex PZ.toLocalChartFamily PZ.zero =>
      EuclideanSpace ℝ (Fin 2))))
    (hKc : IsClosed Kb) (k : PZ.zero.finite_centres.toFinset) {q : X}
    (hq : q ∈ frontier (zspDomain PZ.toLocalChartFamily PZ.zero k C.E))
    (hK : C.slimMap q ∉ Kb) :
    type_of% (C.toStageChainWithPlanes.edge_zero_face_carrier_local hεr hKc k hq hK) ∧
      ∀ y : X, (gafStageQ PZ.toLocalChartFamily PZ.zero 1).starProjection (C.toChain.E y) =
        (gafStageQ PZ.toLocalChartFamily PZ.zero 1).starProjection (C.toChain.E q) →
      y ∈ frontier (zspDomain PZ.toLocalChartFamily PZ.zero k C.E) ∧
        y ∈ C.outsideSlimPieceInterior Kb :=
  ⟨C.toStageChainWithPlanes.edge_zero_face_carrier_local hεr hKc k hq hK,
    fun _ hy => C.toStageChainWithPlanes.edge_zero_fibre_subset hεr Kb k hq hK hy⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
