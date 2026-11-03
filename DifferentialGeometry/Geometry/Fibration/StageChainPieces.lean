module

public import DifferentialGeometry.Geometry.Fibration.StageChainEZeroFacesStandard
public import DifferentialGeometry.Geometry.Fibration.StageChainSlimZeroFaces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem StageChainWithPlanes.zero_pieces
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hεr : εr < 1 / 2) :
    Finite P.zero.finite_centres.toFinset ∧
    Ĉ.zeroUnion = ⋃ k : P.zero.finite_centres.toFinset,
      zspDomain P.toLocalChartFamily P.zero k Ĉ.E ∧
    IsCompact Ĉ.zeroUnion ∧
    frontier Ĉ.zeroUnion = ⋃ k : P.zero.finite_centres.toFinset,
      frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
    (∀ k : P.zero.finite_centres.toFinset,
      IsCompact (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
      frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) =
        zspFace P.toLocalChartFamily P.zero k Ĉ.E) ∧
    (∀ k k' : P.zero.finite_centres.toFinset, k ≠ k' →
      Disjoint (zspDomain P.toLocalChartFamily P.zero k Ĉ.E)
        (zspDomain P.toLocalChartFamily P.zero k' Ĉ.E)) ∧
    type_of% (Ĉ.row_strong hεr) := by
  have hcpt : ∀ k : P.zero.finite_centres.toFinset,
      IsCompact (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) := fun k =>
    (Ĉ.zeroDomain_isCompact_and_defined hεr k).1
  have hdisj : ∀ k k' : P.zero.finite_centres.toFinset, k ≠ k' →
      Disjoint (zspDomain P.toLocalChartFamily P.zero k Ĉ.E)
        (zspDomain P.toLocalChartFamily P.zero k' Ĉ.E) := fun k k' hkk =>
    Ĉ.disjoint hεr hkk
  obtain ⟨-, hfr⟩ := frontier_disjoint_iUnion
    (fun k : P.zero.finite_centres.toFinset => zspDomain P.toLocalChartFamily P.zero k Ĉ.E)
    (fun k => (hcpt k).isClosed) hdisj
  refine ⟨inferInstance, rfl, isCompact_iUnion hcpt, hfr, fun k => ⟨hcpt k, ?_⟩, hdisj,
    Ĉ.row_strong hεr⟩
  obtain ⟨-, -, hfk, -⟩ := (Ĉ.row_strong hεr).1.1 k
  exact hfk

namespace StageChainWithAdjustmentBound

section Slim

end Slim

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
