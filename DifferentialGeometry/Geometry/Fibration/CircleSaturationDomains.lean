module

public import DifferentialGeometry.Geometry.Fibration.CircleSaturationOnDomains

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

namespace StageChainWithAdjustmentBound

theorem exists_circleSaturationDomains {cadj : ℝ}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A4 : SmoothStageBasis Ĉ.toChain) (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 3 / 4) (hΔ2 : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) :
    ∃ (K₃ D₃ : SmoothCompactOneDomain Ĉ.slimBs)
      (hD : D₃.carrier = K₃.carrier ∩ Ĉ.slimC3)
      (hKs : Ĉ.toChain.slimSlabImage ∪ Ĉ.slimFacePoints ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs))
      (hKF : Disjoint (K₃.carrier \
          Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs))
        Ĉ.slimFacePoints)
      (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
          (Subtype.val ⁻¹' D₃.carrier : Set Ĉ.slimBs)))
      (hdD : D₃.carrier \ Subtype.val '' interior
          (Subtype.val ⁻¹' D₃.carrier : Set Ĉ.slimBs) =
        ((K₃.carrier \ Subtype.val '' interior
              (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs)) ∩
            Subtype.val '' interior (Subtype.val ⁻¹' Ĉ.slimC3 : Set Ĉ.slimBs)) ∪
          (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs) ∩
            Ĉ.slimFacePoints)),
      type_of% (Ĉ.saturation_given A4 hεr hσc hγ hγ1 hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 K₃
        D₃ hD hKs hKF hDreg hdD) := by
  obtain ⟨K₃, D₃, hD, hKs, hKF, hDreg, hdD⟩ := Ĉ.exists_compact_slim_base_and_interior_domain hεr
  exact ⟨K₃, D₃, hD, hKs, hKF, hDreg, hdD, Ĉ.saturation_given A4 hεr hσc hγ hγ1 hΔ2 hc
    hϑ hε0 hε hγc hγc1 hβc1 K₃ D₃ hD hKs hKF hDreg hdD⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
