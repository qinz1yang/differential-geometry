module

public import DifferentialGeometry.Geometry.Fibration.StageChainCircleBundle
public import DifferentialGeometry.Geometry.Fibration.CircleRemainder
public import DifferentialGeometry.Geometry.Fibration.CircleSlimFibreIsotopy

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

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

theorem circle_remainder_row {cadj : ℝ}
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM)
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    (hcpt : IsCompact (C.edgeCarrier K₃ ∩
      Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ})) :
    type_of% (C.circle_row hβ hd) ∧
    type_of% (StageChainWithAdjustmentBound.circle_bundle P C hβ hd) ∧
    (∀ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      type_of% (C.toStageChainWithPlanes.circle_piece C.c_two_lt hβ hd i) ∧
      type_of% (C.toChain.circle_chart_map C.c_two_lt hβ hd i) ∧
      type_of% (C.toChain.circle_local_trivial C.c_two_lt hβ hd i)) ∧
    (∀ w (hW : w ∈ C.toChain.finalBase 0)
      (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
      (hm : 9 / 10 * ρ i.1 < blockMarkerCLM
        (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w)
      (hr : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
        4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w),
      type_of% (C.toStageChainWithPlanes.circle_isotopy C.c_two_lt hβ hd w hW i hm hr)) ∧
    (type_of% C.toStageChainWithPlanes.isOpen_edgeCandidate ∧
      type_of% (C.toStageChainWithPlanes.coverage_by_zero_circle_slim_or_interior
        (hσc.trans (by norm_num))) ∧
      ∀ p p' (h : C.toChain.E p = C.toChain.E p'), type_of% (C.toChain.fibre_constancy h)) ∧
    type_of% (C.remainder_saturated A hβ hd hεr (hσc.trans (by norm_num)) hγ hγ1 hΔ2 hc hϑ
      hε0 hε hγc hγc1 hβc1 K₃ D₃ hD hKs hKF hDreg hdD) ∧
    type_of% (C.remainder_compact_given hεr K₃ D₃ hD hKs hDreg) ∧
    type_of% (C.rim_at_height_eq_whole_circle_fibre hβ hd) ∧
    type_of% (C.edge_rim_and_corner_properties A hβ hd hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt) :=
  ⟨C.circle_row hβ hd, StageChainWithAdjustmentBound.circle_bundle P C hβ hd,
    fun i => ⟨C.toStageChainWithPlanes.circle_piece C.c_two_lt hβ hd i,
      C.toChain.circle_chart_map C.c_two_lt hβ hd i,
      C.toChain.circle_local_trivial C.c_two_lt hβ hd i⟩,
    fun w hW i hm hr => C.toStageChainWithPlanes.circle_isotopy C.c_two_lt hβ hd w hW i hm hr,
    ⟨C.toStageChainWithPlanes.isOpen_edgeCandidate,
      C.toStageChainWithPlanes.coverage_by_zero_circle_slim_or_interior (hσc.trans (by norm_num)),
      fun _ _ h => C.toChain.fibre_constancy h⟩,
    C.remainder_saturated A hβ hd hεr (hσc.trans (by norm_num)) hγ hγ1 hΔ2 hc hϑ hε0 hε
      hγc hγc1 hβc1 K₃ D₃ hD hKs hKF hDreg hdD,
    C.remainder_compact_given hεr K₃ D₃ hD hKs hDreg,
    C.rim_at_height_eq_whole_circle_fibre hβ hd,
    C.edge_rim_and_corner_properties A hβ hd hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD hKs hKF
      hDreg hdD hcpt⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
