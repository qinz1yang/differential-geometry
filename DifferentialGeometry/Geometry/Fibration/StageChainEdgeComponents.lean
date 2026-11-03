module

public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeCompactDomain
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeBaseComponents

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition DifferentialGeometry.Topology.Manifold.OneManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithPlanes

variable {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

theorem edgeBase_components (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) :
    let _ := A.edgeChartedSpace1
    have _ := A.edge_isManifold1.1
    ∀ {Cb : Set Ĉ.edgeBaseOpens}, IsCompact Cb →
    (∀ c ∈ frontier Cb,
      ∃ U : TopologicalSpace.Opens Ĉ.edgeBaseOpens, c ∈ U ∧ ∃ φ : Ĉ.edgeBaseOpens → ℝ,
        ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧
          Cb ∩ U = {c' | c' ∈ U ∧ 0 ≤ φ c'}) →
    ∃ (m l : ℕ) (e : (Fin m ⊕ Fin l) ≃ Component Cb)
      (a : Fin m → Icc (0 : ℝ) 1 → Ĉ.edgeBaseOpens)
      (c : Fin l → Circle → Ĉ.edgeBaseOpens)
      (ε : (Fin m × Bool) ≃ {x : Ĉ.edgeBaseOpens // x ∈ frontier Cb}),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡∂ 1) (𝓡 1) ∞ (a i)) ∧
      (∀ i, range (a i) = (e (Sum.inl i)).1) ∧
      (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ (c j)) ∧
      (∀ j, range (c j) = (e (Sum.inr j)).1) ∧
      ∀ i b, (ε (i, b)).1 = a i (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.iccEnd b) := by
  intro _ _ Cb hC hdom
  exact finite_interval_circle_components hC hdom

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

section Assembly

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem components
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain) (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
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
    (hcpt : IsCompact (C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier ∩
      Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ})) :
    let _ := A.edgeChartedSpace1
    have _ := A.edge_isManifold1.1
    ∃ (m l : ℕ) (e : (Fin m ⊕ Fin l) ≃ Component
        (C.edgeProj '' {x : C.edgeSource |
        (x : X) ∈ C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier ∧ C.edgeHeight x ≤ 4 * Δ}))
      (a : Fin m → Icc (0 : ℝ) 1 → C.edgeBaseOpens)
      (c : Fin l → Circle → C.edgeBaseOpens)
      (ε : (Fin m × Bool) ≃ {x : C.edgeBaseOpens // x ∈ frontier
        (C.edgeProj '' {x : C.edgeSource |
        (x : X) ∈ C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier ∧ C.edgeHeight x ≤ 4 * Δ})}),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡∂ 1) (𝓡 1) ∞ (a i)) ∧
      (∀ i, range (a i) = (e (Sum.inl i)).1) ∧
      (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ (c j)) ∧
      (∀ j, range (c j) = (e (Sum.inr j)).1) ∧
      ∀ i b, (ε (i, b)).1 = a i (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.iccEnd b) := by
  obtain ⟨hC, -, hdom⟩ := C.edgeCompactDomain A hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1
    K₃ D₃ hD hKs hKF hDreg hdD hcpt
  exact C.toStageChainWithPlanes.edgeBase_components A hC hdom

end Assembly

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
