module

public import DifferentialGeometry.Geometry.Collapse.SlimArcExits
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.Fibration.SlimBundle

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] Collapse.LocalChartAtlas.instMetricN Collapse.LocalChartAtlas.instChartedN
  Collapse.LocalChartAtlas.instMetricC

namespace StageChainWithAdjustmentBound

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : Collapse.LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem _root_.DifferentialGeometry.Geometry.Collapse.StageChainWithAdjustmentBound.exists_slimArcExit
    (C : Collapse.StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hK : 5 ≤ K) {W : CompactCarrier.{0}}
    (φ : X ≃ₘ⟮𝓘(ℝ, E3), W.model⟯ W.Carrier) (hW : W.model.boundary W.Carrier = ∅) {n : ℕ}
    {E : Geometrization.GraphPresentation.BoundaryTori W n} {Z : ZeroDomains W} {Cu : CuspCores W E}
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
      ((K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    (hz : ∀ y ∈ C.slimFacePoints,
      IsPreconnected (φ '' (C.slimMap ⁻¹' {y})) →
      (φ '' (C.slimMap ⁻¹' {y})).Nonempty →
      ∃ F : NeighbourFace Z Cu, φ '' (C.slimMap ⁻¹' {y}) = neighbourSet F)
    (k : Fin D₃.m) :
    ∃ x : SlimPieceExit Z Cu,
      range x.piece.map = φ '' (C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1)) ∧
      ((∃ a : SphereArcExit Z Cu, x = .sphereArc a ∧
          (∀ z, C.slimMap (φ.symm (a.F z)) = D₃.arc k z.2) ∧
          ∀ b, range (fun z => a.F (z, iccEnd b)) =
            φ '' (C.slimMap ⁻¹' {D₃.arc k (iccEnd b)})) ∨
        (∃ a : TorusArcExit Z Cu, x = .torusArc a ∧
          (∀ z, C.slimMap (φ.symm (a.F z)) = D₃.arc k z.2) ∧
          ∀ b, range (fun z => a.F (z, iccEnd b)) =
            φ '' (C.slimMap ⁻¹' {D₃.arc k (iccEnd b)}))) := by
  obtain ⟨hSD, -, -, -, -, -, hfz, -, hfp⟩ := C.slim_piece_facts hεr K₃ D₃ hD hKs hKF hDreg
  rcases C.slim_arc_product hK (D₃.toRegularEmbeddedArc k) with ⟨F₀, ⟨Wp⟩⟩ | ⟨F₀, ⟨Wp⟩⟩
  · obtain ⟨ends⟩ := C.slim_arcEnds_of_product74 hεr φ hW K₃ D₃ hKF hSD hdD hfz hfp hz k Wp
    let a : SphereArcExit Z Cu :=
      SphereArcExit.ofProduct φ Wp.map Wp.smooth Wp.fullRank Wp.injective ends
    exact ⟨.sphereArc a, (range_sphereIntervalPiece a.F a.smooth (sphereArc_bijective74 a)
      a.injective).trans (Collapse.wholeSurfaceIntervalProduct_range_comp Wp φ), Or.inl ⟨a, rfl,
      fun z => (congrArg C.slimMap (φ.symm_apply_apply (Wp.map z))).trans (Wp.proj_eq z),
      fun b => Collapse.wholeSurfaceIntervalProduct_range_end_comp Wp φ b⟩⟩
  · obtain ⟨ends⟩ := C.slim_arcEnds_of_product74 hεr φ hW K₃ D₃ hKF hSD hdD hfz hfp hz k Wp
    let a : TorusArcExit Z Cu :=
      TorusArcExit.ofProduct φ Wp.map Wp.smooth Wp.fullRank Wp.injective ends
    exact ⟨.torusArc a, (range_torusIntervalPiece a.F a.smooth (torusArc_bijective74 a)
      a.injective).trans (Collapse.wholeSurfaceIntervalProduct_range_comp Wp φ), Or.inr ⟨a, rfl,
      fun z => (congrArg C.slimMap (φ.symm_apply_apply (Wp.map z))).trans (Wp.proj_eq z),
      fun b => Collapse.wholeSurfaceIntervalProduct_range_end_comp Wp φ b⟩⟩
end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse
