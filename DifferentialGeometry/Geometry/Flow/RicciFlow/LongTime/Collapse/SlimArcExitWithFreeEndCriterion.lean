import DifferentialGeometry.Geometry.Collapse.SlimArcFreeEnds
import DifferentialGeometry.Geometry.Collapse.SlimArcEndsWithNeighbourFaces
import DifferentialGeometry.Geometry.Collapse.SlimArcEnds
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimDomainComponents74
import DifferentialGeometry.Geometry.Fibration.EdgeSlimDescent
import DifferentialGeometry.Geometry.Collapse.SlimArcEndFreeEnds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.SlimBundle

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

namespace StageChainWithAdjustmentBound

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem slim_arc_exit3
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hK : 5 ≤ K) {W : CompactCarrier.{0}}
    (φ : X ≃ₘ⟮𝓘(ℝ, E3), W.model⟯ W.Carrier) (hW : W.model.boundary W.Carrier = ∅) {n : ℕ}
    {E : BoundaryTori W n} {Z : ZeroDomains W} {Cu : CuspCores W E}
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
          (∀ b, range (fun z => a.F (z, iccEnd b)) =
            φ '' (C.slimMap ⁻¹' {D₃.arc k (iccEnd b)})) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
              (e : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), C.slimMap (φ.symm y) ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier),
                a.ends.fn b y = e (C.slimMap (φ.symm y))) ∧
          ∀ b : Bool, a.ends.kind b = none ↔ D₃.arc k (iccEnd b) ∉ C.slimFacePoints) ∨
        (∃ a : TorusArcExit Z Cu, x = .torusArc a ∧
          (∀ z, C.slimMap (φ.symm (a.F z)) = D₃.arc k z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) =
            φ '' (C.slimMap ⁻¹' {D₃.arc k (iccEnd b)})) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
              (e : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), C.slimMap (φ.symm y) ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier),
                a.ends.fn b y = e (C.slimMap (φ.symm y))) ∧
          ∀ b : Bool, a.ends.kind b = none ↔ D₃.arc k (iccEnd b) ∉ C.slimFacePoints)) := by
  obtain ⟨hSD, -, -, -, -, -, hfz, -, hfp⟩ := C.slim_piece_facts hεr K₃ D₃ hD hKs hKF hDreg
  rcases C.slim_arc_product hK (D₃.toRegularEmbeddedArc k) with ⟨F₀, ⟨Wp⟩⟩ | ⟨F₀, ⟨Wp⟩⟩
  · obtain ⟨ends, hends⟩ := C.slim_arcEnds_of_product3 hεr φ hW K₃ D₃ hKF hSD hdD hfz hfp
      hz k Wp
    let a := SphereArcExit.ofProduct φ Wp.map Wp.smooth Wp.fullRank Wp.injective ends
    refine ⟨.sphereArc a, (range_sphereIntervalPiece a.F a.smooth (sphereArc_bijective74 a)
      a.injective).trans (wholeSurfaceIntervalProduct_range_comp Wp φ), Or.inl ⟨a, rfl, fun z => ?_,
      fun b => wholeSurfaceIntervalProduct_range_end_comp Wp φ b, fun b hb => ?_, fun b => (hends b).2⟩⟩
    · change C.slimMap (φ.symm (φ (Wp.map z))) = _
      rw [φ.symm_apply_apply]
      exact Wp.proj_eq z
    · obtain ⟨e, he, hfe⟩ := (hends b).1 hb
      exact ⟨univ, e, isOpen_univ, he.contDiffOn, fun y _ => mem_univ _, fun y _ => hfe y⟩
  · obtain ⟨ends, hends⟩ := C.slim_arcEnds_of_product3 hεr φ hW K₃ D₃ hKF hSD hdD hfz hfp
      hz k Wp
    let a := TorusArcExit.ofProduct φ Wp.map Wp.smooth Wp.fullRank Wp.injective ends
    refine ⟨.torusArc a, (range_torusIntervalPiece a.F a.smooth (torusArc_bijective74 a)
      a.injective).trans (wholeSurfaceIntervalProduct_range_comp Wp φ), Or.inr ⟨a, rfl, fun z => ?_,
      fun b => wholeSurfaceIntervalProduct_range_end_comp Wp φ b, fun b hb => ?_, fun b => (hends b).2⟩⟩
    · change C.slimMap (φ.symm (φ (Wp.map z))) = _
      rw [φ.symm_apply_apply]
      exact Wp.proj_eq z
    · obtain ⟨e, he, hfe⟩ := (hends b).1 hb
      exact ⟨univ, e, isOpen_univ, he.contDiffOn, fun y _ => mem_univ _, fun y _ => hfe y⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
