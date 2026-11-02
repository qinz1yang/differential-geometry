import DifferentialGeometry.Geometry.Collapse.SlimArcEnds
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimDomainComponents74
import DifferentialGeometry.Geometry.Fibration.StageChainSlimEndFace
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.SlimBundle
import DifferentialGeometry.Geometry.Collapse.FiniteBlockMap
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
import DifferentialGeometry.Geometry.Fibration.GlobalBlockMap
import DifferentialGeometry.Geometry.Fibration.StageChainEJA
import DifferentialGeometry.Geometry.Fibration.StageChainSlimAtlas
import DifferentialGeometry.Geometry.Fibration.SlimSubmersion
import DifferentialGeometry.Geometry.Fibration.StageChainSlimFullRow
import DifferentialGeometry.Geometry.Fibration.StageChainSlimImage
import DifferentialGeometry.Geometry.Fibration.StageChainSlimPiece
import DifferentialGeometry.Geometry.Fibration.StageChainSlimZeroFaces
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Topology.Ehresmann.SurfaceIntervalProduct
import DifferentialGeometry.Topology.Manifold.OneManifold.SmoothCompactOneDomain
import DifferentialGeometry.Topology.Manifold.Orientation
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateParts
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MixedBoundary
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormRP3Pieces
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPieceExit
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TorusIntervalPiece
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Presentation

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

local instance closureSphereConnected_R74b : ConnectedSpace ClosureSphere.{0} :=
  have hS : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere (by
      rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one)
  Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous

theorem arcEnds_of_sets {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {Z : ZeroDomains W} {Cu : CuspCores W E} {pieceSet A : Set W.Carrier}
    {slice : Bool → Set W.Carrier} (S : Bool → Set W.Carrier) (hp : pieceSet = A)
    (hs : ∀ b, slice b = S b)
    (h : ∀ b : Bool, ∃ (k : Option (NeighbourFace Z Cu)) (fn : W.Carrier → ℝ)
        (near : TopologicalSpace.Opens W.Carrier),
      (∀ F, k = some F → S b = neighbourSet F) ∧
      (k = none → (near : Set W.Carrier) ⊆ W.interior) ∧
      (k = none → ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ fn near) ∧
      (k = none → ∀ x ∈ near, fn x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) fn x ≠ 0) ∧
      (k = none → S b = {x | x ∈ near ∧ fn x = 0}) ∧
      (k = none → A ∩ near = {x | x ∈ near ∧ fn x ≤ 0})) :
    Nonempty (ArcEnds Z Cu pieceSet slice) := by
  subst hp
  refine ArcEnds.exists_of_ends fun b => ?_
  rw [hs b]
  exact h b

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

theorem exists_slimArcEnd
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) {W : CompactCarrier.{0}} (φ : X ≃ₘ⟮𝓘(ℝ, E3), W.model⟯ W.Carrier)
    (hW : W.model.boundary W.Carrier = ∅) {n : ℕ} {E : BoundaryTori W n} {Z : ZeroDomains W}
    {Cu : CuspCores W E} (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hSD : C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier)
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \
            Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    (hfz : C.slimPiece K₃.carrier ∩ frontier C.zeroUnion =
      C.slimMap ⁻¹' (K₃.carrier ∩ C.slimFacePoints))
    (hfp : frontier (C.slimPiece K₃.carrier) = C.slimMap ⁻¹' (D₃.carrier \
      Subtype.val '' interior (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hz : ∀ y ∈ C.slimFacePoints,
      IsPreconnected (φ '' (C.slimMap ⁻¹' {y})) →
      (φ '' (C.slimMap ⁻¹' {y})).Nonempty →
      ∃ F : NeighbourFace Z Cu, φ '' (C.slimMap ⁻¹' {y}) = neighbourSet F)
    (k : Fin D₃.m) (b : Bool)
    (hconn : IsPreconnected (φ '' (C.slimMap ⁻¹' {D₃.arc k (iccEnd b)})))
    (hne : (φ '' (C.slimMap ⁻¹' {D₃.arc k (iccEnd b)})).Nonempty) :
    ∃ (kd : Option (NeighbourFace Z Cu)) (fn : W.Carrier → ℝ)
      (near : TopologicalSpace.Opens W.Carrier),
      (∀ F, kd = some F → φ '' (C.slimMap ⁻¹' {D₃.arc k (iccEnd b)}) = neighbourSet F) ∧
      (kd = none → (near : Set W.Carrier) ⊆ W.interior) ∧
      (kd = none → ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ fn near) ∧
      (kd = none → ∀ x ∈ near, fn x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) fn x ≠ 0) ∧
      (kd = none → φ '' (C.slimMap ⁻¹' {D₃.arc k (iccEnd b)}) =
        {x | x ∈ near ∧ fn x = 0}) ∧
      (kd = none → φ '' (C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1)) ∩ near =
        {x | x ∈ near ∧ fn x ≤ 0}) := by
  have hyk : D₃.arc k (iccEnd b) = D₃.arc k 0 ∨ D₃.arc k (iccEnd b) = D₃.arc k 1 := by
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hyS : D₃.arc k (iccEnd b) ∈ ({D₃.arc k 0, D₃.arc k 1} :
      Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) := hyk
  rcases C.slim_arc_end_kinds K₃ D₃ hKF hSD hdD hfz hfp k hyS with
    ⟨hyF, -, -⟩ | ⟨-, hyC, -, -⟩
  · obtain ⟨F, hF⟩ := hz _ hyF hconn hne
    exact ⟨some F, fun _ => 0, ⊥, fun F' hF' => (Option.some.inj hF') ▸ hF,
      fun h => absurd h (Option.some_ne_none _), fun h => absurd h (Option.some_ne_none _),
      fun h => absurd h (Option.some_ne_none _), fun h => absurd h (Option.some_ne_none _),
      fun h => absurd h (Option.some_ne_none _)⟩
  · obtain ⟨U, h, hUo, hfU, -, -, hh, hsurj, hlev, hside⟩ :=
      C.slim_free_end_tube hεr D₃ ⟨k, hyk⟩ hyC
    have hRc : IsClosed (⋃ i' ∈ ({Sum.inl k}ᶜ : Set (Fin D₃.m ⊕ Fin D₃.l)), D₃.piece74 i') :=
      D₃.isClosed_others74 (Sum.inl k)
    have hyR : D₃.arc k (iccEnd b) ∉
        ⋃ i' ∈ ({Sum.inl k}ᶜ : Set (Fin D₃.m ⊕ Fin D₃.l)), D₃.piece74 i' := by
      intro hyR
      obtain ⟨i', hmem, hy'⟩ := mem_iUnion₂.mp hyR
      have hyk' : D₃.arc k (iccEnd b) ∈ D₃.piece74 (Sum.inl k) := ⟨iccEnd b, (iccEnd b).2, rfl⟩
      exact Set.disjoint_left.mp (D₃.disjoint_piece74 (Ne.symm hmem)) hyk' hy'
    have hU'o : IsOpen (U ∩ C.slimMap ⁻¹'
        (⋃ i' ∈ ({Sum.inl k}ᶜ : Set (Fin D₃.m ⊕ Fin D₃.l)), D₃.piece74 i')ᶜ) :=
      hUo.inter (hRc.isOpen_compl.preimage C.continuous_slimMap)
    have hfU' : C.slimMap ⁻¹' {D₃.arc k (iccEnd b)} ⊆ U ∩ C.slimMap ⁻¹'
        (⋃ i' ∈ ({Sum.inl k}ᶜ : Set (Fin D₃.m ⊕ Fin D₃.l)), D₃.piece74 i')ᶜ := fun x hx =>
      ⟨hfU hx, by
        have hxy : C.slimMap x = D₃.arc k (iccEnd b) := hx
        rw [mem_preimage, hxy]
        exact hyR⟩
    have hlev' : {x | x ∈ (U ∩ C.slimMap ⁻¹'
        (⋃ i' ∈ ({Sum.inl k}ᶜ : Set (Fin D₃.m ⊕ Fin D₃.l)), D₃.piece74 i')ᶜ) ∧ h x = 0} =
        C.slimMap ⁻¹' {D₃.arc k (iccEnd b)} := by
      ext x
      constructor
      · rintro ⟨hxU', hx0⟩
        rw [← hlev]
        exact ⟨hxU'.1, hx0⟩
      · intro hx
        have hx' : x ∈ {x | x ∈ U ∧ h x = 0} := hlev ▸ hx
        exact ⟨hfU' hx, hx'.2⟩
    have hside' : C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1) ∩ (U ∩ C.slimMap ⁻¹'
        (⋃ i' ∈ ({Sum.inl k}ᶜ : Set (Fin D₃.m ⊕ Fin D₃.l)), D₃.piece74 i')ᶜ) =
        {x | x ∈ (U ∩ C.slimMap ⁻¹'
          (⋃ i' ∈ ({Sum.inl k}ᶜ : Set (Fin D₃.m ⊕ Fin D₃.l)), D₃.piece74 i')ᶜ) ∧ h x ≤ 0} := by
      ext x
      constructor
      · rintro ⟨hxA, hxU'⟩
        have hxD : C.slimMap x ∈ D₃.carrier := by
          rw [D₃.carrier_eq_iUnion_piece74]
          exact mem_iUnion.mpr ⟨Sum.inl k, hxA⟩
        have hmem : x ∈ U ∩ C.slimMap ⁻¹' D₃.carrier := ⟨hxU'.1, hxD⟩
        rw [hside] at hmem
        exact ⟨hxU', hmem.2⟩
      · rintro ⟨hxU', hx0⟩
        have hmem : x ∈ {x | x ∈ U ∧ h x ≤ 0} := ⟨hxU'.1, hx0⟩
        rw [← hside] at hmem
        have hxD := hmem.2
        rw [D₃.carrier_eq_iUnion_piece74] at hxD
        obtain ⟨i', hi'⟩ := mem_iUnion.mp hxD
        by_cases hii : i' = Sum.inl k
        · subst hii
          exact ⟨hi', hxU'⟩
        · exact absurd (mem_biUnion (show i' ∈ ({Sum.inl k}ᶜ : Set _) from hii) hi') hxU'.2
    obtain ⟨fn, near, h1, h2, h3, h4, h5⟩ := exists_freeEndFunction φ hW hU'o
      (hh.mono inter_subset_left) (fun x hx => hsurj x hx.1) hlev' hside'
    exact ⟨none, fn, near, fun F hF => absurd hF.symm (Option.some_ne_none F), fun _ => h1,
      fun _ => h2, fun _ => h3, fun _ => h4, fun _ => h5⟩

theorem slim_arcEnds_of_product74
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) {W : CompactCarrier.{0}} (φ : X ≃ₘ⟮𝓘(ℝ, E3), W.model⟯ W.Carrier)
    (hW : W.model.boundary W.Carrier = ∅) {n : ℕ} {E : BoundaryTori W n} {Z : ZeroDomains W}
    {Cu : CuspCores W E} (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hKF : Disjoint (K₃.carrier \
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hSD : C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier)
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    (hfz : C.slimPiece K₃.carrier ∩ frontier C.zeroUnion =
      C.slimMap ⁻¹' (K₃.carrier ∩ C.slimFacePoints))
    (hfp : frontier (C.slimPiece K₃.carrier) = C.slimMap ⁻¹' (D₃.carrier \
      Subtype.val '' interior (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hz : ∀ y ∈ C.slimFacePoints,
      IsPreconnected (φ '' (C.slimMap ⁻¹' {y})) →
      (φ '' (C.slimMap ⁻¹' {y})).Nonempty →
      ∃ F : NeighbourFace Z Cu, φ '' (C.slimMap ⁻¹' {y}) = neighbourSet F)
    (k : Fin D₃.m) {F : Type} [TopologicalSpace F] [ConnectedSpace F] {EF HF : Type*}
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF]
    {IF : ModelWithCorners ℝ EF HF} [ChartedSpace HF F]
    {F₀ : StandardWholeSurfaceFibre C.slimSubmersion IF F (D₃.arc k 0)}
    (Wp : WholeSurfaceIntervalProduct C.slimSubmersion (D₃.toRegularEmbeddedArc k) F₀) :
    Nonempty (ArcEnds Z Cu (range (φ ∘ Wp.map))
      fun b => range fun z => (φ ∘ Wp.map) (z, iccEnd b)) := by
  have hcont : ∀ b : Bool, Continuous fun z : F => (φ ∘ Wp.map) (z, iccEnd b) := fun b =>
    φ.continuous.comp (Wp.smooth.continuous.comp (continuous_id.prodMk continuous_const))
  have hrange : ∀ b : Bool, range (fun z : F => (φ ∘ Wp.map) (z, iccEnd b)) =
      φ '' (C.slimMap ⁻¹' {D₃.arc k (iccEnd b)}) := fun b =>
    wholeSurfaceIntervalProduct_range_end_comp Wp φ b
  refine arcEnds_of_sets (A := φ '' (C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1)))
    (fun b => φ '' (C.slimMap ⁻¹' {D₃.arc k (iccEnd b)}))
    (wholeSurfaceIntervalProduct_range_comp Wp φ) hrange fun b => ?_
  exact C.exists_slimArcEnd hεr φ hW K₃ D₃ hKF hSD hdD hfz hfp hz k b
    (by rw [← hrange b]; exact isPreconnected_range (hcont b))
    (by rw [← hrange b]; exact range_nonempty _)

theorem exists_slimArcExit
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
      a.injective).trans (wholeSurfaceIntervalProduct_range_comp Wp φ), Or.inl ⟨a, rfl,
      fun z => (congrArg C.slimMap (φ.symm_apply_apply (Wp.map z))).trans (Wp.proj_eq z),
      fun b => wholeSurfaceIntervalProduct_range_end_comp Wp φ b⟩⟩
  · obtain ⟨ends⟩ := C.slim_arcEnds_of_product74 hεr φ hW K₃ D₃ hKF hSD hdD hfz hfp hz k Wp
    let a : TorusArcExit Z Cu :=
      TorusArcExit.ofProduct φ Wp.map Wp.smooth Wp.fullRank Wp.injective ends
    exact ⟨.torusArc a, (range_torusIntervalPiece a.F a.smooth (torusArc_bijective74 a)
      a.injective).trans (wholeSurfaceIntervalProduct_range_comp Wp φ), Or.inr ⟨a, rfl,
      fun z => (congrArg C.slimMap (φ.symm_apply_apply (Wp.map z))).trans (Wp.proj_eq z),
      fun b => wholeSurfaceIntervalProduct_range_end_comp Wp φ b⟩⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
