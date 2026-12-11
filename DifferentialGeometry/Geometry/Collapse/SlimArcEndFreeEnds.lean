module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimCircle
public import DifferentialGeometry.Geometry.Boundary.DefiningFunction.RegularLevelSet
public import DifferentialGeometry.Geometry.Collapse.SlimArcEnds
public import DifferentialGeometry.Topology.Manifold.OneManifold.SmoothCompactOneDomainComponents
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeSlimDescent
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSlimFullRow
public import DifferentialGeometry.Topology.Ehresmann.SurfaceIntervalProduct

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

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

theorem slim_arcEnd3
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) {W : CompactCarrier.{0}} (φ : X ≃ₘ⟮𝓘(ℝ, E3), W.model⟯ W.Carrier)
    (hW : W.model.boundary W.Carrier = ∅) {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {Z : ZeroDomains W}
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
        {x | x ∈ near ∧ fn x ≤ 0}) ∧
      (kd = none → ∃ a : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ,
        ContDiff ℝ ∞ a ∧ ∀ y, fn y = a (C.slimMap (φ.symm y))) ∧
      (kd = none ↔ D₃.arc k (iccEnd b) ∉ C.slimFacePoints) := by
  have hyk : D₃.arc k (iccEnd b) = D₃.arc k 0 ∨ D₃.arc k (iccEnd b) = D₃.arc k 1 := by
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hyS : D₃.arc k (iccEnd b) ∈ ({D₃.arc k 0, D₃.arc k 1} :
      Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) := hyk
  rcases C.slim_arc_end_kinds K₃ D₃ hKF hSD hdD hfz hfp k hyS with
    ⟨hyF, -, -⟩ | ⟨hyKb, hyC, -, -⟩
  · obtain ⟨F, hF⟩ := hz _ hyF hconn hne
    exact ⟨some F, fun _ => 0, ⊥, fun F' hF' => (Option.some.inj hF') ▸ hF,
      fun h => absurd h (Option.some_ne_none _), fun h => absurd h (Option.some_ne_none _),
      fun h => absurd h (Option.some_ne_none _), fun h => absurd h (Option.some_ne_none _),
      fun h => absurd h (Option.some_ne_none _), fun h => absurd h (Option.some_ne_none _),
      ⟨fun h => absurd h (Option.some_ne_none _), fun h => absurd hyF h⟩⟩
  · obtain ⟨U, h, a, hUo, hfU, -, hh, hsurj, hlev, hside, ha, hha⟩ :=
      C.slim_free_end_tube_descent hεr D₃ ⟨k, hyk⟩ hyC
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
    obtain ⟨near, h1, h2, h3, h4, h5⟩ := exists_freeEnd2 φ hW hU'o
      (hh.mono inter_subset_left) (fun x hx => hsurj x hx.1) hlev' hside'
    exact ⟨none, h ∘ φ.symm, near, fun F hF => absurd hF.symm (Option.some_ne_none F),
      fun _ => h1, fun _ => h2, fun _ => h3, fun _ => h4, fun _ => h5,
      fun _ => ⟨a, ha, fun y => hha _⟩,
      ⟨fun _ => fun hF => Set.disjoint_left.mp hKF hyKb hF, fun _ => rfl⟩⟩

theorem slim_arcEnds_of_product3
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) {W : CompactCarrier.{0}} (φ : X ≃ₘ⟮𝓘(ℝ, E3), W.model⟯ W.Carrier)
    (hW : W.model.boundary W.Carrier = ∅) {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {Z : ZeroDomains W}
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
    ∃ ends : ArcEnds Z Cu (range (φ ∘ Wp.map))
        (fun b => range fun z => (φ ∘ Wp.map) (z, iccEnd b)),
      ∀ b, (ends.kind b = none →
        ∃ a : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ,
          ContDiff ℝ ∞ a ∧ ∀ y, ends.fn b y = a (C.slimMap (φ.symm y))) ∧
        (ends.kind b = none ↔ D₃.arc k (iccEnd b) ∉ C.slimFacePoints) := by
  have hcont : ∀ b : Bool, Continuous fun z : F => (φ ∘ Wp.map) (z, iccEnd b) := fun b =>
    φ.continuous.comp (Wp.smooth.continuous.comp (continuous_id.prodMk continuous_const))
  have hrange : ∀ b : Bool, range (fun z : F => (φ ∘ Wp.map) (z, iccEnd b)) =
      φ '' (C.slimMap ⁻¹' {D₃.arc k (iccEnd b)}) := fun b =>
    wholeSurfaceIntervalProduct_range_end_comp Wp φ b
  have hp : range (φ ∘ Wp.map) = φ '' (C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1)) :=
    wholeSurfaceIntervalProduct_range_comp Wp φ
  refine ArcEnds.exists_of_ends3 (fun b kd fn => (kd = none → ∃ a : DifferentialGeometry.Geometry.Metric.BlockSpace
    (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ,
    ContDiff ℝ ∞ a ∧ ∀ y, fn y = a (C.slimMap (φ.symm y))) ∧
    (kd = none ↔ D₃.arc k (iccEnd b) ∉ C.slimFacePoints)) fun b => ?_
  obtain ⟨kd, fn, near, h1, h2, h3, h4, h5, h6, h7, h8⟩ := C.slim_arcEnd3 hεr φ hW K₃ D₃ hKF hSD
    hdD hfz hfp hz k b (by rw [← hrange b]; exact isPreconnected_range (hcont b))
    (by rw [← hrange b]; exact range_nonempty _)
  exact ⟨kd, fn, near, fun F' hF' => (hrange b).trans (h1 F' hF'), h2, h3, h4,
    fun h => (hrange b).trans (h5 h), fun h => hp ▸ h6 h, h7, h8⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
