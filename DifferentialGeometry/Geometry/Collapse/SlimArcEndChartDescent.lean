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

private theorem restrict_tube_to_piece
    {A B ι : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} {pieces : ι → Set B} {carrier : Set B} {j : ι}
    {y : B} {U : Set A} {h : A → ℝ}
    (hf : Continuous f) (hcarrier : carrier = ⋃ i, pieces i) (hUo : IsOpen U)
    (hRc : IsClosed (⋃ i ∈ ({j}ᶜ : Set ι), pieces i))
    (hyj : y ∈ pieces j) (hdisj : ∀ i, i ≠ j → Disjoint (pieces j) (pieces i))
    (hfU : f ⁻¹' {y} ⊆ U)
    (hlev : {x | x ∈ U ∧ h x = 0} = f ⁻¹' {y})
    (hside : U ∩ f ⁻¹' carrier = {x | x ∈ U ∧ h x ≤ 0}) :
    IsOpen (U ∩ f ⁻¹' (⋃ i ∈ ({j}ᶜ : Set ι), pieces i)ᶜ) ∧
      ({x | x ∈ (U ∩ f ⁻¹' (⋃ i ∈ ({j}ᶜ : Set ι), pieces i)ᶜ) ∧ h x = 0} =
        f ⁻¹' {y}) ∧
      (f ⁻¹' pieces j ∩ (U ∩ f ⁻¹' (⋃ i ∈ ({j}ᶜ : Set ι), pieces i)ᶜ) =
        {x | x ∈ (U ∩ f ⁻¹' (⋃ i ∈ ({j}ᶜ : Set ι), pieces i)ᶜ) ∧ h x ≤ 0}) := by
  have hyR : y ∉ ⋃ i ∈ ({j}ᶜ : Set ι), pieces i := by
    intro hyR
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hyR
    exact Set.disjoint_left.mp (hdisj i hi) hyj hyi
  have hU'o : IsOpen (U ∩ f ⁻¹' (⋃ i ∈ ({j}ᶜ : Set ι), pieces i)ᶜ) :=
    hUo.inter (hRc.isOpen_compl.preimage hf)
  have hfU' : f ⁻¹' {y} ⊆ U ∩ f ⁻¹' (⋃ i ∈ ({j}ᶜ : Set ι), pieces i)ᶜ := fun x hx =>
    ⟨hfU hx, by
      have hxy : f x = y := hx
      exact fun hxR => hyR (hxy ▸ hxR)⟩
  have hlev' : {x | x ∈ (U ∩ f ⁻¹' (⋃ i ∈ ({j}ᶜ : Set ι), pieces i)ᶜ) ∧ h x = 0} =
      f ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨hxU', hx0⟩
      exact hlev ▸ (show x ∈ {x | x ∈ U ∧ h x = 0} from ⟨hxU'.1, hx0⟩)
    · intro hx
      have hx' : x ∈ {x | x ∈ U ∧ h x = 0} := hlev ▸ hx
      exact ⟨hfU' hx, hx'.2⟩
  have hside' : f ⁻¹' pieces j ∩ (U ∩ f ⁻¹' (⋃ i ∈ ({j}ᶜ : Set ι), pieces i)ᶜ) =
      {x | x ∈ (U ∩ f ⁻¹' (⋃ i ∈ ({j}ᶜ : Set ι), pieces i)ᶜ) ∧ h x ≤ 0} := by
    ext x
    constructor
    · rintro ⟨hxA, hxU'⟩
      have hxD : f x ∈ carrier := hcarrier.symm ▸ mem_iUnion.mpr ⟨j, hxA⟩
      have hmem : x ∈ {x | x ∈ U ∧ h x ≤ 0} :=
        hside ▸ (show x ∈ U ∩ f ⁻¹' carrier from ⟨hxU'.1, hxD⟩)
      exact ⟨hxU', hmem.2⟩
    · rintro ⟨hxU', hx0⟩
      have hmem : x ∈ {x | x ∈ U ∧ h x ≤ 0} := ⟨hxU'.1, hx0⟩
      have hxD : f x ∈ carrier := (hside.symm ▸ hmem).2
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcarrier ▸ hxD)
      by_cases hij : i = j
      · subst i
        exact ⟨hi, hxU'⟩
      · exact absurd (mem_biUnion (show i ∈ ({j}ᶜ : Set _) from hij) hi) hxU'.2
  exact ⟨hU'o, hlev', hside'⟩

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem slim_arcEnd2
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
        ContDiff ℝ ∞ a ∧ ∀ y, fn y = a (C.slimMap (φ.symm y))) := by
  have hyk : D₃.arc k (iccEnd b) = D₃.arc k 0 ∨ D₃.arc k (iccEnd b) = D₃.arc k 1 := by
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hyS : D₃.arc k (iccEnd b) ∈ ({D₃.arc k 0, D₃.arc k 1} :
      Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) := hyk
  rcases C.slim_arc_end_kinds K₃ D₃ hKF hSD hdD hfz hfp k hyS with
    ⟨hyF, -, -⟩ | ⟨-, hyC, -, -⟩
  · obtain ⟨F, hF⟩ := hz _ hyF hconn hne
    exact ⟨some F, fun _ => 0, ⊥, fun F' hF' => (Option.some.inj hF') ▸ hF,
      fun h => absurd h (Option.some_ne_none _), fun h => absurd h (Option.some_ne_none _),
      fun h => absurd h (Option.some_ne_none _), fun h => absurd h (Option.some_ne_none _),
      fun h => absurd h (Option.some_ne_none _), fun h => absurd h (Option.some_ne_none _)⟩
  · obtain ⟨U, h, a, hUo, hfU, -, hh, hsurj, hlev, hside, ha, hha⟩ :=
      C.slim_free_end_tube_descent hεr D₃ ⟨k, hyk⟩ hyC
    obtain ⟨hU'o, hlev', hside'⟩ := restrict_tube_to_piece
      (f := C.slimMap) (pieces := D₃.piece74) (j := Sum.inl k)
      (y := D₃.arc k (iccEnd b)) C.continuous_slimMap
      D₃.carrier_eq_iUnion_piece74 hUo (D₃.isClosed_others74 (Sum.inl k))
      (show D₃.arc k (iccEnd b) ∈ D₃.piece74 (Sum.inl k) from
        ⟨iccEnd b, (iccEnd b).2, rfl⟩)
      (fun i hi => D₃.disjoint_piece74 (Ne.symm hi)) hfU hlev hside
    obtain ⟨near, h1, h2, h3, h4, h5⟩ := exists_freeEnd2 φ hW hU'o
      (hh.mono inter_subset_left) (fun x hx => hsurj x hx.1) hlev' hside'
    exact ⟨none, h ∘ φ.symm, near, fun F hF => absurd hF.symm (Option.some_ne_none F),
      fun _ => h1, fun _ => h2, fun _ => h3, fun _ => h4, fun _ => h5,
      fun _ => ⟨a, ha, fun y => hha _⟩⟩

theorem slim_arcEnds_of_product2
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
      ∀ b, ends.kind b = none →
        ∃ a : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ,
          ContDiff ℝ ∞ a ∧ ∀ y, ends.fn b y = a (C.slimMap (φ.symm y)) := by
  have hcont : ∀ b : Bool, Continuous fun z : F => (φ ∘ Wp.map) (z, iccEnd b) := fun b =>
    φ.continuous.comp (Wp.smooth.continuous.comp (continuous_id.prodMk continuous_const))
  have hrange : ∀ b : Bool, range (fun z : F => (φ ∘ Wp.map) (z, iccEnd b)) =
      φ '' (C.slimMap ⁻¹' {D₃.arc k (iccEnd b)}) := fun b =>
    wholeSurfaceIntervalProduct_range_end_comp Wp φ b
  have hp : range (φ ∘ Wp.map) = φ '' (C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1)) :=
    wholeSurfaceIntervalProduct_range_comp Wp φ
  refine ArcEnds.exists_of_ends2 (fun _ fn => ∃ a : DifferentialGeometry.Geometry.Metric.BlockSpace
    (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ,
    ContDiff ℝ ∞ a ∧ ∀ y, fn y = a (C.slimMap (φ.symm y))) fun b => ?_
  obtain ⟨kd, fn, near, h1, h2, h3, h4, h5, h6, h7⟩ := C.slim_arcEnd2 hεr φ hW K₃ D₃ hKF hSD
    hdD hfz hfp hz k b ((hrange b) ▸ isPreconnected_range (hcont b))
    ((hrange b) ▸ range_nonempty _)
  exact ⟨kd, fn, near, fun F' hF' => (hrange b).trans (h1 F' hF'), h2, h3, h4,
    fun h => (hrange b).trans (h5 h), fun h => hp ▸ h6 h, h7⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
