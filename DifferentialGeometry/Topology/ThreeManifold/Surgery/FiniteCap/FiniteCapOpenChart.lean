module

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapNeighborhood
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapSeparation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Geometry.Neck
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
section
abbrev FiniteCap.FiniteCapOpenChart.FiniteCapChart.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCap.FiniteCapOpenChart.FiniteCapChart.S2 := Metric.sphere (0 : FiniteCapChart.E3) 1
abbrev FiniteCap.FiniteCapOpenChart.FiniteCapChart.Cap (L : ℝ) := {x : FiniteCapChart.E3 // ‖x‖ ≤ L}
abbrev FiniteCap.FiniteCapOpenChart.FiniteCapChart.Collar (δ : ℝ) := FiniteCapChart.S2 × Ico (0 : ℝ) (cuttingCollarWidth δ)
abbrev FiniteCap.FiniteCapOpenChart.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCap.FiniteCapOpenChart.S2 := Metric.sphere (0 : FiniteCapOpenChart.E3) 1
abbrev FiniteCap.FiniteCapOpenChart.Cap (L : ℝ) := {x : FiniteCapOpenChart.E3 // ‖x‖ ≤ L}
abbrev FiniteCap.FiniteCapOpenChart.Collar (δ : ℝ) := FiniteCapOpenChart.S2 × Ico (0 : ℝ) (cuttingCollarWidth δ)
variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M]
variable {precision : ι → ℝ} {L : ℝ}
variable (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j)))) (b : ι × Bool)
local notation "Q" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "N" => finiteCapNeighborhood hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj b
local notation "core" => finiteCoreInclusion hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "cap" => finiteCapInclusion hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
local notation "collar" => cuttingCollarMap hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj b

def localCap (x : FiniteCap.FiniteCapOpenChart.FiniteCapChart.Cap L) : N := ⟨cap ⟨b, x⟩, Or.inl ⟨x, rfl⟩⟩
def localLower (q : FiniteCap.FiniteCapOpenChart.FiniteCapChart.Collar (precision b.1)) : N := ⟨core (collar q), Or.inr ⟨q, rfl⟩⟩
def lowerRegion : Set N := Subtype.val ⁻¹' range core
def localLowerIntoRegion (q : FiniteCap.FiniteCapOpenChart.FiniteCapChart.Collar (precision b.1)) : lowerRegion hL hδ f hf hdisj b :=
  ⟨localLower hL hδ f hf hdisj b q, ⟨collar q, rfl⟩⟩

theorem lowerRegion_closed : IsClosed (lowerRegion hL hδ f hf hdisj b) :=
  (isClosedEmbedding_finiteCoreInclusion hL hδ f hf hdisj).isClosed_range.preimage continuous_subtype_val

theorem localLowerIntoRegion_embedding :
    _root_.Topology.IsEmbedding (localLowerIntoRegion hL hδ f hf hdisj b) := by
  have he : _root_.Topology.IsEmbedding (fun q : FiniteCap.FiniteCapOpenChart.FiniteCapChart.Collar (precision b.1) => core (collar q)) :=
    (isClosedEmbedding_finiteCoreInclusion hL hδ f hf hdisj).isEmbedding.comp
      (isOpenEmbedding_cuttingCollarMap hδ f hf hdisj b).isEmbedding
  have hn : _root_.Topology.IsEmbedding (localLower hL hδ f hf hdisj b) :=
    he.codRestrict N (fun q => Or.inr ⟨q, rfl⟩)
  exact hn.codRestrict (lowerRegion hL hδ f hf hdisj b) (fun q => ⟨collar q, rfl⟩)

omit [Finite ι] [T2Space M] in
theorem localLowerIntoRegion_surjective :
    Surjective (localLowerIntoRegion hL hδ f hf hdisj b) := by
  intro p
  obtain ⟨x, hx⟩ := p.property
  have hn : x ∈ core ⁻¹' N := by
    change core x ∈ N
    rw [hx]
    exact p.val.property
  rw [finiteCapNeighborhood_core_preimage] at hn
  obtain ⟨q, hq⟩ := hn
  refine ⟨q, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change core (collar q) = p.val.val
  rw [hq, hx]

def localLowerHomeomorph : FiniteCap.FiniteCapOpenChart.FiniteCapChart.Collar (precision b.1) ≃ₜ lowerRegion hL hδ f hf hdisj b :=
  (localLowerIntoRegion_embedding hL hδ f hf hdisj b).toHomeomorphOfSurjective
    (localLowerIntoRegion_surjective hL hδ f hf hdisj b)

theorem localCap_continuous : Continuous (localCap hL hδ f hf hdisj b) :=
  ((isClosedEmbedding_finiteCapInclusion hL hδ f hf hdisj).continuous.comp continuous_sigmaMk).subtype_mk _

omit [Finite ι] [T2Space M] in
theorem localCap_injective : Injective (localCap hL hδ f hf hdisj b) := by
  intro x y he
  exact eq_of_heq (Sigma.mk.inj (injective_finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj
    (congrArg Subtype.val he))).2

omit [Finite ι] [T2Space M] in
theorem localCap_boundary (x : FiniteCap.FiniteCapOpenChart.FiniteCapChart.Cap L)
    (hx : localCap hL hδ f hf hdisj b x ∈ lowerRegion hL hδ f hf hdisj b) :
    x ∈ range (radialCapBoundary hL) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨a, ha, _⟩ := (adjunctionCell_eq_lower_iff _ _
    (injective_indexedCapBoundary hL) ⟨b, x⟩ p).mp hp.symm
  have hb : a.1 = b := congrArg Sigma.fst ha
  refine ⟨a.2, ?_⟩
  have he : (⟨b, radialCapBoundary hL a.2⟩ : IndexedCaps ι L) = ⟨b, x⟩ := by
    simpa only [indexedCapBoundary, hb] using ha
  exact eq_of_heq (Sigma.mk.inj he).2

theorem localBoundary_coherence (y : FiniteCap.FiniteCapOpenChart.FiniteCapChart.S2) :
    ((localLowerHomeomorph hL hδ f hf hdisj b
      (retainedBoundary (cuttingCollarWidth_pos (hδ b.1)) y)).val : N) =
      localCap hL hδ f hf hdisj b (radialCapBoundary hL y) := by
  apply Subtype.ext
  change core (collar (y, ⟨0, ⟨le_rfl, cuttingCollarWidth_pos (hδ b.1)⟩⟩)) = cap (indexedCapBoundary hL ⟨b, y⟩)
  rw [cuttingCollarMap_zero, finiteCapQuotient_coherence]

omit [Finite ι] [T2Space M] in
theorem lowerRegion_union_cap :
    lowerRegion hL hδ f hf hdisj b ∪ range (localCap hL hδ f hf hdisj b) = univ := by
  apply eq_univ_of_forall
  intro p
  rcases p.property with ⟨x, hx⟩ | ⟨q, hq⟩
  · exact Or.inr ⟨x, Subtype.ext hx⟩
  · exact Or.inl ⟨collar q, hq⟩

def localRadialQuotientHomeomorph :
    AdjunctionSpace (radialCapBoundary hL)
      (retainedBoundary (cuttingCollarWidth_pos (hδ b.1))) ≃ₜ N := by
  let : T2Space Q := finiteCapQuotient_t2Space hL hδ f hf hdisj
  let : CompactSpace (FiniteCap.FiniteCapOpenChart.FiniteCapChart.Cap L) := isCompact_iff_compactSpace.mp
    (show IsCompact {x : FiniteCap.FiniteCapOpenChart.FiniteCapChart.E3 | ‖x‖ ≤ L} by
      simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : FiniteCap.FiniteCapOpenChart.FiniteCapChart.E3) L)
  let H := localLowerHomeomorph hL hδ f hf hdisj b
  let i := radialCapBoundary hL
  let φ := retainedBoundary (cuttingCollarWidth_pos (hδ b.1))
  let U := adjunctionHomeomorphUnionImage i (H ∘ φ) (localCap hL hδ f hf hdisj b)
    (localBoundary_coherence hL hδ f hf hdisj b)
    (localCap_injective hL hδ f hf hdisj b) (localCap_continuous hL hδ f hf hdisj b)
    (localCap_boundary hL hδ f hf hdisj b) (lowerRegion_closed hL hδ f hf hdisj b)
  exact ((adjunctionHomeoOfLowerEquiv i φ H).symm.trans U).trans
    ((Homeomorph.setCongr (lowerRegion_union_cap hL hδ f hf hdisj b)).trans (Homeomorph.Set.univ N))

private theorem localRadialQuotientHomeomorph_cap (x : FiniteCap.FiniteCapOpenChart.FiniteCapChart.Cap L) :
    localRadialQuotientHomeomorph hL hδ f hf hdisj b
      (adjunctionCell (radialCapBoundary hL) (retainedBoundary (cuttingCollarWidth_pos (hδ b.1))) x) =
        localCap hL hδ f hf hdisj b x := rfl

private theorem localRadialQuotientHomeomorph_collar (q : FiniteCap.FiniteCapOpenChart.FiniteCapChart.Collar (precision b.1)) :
    localRadialQuotientHomeomorph hL hδ f hf hdisj b
      (adjunctionLower (i := radialCapBoundary hL) (retainedBoundary (cuttingCollarWidth_pos (hδ b.1))) q) =
        localLower hL hδ f hf hdisj b q := rfl

def finiteCapNeighborhoodHomeomorph : N ≃ₜ {x : FiniteCap.FiniteCapOpenChart.FiniteCapChart.E3 // ‖x‖ < L + cuttingCollarWidth (precision b.1)} :=
  (localRadialQuotientHomeomorph hL hδ f hf hdisj b).symm.trans
    (radialCapAttachmentHomeomorph hL (cuttingCollarWidth_pos (hδ b.1)))

theorem finiteCapNeighborhoodHomeomorph_cap (x : FiniteCap.FiniteCapOpenChart.FiniteCapChart.Cap L) :
    (finiteCapNeighborhoodHomeomorph hL hδ f hf hdisj b
      ⟨cap ⟨b, x⟩, Or.inl ⟨x, rfl⟩⟩).val = x.val := by
  change (finiteCapNeighborhoodHomeomorph hL hδ f hf hdisj b
    (localCap hL hδ f hf hdisj b x)).val = x.val
  rw [← localRadialQuotientHomeomorph_cap hL hδ f hf hdisj b x]
  change (radialCapAttachmentHomeomorph hL (cuttingCollarWidth_pos (hδ b.1))
    ((localRadialQuotientHomeomorph hL hδ f hf hdisj b).symm
      (localRadialQuotientHomeomorph hL hδ f hf hdisj b
        (adjunctionCell (radialCapBoundary hL) (retainedBoundary (cuttingCollarWidth_pos (hδ b.1))) x)))).val = x.val
  rw [Homeomorph.symm_apply_apply, radialCapAttachmentHomeomorph_cap]

theorem finiteCapNeighborhoodHomeomorph_collar (q : FiniteCap.FiniteCapOpenChart.FiniteCapChart.Collar (precision b.1)) :
    (finiteCapNeighborhoodHomeomorph hL hδ f hf hdisj b
      ⟨core (collar q), Or.inr ⟨q, rfl⟩⟩).val = (L + q.2.val) • q.1.val := by
  change (finiteCapNeighborhoodHomeomorph hL hδ f hf hdisj b
    (localLower hL hδ f hf hdisj b q)).val = _
  rw [← localRadialQuotientHomeomorph_collar hL hδ f hf hdisj b q]
  change (radialCapAttachmentHomeomorph hL (cuttingCollarWidth_pos (hδ b.1))
    ((localRadialQuotientHomeomorph hL hδ f hf hdisj b).symm
      (localRadialQuotientHomeomorph hL hδ f hf hdisj b
        (adjunctionLower (i := radialCapBoundary hL) (retainedBoundary (cuttingCollarWidth_pos (hδ b.1))) q)))).val = _
  rw [Homeomorph.symm_apply_apply, radialCapAttachmentHomeomorph_retained]

def radialCoordinate (p : N) : FiniteCap.FiniteCapOpenChart.E3 := (finiteCapNeighborhoodHomeomorph hL hδ f hf hdisj b p).val
theorem radialCoordinate_openEmbedding : _root_.Topology.IsOpenEmbedding
    (radialCoordinate hL hδ f hf hdisj b) := by
  have ho : IsOpen {x : FiniteCap.FiniteCapOpenChart.E3 | ‖x‖ < L + cuttingCollarWidth (precision b.1)} :=
    isOpen_lt continuous_norm continuous_const
  exact ho.isOpenEmbedding_subtypeVal.comp
    (finiteCapNeighborhoodHomeomorph hL hδ f hf hdisj b).isOpenEmbedding
omit [Finite ι] [T2Space M] in
theorem neighborhood_nonempty : Nonempty N :=
  ⟨⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, ⟨0, by simp [hL.le]⟩⟩,
    Or.inl ⟨⟨0, by simp [hL.le]⟩, rfl⟩⟩⟩

def finiteCapOpenChart : OpenPartialHomeomorph Q FiniteCap.FiniteCapOpenChart.E3 := by
  let : Nonempty N := neighborhood_nonempty hL hδ f hf hdisj b
  let e := (radialCoordinate_openEmbedding hL hδ f hf hdisj b).toOpenPartialHomeomorph
    (radialCoordinate hL hδ f hf hdisj b)
  exact e.lift_openEmbedding (isOpen_finiteCapNeighborhood hL hδ f hf hdisj b).isOpenEmbedding_subtypeVal

theorem finiteCapOpenChart_source : (finiteCapOpenChart hL hδ f hf hdisj b).source = N := by
  simp only [finiteCapOpenChart, OpenPartialHomeomorph.lift_openEmbedding_source,
    _root_.Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source, image_univ, Subtype.range_coe]

theorem finiteCapOpenChart_target : (finiteCapOpenChart hL hδ f hf hdisj b).target =
    {x : FiniteCap.FiniteCapOpenChart.E3 | ‖x‖ < L + cuttingCollarWidth (precision b.1)} := by
  simp only [finiteCapOpenChart, OpenPartialHomeomorph.lift_openEmbedding_target,
    _root_.Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
  change range (Subtype.val ∘ finiteCapNeighborhoodHomeomorph hL hδ f hf hdisj b) = _
  rw [range_comp, (finiteCapNeighborhoodHomeomorph hL hδ f hf hdisj b).surjective.range_eq,
    image_univ]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem finiteCapOpenChart_apply (p : N) :
    finiteCapOpenChart hL hδ f hf hdisj b p.val =
      (finiteCapNeighborhoodHomeomorph hL hδ f hf hdisj b p).val := by
  simp only [finiteCapOpenChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
    _root_.Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply, radialCoordinate]

theorem finiteCapOpenChart_cap (x : FiniteCap.FiniteCapOpenChart.Cap L) :
    finiteCapOpenChart hL hδ f hf hdisj b
      (finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩) = x.val := by
  have he := finiteCapOpenChart_apply hL hδ f hf hdisj b
    ⟨finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩, Or.inl ⟨x, rfl⟩⟩
  exact he.trans (finiteCapNeighborhoodHomeomorph_cap hL hδ f hf hdisj b x)

theorem finiteCapOpenChart_collar (q : FiniteCap.FiniteCapOpenChart.Collar (precision b.1)) :
    finiteCapOpenChart hL hδ f hf hdisj b
      (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
        (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q)) = (L + q.2.val) • q.1.val := by
  have he := finiteCapOpenChart_apply hL hδ f hf hdisj b
    ⟨finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
      (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q), Or.inr ⟨q, rfl⟩⟩
  exact he.trans (finiteCapNeighborhoodHomeomorph_collar hL hδ f hf hdisj b q)

theorem finiteCapOpenChart_symm_cap (x : FiniteCap.FiniteCapOpenChart.Cap L) :
    (finiteCapOpenChart hL hδ f hf hdisj b).symm x.val =
      finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩ := by
  have hs : finiteCapInclusion hL hδ f (fun i => (hf i).injective) hdisj ⟨b, x⟩ ∈
      (finiteCapOpenChart hL hδ f hf hdisj b).source := by
    rw [finiteCapOpenChart_source]
    exact Or.inl ⟨x, rfl⟩
  have hi := (finiteCapOpenChart hL hδ f hf hdisj b).left_inv hs
  rw [finiteCapOpenChart_cap] at hi
  exact hi

theorem finiteCapOpenChart_symm_collar (q : FiniteCap.FiniteCapOpenChart.Collar (precision b.1)) :
    (finiteCapOpenChart hL hδ f hf hdisj b).symm ((L + q.2.val) • q.1.val) =
      finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
        (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q) := by
  have hs : finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
      (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q) ∈
      (finiteCapOpenChart hL hδ f hf hdisj b).source := by
    rw [finiteCapOpenChart_source]
    exact Or.inr ⟨q, rfl⟩
  have hi := (finiteCapOpenChart hL hδ f hf hdisj b).left_inv hs
  rw [finiteCapOpenChart_collar] at hi
  exact hi

theorem pairwise_disjoint_finiteCapOpenChart_sources :
    Pairwise (fun b c : ι × Bool => Disjoint
      (finiteCapOpenChart hL hδ f hf hdisj b).source (finiteCapOpenChart hL hδ f hf hdisj c).source) := by
  simp_rw [finiteCapOpenChart_source]
  exact pairwise_disjoint_finiteCapNeighborhoods hL hδ f (fun i => (hf i).injective) hdisj

theorem finiteCapOpenChart_source_cover :
    finiteCoreInterior hL hδ f (fun i => (hf i).injective) hdisj ∪
      (⋃ b : ι × Bool, (finiteCapOpenChart hL hδ f hf hdisj b).source) = univ := by
  simp_rw [finiteCapOpenChart_source]
  exact finiteCapNeighborhood_cover hL hδ f hf hdisj
end
end DifferentialGeometry.Topology.ThreeManifold.Surgery
