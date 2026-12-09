module

public import Mathlib.Topology.Constructions
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.Sets.Opens
public import DifferentialGeometry.Topology.RelativeInterior.RelativeInteriorRemoval

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Topology

def relInterior {X : Type*} [TopologicalSpace X] (A S : Set X) : Set X :=
  Subtype.val '' interior ((Subtype.val : A → X) ⁻¹' S)

theorem relInterior_subset {X : Type*} [TopologicalSpace X] (A S : Set X) :
    relInterior A S ⊆ A ∩ S := by
  rintro _ ⟨x, hx, rfl⟩
  have hxS : x ∈ (Subtype.val : A → X) ⁻¹' S := interior_subset hx
  exact ⟨x.2, hxS⟩

theorem interior_subset_relInterior {X : Type*} [TopologicalSpace X] {A S : Set X}
    (h : S ⊆ A) : interior S ⊆ relInterior A S := by
  intro x hx
  refine ⟨⟨x, h (interior_subset hx)⟩, ?_, rfl⟩
  exact mem_interior.2 ⟨Subtype.val ⁻¹' interior S,
    fun y (hy : (y : X) ∈ interior S) => interior_subset (s := S) hy,
    isOpen_interior.preimage continuous_subtype_val, hx⟩

theorem relInterior_image_diffeomorph {EN HN EN' HN' : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] [NormedAddCommGroup EN'] [NormedSpace ℝ EN']
    [TopologicalSpace HN'] {I : ModelWithCorners ℝ EN HN} {I' : ModelWithCorners ℝ EN' HN'}
    {N N' : Type*} [TopologicalSpace N] [ChartedSpace HN N] [TopologicalSpace N']
    [ChartedSpace HN' N'] (e : Diffeomorph I I' N N' ∞) (A S : Set N) :
    relInterior (e '' A) (e '' S) = e '' relInterior A S := by
  ext y
  change y ∈ Subtype.val '' interior (Subtype.val ⁻¹' (e '' S) : Set (e '' A)) ↔
    y ∈ e '' (Subtype.val '' interior (Subtype.val ⁻¹' S : Set A))
  rw [mem_image_interior_preimage_val_iff]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, O, hO, hxO, hOA⟩
    refine ⟨x, mem_image_interior_preimage_val_iff.mpr ⟨hx, e ⁻¹' O, hO.preimage e.continuous,
      hxO, fun z hz => ?_⟩, rfl⟩
    obtain ⟨z', hz', hzz⟩ := hOA ⟨hz.1, z, hz.2, rfl⟩
    rw [← e.injective hzz]
    exact hz'
  · rintro ⟨x, hx', rfl⟩
    obtain ⟨hx, O, hO, hxO, hOA⟩ := mem_image_interior_preimage_val_iff.mp hx'
    refine ⟨⟨x, hx, rfl⟩, e '' O, e.toHomeomorph.isOpenMap O hO, ⟨x, hxO, rfl⟩, ?_⟩
    rintro _ ⟨⟨z, hzO, rfl⟩, w, hw, hwz⟩
    rw [e.injective hwz] at hw
    exact ⟨z, hOA ⟨hzO, hw⟩, rfl⟩

theorem mem_relInterior_of_isOpen {X : Type*} [TopologicalSpace X] {A S O : Set X}
    (hO : IsOpen O) (hOS : A ∩ O ⊆ S) {x : X} (hxA : x ∈ A) (hxO : x ∈ O) :
    x ∈ relInterior A S := by
  refine ⟨⟨x, hxA⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds]
  exact mem_of_superset ((hO.preimage continuous_subtype_val).mem_nhds hxO)
    (fun y hy => hOS ⟨y.2, hy⟩)

theorem not_mem_relInterior {X : Type*} [TopologicalSpace X] {A S : Set X} {x : X}
    (h : ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ∈ A ∧ y ∉ S) : x ∉ relInterior A S := by
  rintro ⟨x', hx', rfl⟩
  rw [mem_interior_iff_mem_nhds, mem_nhds_subtype] at hx'
  obtain ⟨u, hu, hus⟩ := hx'
  obtain ⟨y, hyu, hyA, hyS⟩ := h u hu
  exact hyS (hus (show (⟨y, hyA⟩ : A) ∈ Subtype.val ⁻¹' u from hyu))

theorem relInterior_empty {X : Type*} [TopologicalSpace X] (A : Set X) :
    relInterior A ∅ = ∅ :=
  eq_empty_of_subset_empty ((relInterior_subset A ∅).trans inter_subset_right)

theorem interior_inter_subset_relInt {X : Type*} [TopologicalSpace X] {A S : Set X} :
    interior S ∩ A ⊆ relInterior A S := by
  rintro x ⟨hxS, hxA⟩
  refine ⟨⟨x, hxA⟩, ?_, rfl⟩
  have hO : IsOpen ((Subtype.val : A → X) ⁻¹' interior S) :=
    isOpen_interior.preimage continuous_subtype_val
  exact interior_maximal (preimage_mono interior_subset) hO hxS

theorem relInterior_subtype_iff {X : Type*} [TopologicalSpace X] {Q : TopologicalSpace.Opens X}
    {M Ed : Set X} {x : Q} :
    (x : X) ∈ relInterior M Ed ↔
      x ∈ relInterior (Subtype.val ⁻¹' M : Set Q) (Subtype.val ⁻¹' Ed : Set Q) := by
  unfold relInterior
  rw [mem_image_interior_preimage_val_iff, mem_image_interior_preimage_val_iff]
  constructor
  · rintro ⟨hM, O, hO, hxO, hOE⟩
    exact ⟨hM, Subtype.val ⁻¹' O, hO.preimage continuous_subtype_val, hxO,
      fun y hy => hOE ⟨hy.1, hy.2⟩⟩
  · rintro ⟨hM, O', hO', hxO', hO'E⟩
    refine ⟨hM, Subtype.val '' O', Q.isOpen.isOpenMap_subtype_val O' hO', ⟨x, hxO', rfl⟩, ?_⟩
    rintro _ ⟨⟨y, hy, rfl⟩, hyM⟩
    exact hO'E ⟨hy, hyM⟩

theorem isClosed_diff_relInt {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A)
    (S : Set X) : IsClosed (A \ relInterior A S) := by
  have heq : A \ relInterior A S = Subtype.val '' (interior ((Subtype.val : A → X) ⁻¹' S))ᶜ := by
    ext x
    constructor
    · rintro ⟨hxA, hx⟩
      exact ⟨⟨x, hxA⟩, fun h => hx ⟨⟨x, hxA⟩, h, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, ?_⟩
      rintro ⟨z, hz, hzy⟩
      have : z = y := Subtype.ext hzy
      exact hy (this ▸ hz)
  rw [heq]
  exact hA.isClosedEmbedding_subtypeVal.isClosedMap _ isOpen_interior.isClosed_compl


theorem relInterior_univ (X : Type*) [TopologicalSpace X] :
    relInterior (univ : Set X) univ = univ := by
  unfold relInterior
  rw [preimage_univ, interior_univ]
  refine eq_univ_of_univ_subset fun x hx => ?_
  exact ⟨⟨x, mem_univ x⟩, mem_univ _, rfl⟩

end DifferentialGeometry.Topology
