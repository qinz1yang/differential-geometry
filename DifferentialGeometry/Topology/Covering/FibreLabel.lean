module

public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Maps.Basic

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology

variable {E B ι : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace ι]

omit [TopologicalSpace B] in
theorem isPreconnected_fibre_of_mem {p : E → B}
    (h : ∀ x : E, IsPreconnected (p ⁻¹' {p x})) (b : B) :
    IsPreconnected (p ⁻¹' {b}) := by
  by_cases hb : ∃ x : E, p x = b
  · obtain ⟨x, rfl⟩ := hb
    exact h x
  · have hpre : p ⁻¹' {b} = ∅ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun hx ↦ (hb ⟨x, hx⟩).elim, fun hx ↦ hx.elim⟩
    rw [hpre]
    exact isPreconnected_empty

omit [TopologicalSpace B] in
theorem eq_of_mem_of_isPreconnected_fibre {p : E → B}
    (hconn : ∀ b, IsPreconnected (p ⁻¹' {b}))
    {O : Set E} (hsat : ∀ x y, p x = p y → x ∈ O → y ∈ O)
    {lab : E → ι} [DiscreteTopology ι] (hlab : ContinuousOn lab O)
    {x y : E} (hx : x ∈ O) (hxy : p x = p y) :
    lab x = lab y := by
  have hsub : p ⁻¹' {p x} ⊆ O := fun z hz ↦ hsat x z hz.symm hx
  exact (hconn (p x)).constant (hlab.mono hsub) rfl
    (show p y = p x from hxy.symm)

theorem isOpen_image_fibre_label {p : E → B} (hop : IsOpenMap p)
    {O : Set E} (hO : IsOpen O) {lab : E → ι} [DiscreteTopology ι]
    (hlab : ContinuousOn lab O) (i : ι) :
    IsOpen (p '' (O ∩ lab ⁻¹' {i})) :=
  hop _ (hlab.isOpen_inter_preimage hO (isOpen_discrete {i}))

omit [TopologicalSpace B] in
theorem disjoint_image_fibre_label {p : E → B}
    (hconn : ∀ b, IsPreconnected (p ⁻¹' {b}))
    {O : Set E} (hsat : ∀ x y, p x = p y → x ∈ O → y ∈ O)
    {lab : E → ι} [DiscreteTopology ι] (hlab : ContinuousOn lab O)
    {i j : ι} (hij : i ≠ j) :
    Disjoint (p '' (O ∩ lab ⁻¹' {i})) (p '' (O ∩ lab ⁻¹' {j})) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, ⟨hxO, hxi⟩, rfl⟩ ⟨y, ⟨-, hyj⟩, hyx⟩
  have h := eq_of_mem_of_isPreconnected_fibre hconn hsat hlab hxO hyx.symm
  rw [mem_preimage, mem_singleton_iff] at hxi hyj
  exact hij (hxi.symm.trans (h.trans hyj))

omit [TopologicalSpace B] in
theorem preimage_image_fibre_label {p : E → B}
    (hconn : ∀ b, IsPreconnected (p ⁻¹' {b}))
    {O : Set E} (hsat : ∀ x y, p x = p y → x ∈ O → y ∈ O)
    {lab : E → ι} [DiscreteTopology ι] (hlab : ContinuousOn lab O) (i : ι) :
    p ⁻¹' (p '' (O ∩ lab ⁻¹' {i})) = O ∩ lab ⁻¹' {i} := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro y ⟨x, ⟨hxO, hxi⟩, hxy⟩
  exact ⟨hsat x y hxy hxO,
    (eq_of_mem_of_isPreconnected_fibre hconn hsat hlab hxO hxy).symm.trans hxi⟩

omit [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace ι] in
theorem iUnion_image_fibre_label {p : E → B} {O : Set E} (lab : E → ι) :
    (⋃ i, p '' (O ∩ lab ⁻¹' {i})) = p '' O := by
  ext b
  simp only [mem_iUnion, mem_image, mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨i, x, ⟨hx, -⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨lab x, x, ⟨hx, rfl⟩, rfl⟩

theorem isClopen_image_fibre_label {p : E → B} (hop : IsOpenMap p)
    (hconn : ∀ b, IsPreconnected (p ⁻¹' {b}))
    {O : Set E} (hO : IsOpen O)
    (hsat : ∀ x y, p x = p y → x ∈ O → y ∈ O)
    {lab : E → ι} [DiscreteTopology ι] (hlab : ContinuousOn lab O) (i : ι) :
    IsClopen ((Subtype.val : p '' O → B) ⁻¹' (p '' (O ∩ lab ⁻¹' {i}))) := by
  have hopen : ∀ j, IsOpen ((Subtype.val : p '' O → B) ⁻¹'
      (p '' (O ∩ lab ⁻¹' {j}))) := fun j =>
    (isOpen_image_fibre_label hop hO hlab j).preimage continuous_subtype_val
  refine ⟨?_, hopen i⟩
  have hcompl : ((Subtype.val : p '' O → B) ⁻¹' (p '' (O ∩ lab ⁻¹' {i})))ᶜ =
      ⋃ (j : ι) (_ : j ≠ i), (Subtype.val : p '' O → B) ⁻¹'
        (p '' (O ∩ lab ⁻¹' {j})) := by
    ext ⟨b, hb⟩
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, exists_prop]
    constructor
    · intro hni
      rw [← iUnion_image_fibre_label (p := p) (O := O) (lab := lab)] at hb
      obtain ⟨j, hj⟩ := mem_iUnion.mp hb
      exact ⟨j, fun hji => hni (hji ▸ hj), hj⟩
    · rintro ⟨j, hji, hj⟩ hi
      exact Set.disjoint_left.mp
        (disjoint_image_fibre_label hconn hsat hlab hji) hj hi
  rw [← isOpen_compl_iff, hcompl]
  exact isOpen_iUnion fun j => isOpen_iUnion fun _ => hopen j

end DifferentialGeometry.Topology
