/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuan Liao
-/
module

public import DifferentialGeometry.Topology.Attachment.Union
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodCellBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodCellFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodRetraction
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodTriangle

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem exists_derivedNeighborhoodCell_attachment
    {n : ℕ} (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hsL : s ∉ L.faces)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces)
    {P : Set F} (A : Set P) {g : F → E}
    (hg : IsPLHomeomorphOn g P (derivedNeighborhoodCell K s).space)
    (htrace : (fun z : P => g z.val) '' A =
      (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhood K L).space) :
    ∃ φ : A → (derivedNeighborhood K L).space, IsClosedEmbedding φ ∧
      (∀ z, (φ z : E) = g z.val.val) ∧
      (∀ z, (φ z : E) ∈ (boundaryComplex (n + 2) (derivedNeighborhood K L)).space) ∧
      ∃ e : AdjunctionSpace (Subtype.val : A → P) φ ≃ₜ
          (derivedNeighborhood K (subcomplexGeneratedBy K (insert s L.faces))).space,
        (∀ x, (e (adjunctionLower φ x) : E) = x) ∧
        ∀ z, (e (adjunctionCell Subtype.val φ z) : E) = g z.val := by
  classical
  let C := derivedNeighborhoodCell K s
  let N := derivedNeighborhood K L
  let _ : Finite N.faces := (derivedNeighborhood_faces_finite K L).to_subtype
  have hP : IsPLBall (n + 2) P :=
    (hK.isPLBall_derivedNeighborhoodCell hs).of_isPLHomeomorphOn hg.symm
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hP.isPolyhedron.isCompact
  let c : P → E := fun z => g z.val
  have hc : Continuous c :=
    continuousOn_iff_continuous_domRestrict.mp hg.isPiecewiseAffineOn.continuousOn
  have hci : Function.Injective c := fun x y h =>
    Subtype.ext (hg.bijOn.injOn x.property y.property h)
  have hpre (z : P) : c z ∈ N.space ↔ z ∈ A := by
    constructor
    · intro hz
      have hx : c z ∈ c '' A :=
        htrace.symm ▸ ⟨hg.bijOn.mapsTo z.property, hz⟩
      obtain ⟨w, hw, hwz⟩ := hx
      exact hci hwz ▸ hw
    · intro hz
      exact (htrace ▸ (mem_image_of_mem c hz)).2
  have hclosed : IsClosed N.space := (isPolyhedron_space N).isClosed
  have hA : IsClosed A := by
    have heq : A = c ⁻¹' N.space := Set.ext fun z => (hpre z).symm
    rw [heq]
    exact hclosed.preimage hc
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  let φ : A → N.space := fun z => ⟨c z.val, (hpre z.val).mpr z.property⟩
  have hφcont : Continuous φ := (hc.comp continuous_subtype_val).subtype_mk _
  have hφinj : Function.Injective φ := fun x y h =>
    Subtype.ext (hci (congrArg Subtype.val h))
  have hboundary (z : P) (hz : c z ∈ N.space) : z ∈ range (Subtype.val : A → P) :=
    ⟨⟨z, (hpre z).mp hz⟩, rfl⟩
  let e := adjunctionHomeomorphUnionImage (Subtype.val : A → P) φ c
    (fun _ => rfl) hci hc hboundary hclosed
  have hrange : range c = C.space := by
    apply Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      exact hg.bijOn.mapsTo z.property
    · intro x hx
      obtain ⟨z, hz, hzx⟩ := hg.bijOn.surjOn hx
      exact ⟨⟨z, hz⟩, hzx⟩
  have hnext := derivedNeighborhood_space_of_insert_face K L hLK hs hproper
  have htarget : N.space ∪ range c =
      (derivedNeighborhood K (subcomplexGeneratedBy K (insert s L.faces))).space := by
    rw [hrange, hnext]
    exact union_comm _ _
  refine ⟨φ, hφcont.isClosedEmbedding hφinj, fun _ => rfl, ?_,
    e.trans (Homeomorph.setCongr htarget), ?_, ?_⟩
  · intro z
    apply derivedNeighborhoodCell_inter_subset_boundary_derivedNeighborhood K L hK hLK hs hsL
    exact ⟨hg.bijOn.mapsTo z.val.property, (φ z).property⟩
  · intro x
    exact congrArg Subtype.val
      (adjunctionHomeomorphUnionImage_lower _ φ c (fun _ => rfl) hci hc hboundary hclosed x)
  · intro z
    rfl

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_derivedNeighborhood_triangle_attachment
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : ∀ t ∈ L.faces, t.card ≤ 3) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = 3) (hsL : s ∉ L.faces)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces) :
    let D := Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1
    let A : Set D := {z | z.val.1 ∈ stdSimplexBoundary 2}
    let N := derivedNeighborhood K L
    IsCombinatorialManifoldWithBoundary 3 N ∧
      ∃ g : (Fin 3 → ℝ) × ℝ → E,
        IsPLHomeomorphOn g D (derivedNeighborhoodCell K s).space ∧
        IsPLHomeomorphOn g (stdSimplexBoundary 2 ×ˢ Icc 0 1)
          ((derivedNeighborhoodCell K s).space ∩ N.space) ∧
        ∃ φ : A → N.space, IsClosedEmbedding φ ∧
          (∀ z, (φ z : E) = g z.val.val) ∧
          (∀ z, (φ z : E) ∈ (boundaryComplex 3 N).space) ∧
          ∃ e : AdjunctionSpace (Subtype.val : A → D) φ ≃ₜ
              (derivedNeighborhood K (subcomplexGeneratedBy K (insert s L.faces))).space,
            (∀ x, (e (adjunctionLower φ x) : E) = x) ∧
            ∀ z, (e (adjunctionCell Subtype.val φ z) : E) = g z.val := by
  classical
  dsimp only
  let D := Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1
  let A : Set D := {z | z.val.1 ∈ stdSimplexBoundary 2}
  obtain ⟨g, hg, hgs⟩ := exists_isPLHomeomorphOn_derivedNeighborhoodCell_triangle
    K L hK hLK hL hs hcard hsL hproper
  have hset : (fun z : D => g z.val) '' A = g '' (stdSimplexBoundary 2 ×ˢ Icc 0 1) := by
    refine Subset.antisymm (fun _ hx => ?_) (fun _ hx => ?_)
    · obtain ⟨z, hz, hzx⟩ := hx
      exact ⟨z.val, ⟨hz, z.property.2⟩, hzx⟩
    · obtain ⟨z, hz, hzx⟩ := hx
      exact ⟨⟨z, ⟨hz.1.1, hz.2⟩⟩, hz.1, hzx⟩
  have htrace := hset.trans hgs.image_eq
  exact ⟨hK.isCombinatorialManifoldWithBoundary.derivedNeighborhood L, g, hg, hgs,
    exists_derivedNeighborhoodCell_attachment K L hK.isCombinatorialManifoldWithBoundary
      hLK hs hsL hproper A hg htrace⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_derivedNeighborhood_maximal_attachment
    {n : ℕ} (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold (n + 2) K) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hmax : ∀ t ∈ K.faces, s ⊆ t → s = t)
    (hsL : s ∉ L.faces)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces) :
    let D := Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 3))
    let A : Set D := {z | z.val ∈ stdSimplexBoundary (n + 2)}
    let N := derivedNeighborhood K L
    IsCombinatorialManifoldWithBoundary (n + 2) N ∧
      ∃ g : (Fin (n + 3) → ℝ) → E,
        IsPLHomeomorphOn g D (derivedNeighborhoodCell K s).space ∧
        IsPLHomeomorphOn g (stdSimplexBoundary (n + 2))
          ((derivedNeighborhoodCell K s).space ∩ N.space) ∧
        ∃ φ : A → N.space, IsClosedEmbedding φ ∧
          (∀ z, (φ z : E) = g z.val.val) ∧
          (∀ z, (φ z : E) ∈ (boundaryComplex (n + 2) N).space) ∧
          ∃ e : AdjunctionSpace (Subtype.val : A → D) φ ≃ₜ
              (derivedNeighborhood K (subcomplexGeneratedBy K (insert s L.faces))).space,
            (∀ x, (e (adjunctionLower φ x) : E) = x) ∧
            ∀ z, (e (adjunctionCell Subtype.val φ z) : E) = g z.val := by
  dsimp only
  let D := Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 3))
  let A : Set D := {z | z.val ∈ stdSimplexBoundary (n + 2)}
  obtain ⟨g, hg, hgs⟩ := exists_isPLHomeomorphOn_derivedNeighborhoodCell_maximal
    K L hK hLK hs hmax hsL hproper
  have hset : (fun z : D => g z.val) '' A = g '' stdSimplexBoundary (n + 2) := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z.val, hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz.1⟩, hz, rfl⟩
  have htrace := hset.trans hgs.image_eq
  exact ⟨hK.isCombinatorialManifoldWithBoundary.derivedNeighborhood L, g, hg, hgs,
    exists_derivedNeighborhoodCell_attachment K L hK.isCombinatorialManifoldWithBoundary
      hLK hs hsL hproper A hg htrace⟩

open Classical in
theorem exists_derivedNeighborhood_tetrahedron_attachment
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 3 K) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 4) (hsL : s ∉ L.faces)
    (hproper : ∀ t : Finset E, t.Nonempty → t ⊂ s → t ∈ L.faces) :
    let D := Convexity.StdSimplex.coordinateSet ℝ (Fin 4)
    let A : Set D := {z | z.val ∈ stdSimplexBoundary 3}
    let N := derivedNeighborhood K L
    IsCombinatorialManifoldWithBoundary 3 N ∧
      ∃ g : (Fin 4 → ℝ) → E,
        IsPLHomeomorphOn g D (derivedNeighborhoodCell K s).space ∧
        IsPLHomeomorphOn g (stdSimplexBoundary 3)
          ((derivedNeighborhoodCell K s).space ∩ N.space) ∧
        ∃ φ : A → N.space, IsClosedEmbedding φ ∧
          (∀ z, (φ z : E) = g z.val.val) ∧
          (∀ z, (φ z : E) ∈ (boundaryComplex 3 N).space) ∧
          ∃ e : AdjunctionSpace (Subtype.val : A → D) φ ≃ₜ
              (derivedNeighborhood K (subcomplexGeneratedBy K (insert s L.faces))).space,
            (∀ x, (e (adjunctionLower φ x) : E) = x) ∧
            ∀ z, (e (adjunctionCell Subtype.val φ z) : E) = g z.val := by
  apply exists_derivedNeighborhood_maximal_attachment K L hK hLK hs ?_ hsL hproper
  intro t ht hst
  apply Finset.eq_of_subset_of_card_le hst
  rw [hcard]
  exact hK.card_le K ht

end DifferentialGeometry.Topology.PiecewiseLinear
end
