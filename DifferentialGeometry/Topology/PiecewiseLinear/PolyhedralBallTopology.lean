module

public import Mathlib.Analysis.Convex.PathConnected
public import DifferentialGeometry.Topology.PiecewiseLinear.BallGluing
public import DifferentialGeometry.Topology.PiecewiseLinear.CombinatorialPiece
public import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.Manifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronIn
public import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPieceInTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalSchoenflies

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X] [T2Space X]

open Classical in
theorem PLPieceIn.interior_eq_image_openSimplex
    {P : Set X} (T : PLPieceIn E (n + 1) X P)
    (hT : IsPLBall (n + 1) T.complex.space)
    {f : (Fin (n + 2) → ℝ) → E}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) T.complex.space) :
    interior P = (T.map ∘ f) '' Analysis.Convex.openSimplex (stdVertices n) := by
  classical
  let _ : Finite T.complex.faces := T.finite_faces.to_subtype
  have hman : IsCombinatorialManifoldWithBoundary (n + 1) T.complex :=
    hT.isCombinatorialManifoldWithBoundary
  have hboundary := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex T.complex hf
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := T.bijOn.surjOn (interior_subset hy)
    have hznot := (T.mem_interior_iff_not_mem_boundaryComplex_space hman hz).mp hy
    obtain ⟨x, hx, hfx⟩ := hf.bijOn.surjOn hz
    refine ⟨x, ?_, ?_⟩
    · rw [openSimplex_eq_sdiff_simplexBoundary (stdVertices n)
        (stdVertices_affineIndependent n), convexHull_stdVertices]
      refine ⟨hx, ?_⟩
      intro hxB
      apply hznot
      rw [hboundary]
      exact ⟨x, hxB, hfx⟩
    · change T.map (f x) = T.map z
      rw [hfx]
  · rintro ⟨x, hx, rfl⟩
    rw [openSimplex_eq_sdiff_simplexBoundary (stdVertices n)
      (stdVertices_affineIndependent n), convexHull_stdVertices] at hx
    have hfx : f x ∈ T.complex.space := hf.bijOn.mapsTo hx.1
    apply (T.mem_interior_iff_not_mem_boundaryComplex_space hman hfx).mpr
    rw [hboundary]
    rintro ⟨z, hzB, hzx⟩
    have hz : z ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) :=
      simplexBoundary_stdVertices_space_subset n hzB
    have heq : z = x := hf.bijOn.injOn hz hx.1 hzx
    exact hx.2 (heq ▸ hzB)

open Classical in
theorem IsPolyhedralBall.isPreconnected_interior {P : Set X}
    (hP : IsPolyhedralBall (n := n + 1) (n + 1) P) : IsPreconnected (interior P) := by
  obtain ⟨T, hT⟩ := hP
  obtain ⟨f, hf⟩ := hT
  rw [T.piece.interior_eq_image_openSimplex (⟨f, hf⟩ : IsPLBall (n + 1)
    T.piece.complex.space) hf]
  exact (convex_openSimplex (stdVertices n)).isPreconnected.image (T.piece.map ∘ f)
    (T.piece.continuousOn.comp
      (hf.isPiecewiseAffineOn.continuousOn.mono openSimplex_stdVertices_subset_stdSimplex)
      fun x hx => hf.bijOn.mapsTo (openSimplex_stdVertices_subset_stdSimplex hx))

open Classical in
theorem PLPieceIn.frontier_eq_image_boundaryComplex
    {P : Set X} (T : PLPieceIn E (n + 1) X P)
    (hT : IsCombinatorialManifoldWithBoundary (n + 1) T.complex) :
    frontier P = T.map '' (boundaryComplex (n + 1) T.complex).space := by
  classical
  let _ : Finite T.complex.faces := T.finite_faces.to_subtype
  have hclosed : IsClosed P := T.isCompact.isClosed
  rw [hclosed.frontier_eq]
  ext y
  constructor
  · rintro ⟨hyP, hyint⟩
    obtain ⟨x, hx, rfl⟩ := T.bijOn.surjOn hyP
    refine ⟨x, ?_, rfl⟩
    by_contra hxB
    exact hyint ((T.mem_interior_iff_not_mem_boundaryComplex_space hT hx).mpr hxB)
  · rintro ⟨x, hxB, rfl⟩
    have hx := boundaryComplex_space_subset (n + 1) T.complex hxB
    refine ⟨T.bijOn.mapsTo hx, ?_⟩
    intro hxint
    exact (T.mem_interior_iff_not_mem_boundaryComplex_space hT hx).mp hxint hxB

open Classical in
theorem PLPieceIn.frontier_eq_image_frontier_of_isPLHomeomorphOn
    {P : Set X} (T : PLPieceIn E (n + 1) X P)
    (hT : IsCombinatorialManifoldWithBoundary (n + 1) T.complex)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (n + 1)))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {f : (EuclideanSpace ℝ (Fin (n + 1))) → E}
    (hf : IsPLHomeomorphOn f K.space T.complex.space) :
    frontier P = (T.map ∘ f) '' frontier K.space := by
  let _ : Finite T.complex.faces := T.finite_faces.to_subtype
  rw [T.frontier_eq_image_boundaryComplex hT,
    boundaryComplex_space_of_isPLHomeomorphOn K T.complex hK hf,
    ← frontier_space_eq_boundaryComplex_space hK, image_image]
  rfl

theorem IsPolyhedralBall.eq_of_frontier_eq_of_interior_inter_nonempty
    {P Q : Set X} (hP : IsPolyhedralBall (n := n + 1) (n + 1) P)
    (hQ : IsPolyhedralBall (n := n + 1) (n + 1) Q)
    (hfront : frontier P = frontier Q)
    (hinter : (interior P ∩ interior Q).Nonempty) : P = Q := by
  have hPclosed : IsClosed P := hP.isPolyhedralManifoldWithBoundary.isCompact.isClosed
  have hQclosed : IsClosed Q := hQ.isPolyhedralManifoldWithBoundary.isCompact.isClosed
  have hPsub : interior P ⊆ interior Q ∪ Qᶜ := by
    intro x hxP
    by_cases hxQ : x ∈ Q
    · left
      by_contra hxQi
      have hxF : x ∈ frontier Q := by
        rw [hQclosed.frontier_eq]
        exact ⟨hxQ, hxQi⟩
      rw [← hfront, hPclosed.frontier_eq] at hxF
      exact hxF.2 hxP
    · exact Or.inr hxQ
  have hPQ : interior P ⊆ interior Q :=
    hP.isPreconnected_interior.subset_left_of_subset_union isOpen_interior
      hQclosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hPsub hinter
  have hQsub : interior Q ⊆ interior P ∪ Pᶜ := by
    intro x hxQ
    by_cases hxP : x ∈ P
    · left
      by_contra hxPi
      have hxF : x ∈ frontier P := by
        rw [hPclosed.frontier_eq]
        exact ⟨hxP, hxPi⟩
      rw [hfront, hQclosed.frontier_eq] at hxF
      exact hxF.2 hxQ
    · exact Or.inr hxP
  have hQP : interior Q ⊆ interior P :=
    hQ.isPreconnected_interior.subset_left_of_subset_union isOpen_interior
      hPclosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hQsub
        (by obtain ⟨x, hxP, hxQ⟩ := hinter; exact ⟨x, hxQ, hxP⟩)
  have hintereq : interior P = interior Q := Subset.antisymm hPQ hQP
  ext x
  constructor
  · intro hxP
    by_cases hxi : x ∈ interior P
    · exact interior_subset (hintereq ▸ hxi)
    · have hxF : x ∈ frontier P := by
        rw [hPclosed.frontier_eq]
        exact ⟨hxP, hxi⟩
      have hxFQ : x ∈ frontier Q := hfront ▸ hxF
      have hxcl := frontier_subset_closure hxFQ
      rwa [hQclosed.closure_eq] at hxcl
  · intro hxQ
    by_cases hxi : x ∈ interior Q
    · exact interior_subset (hintereq.symm ▸ hxi)
    · have hxF : x ∈ frontier Q := by
        rw [hQclosed.frontier_eq]
        exact ⟨hxQ, hxi⟩
      have hxFP : x ∈ frontier P := hfront.symm ▸ hxF
      have hxcl := frontier_subset_closure hxFP
      rwa [hPclosed.closure_eq] at hxcl

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPolyhedralBall_union_of_boundary_disk_in_piece {Y C₁ C₂ : Set X}
    (T : PLPieceIn E 3 X Y) (h₁ : IsPolyhedralBall (n := 3) 3 C₁)
    (h₂ : IsPolyhedralBall (n := 3) 3 C₂) (hD : IsPolyhedralBall (n := 3) 2 (C₁ ∩ C₂))
    (hD₁ : C₁ ∩ C₂ ⊆ frontier C₁) (hD₂ : C₁ ∩ C₂ ⊆ frontier C₂)
    (hCY : C₁ ∪ C₂ ⊆ Y) : IsPolyhedralBall (n := 3) 3 (C₁ ∪ C₂) := by
  classical
  let _ : DecidableEq E := Classical.decEq _
  have h₁Y : C₁ ⊆ Y := subset_union_left.trans hCY
  have h₂Y : C₂ ⊆ Y := subset_union_right.trans hCY
  obtain ⟨S₁, hspace₁, hmap₁⟩ := T.exists_restrict_of_isPolyhedralBall h₁ h₁Y
  obtain ⟨S₂, hspace₂, hmap₂⟩ := T.exists_restrict_of_isPolyhedralBall h₂ h₂Y
  let _ : Finite S₁.complex.faces := S₁.finite_faces.to_subtype
  let _ : Finite S₂.complex.faces := S₂.finite_faces.to_subtype
  have hK₁ : IsPLBall 3 S₁.complex.space := hspace₁.symm ▸ h₁.isPLBall_inter_preimage T h₁Y
  have hK₂ : IsPLBall 3 S₂.complex.space := hspace₂.symm ▸ h₂.isPLBall_inter_preimage T h₂Y
  have hinter : S₁.complex.space ∩ S₂.complex.space =
      T.complex.space ∩ T.map ⁻¹' (C₁ ∩ C₂) :=
    Set.ext fun x =>
      ⟨fun h => ⟨(hspace₁ ▸ h.1).1, (hspace₁ ▸ h.1).2, (hspace₂ ▸ h.2).2⟩,
        fun h => ⟨hspace₁.symm ▸ ⟨h.1, h.2.1⟩, hspace₂.symm ▸ ⟨h.1, h.2.2⟩⟩⟩
  have hKD : IsPLBall 2 (S₁.complex.space ∩ S₂.complex.space) :=
    hinter.symm ▸ hD.isPLBall_inter_preimage T (inter_subset_left.trans h₁Y)
  have hDK₁ : S₁.complex.space ∩ S₂.complex.space ⊆ (boundaryComplex 3 S₁.complex).space :=
    fun x hx => by
      obtain ⟨y, hy, hyx⟩ := S₁.frontier_eq_image_boundaryComplex
        hK₁.isCombinatorialManifoldWithBoundary ▸
        (hmap₁.symm ▸ hD₁ ⟨(hspace₁ ▸ hx.1).2, (hspace₂ ▸ hx.2).2⟩)
      exact S₁.bijOn.injOn (boundaryComplex_space_subset 3 S₁.complex hy) hx.1 hyx ▸ hy
  have hDK₂ : S₁.complex.space ∩ S₂.complex.space ⊆ (boundaryComplex 3 S₂.complex).space :=
    fun x hx => by
      obtain ⟨y, hy, hyx⟩ := S₂.frontier_eq_image_boundaryComplex
        hK₂.isCombinatorialManifoldWithBoundary ▸
        (hmap₂.symm ▸ hD₂ ⟨(hspace₁ ▸ hx.1).2, (hspace₂ ▸ hx.2).2⟩)
      exact S₂.bijOn.injOn (boundaryComplex_space_subset 3 S₂.complex hy) hx.2 hyx ▸ hy
  have hball := isPLBall_union_of_boundary_disk S₁.complex S₂.complex hK₁ hK₂ hKD hDK₁ hDK₂
  have hsub : S₁.complex.space ∪ S₂.complex.space ⊆ T.complex.space :=
    union_subset ((le_of_eq hspace₁).trans inter_subset_left)
      ((le_of_eq hspace₂).trans inter_subset_left)
  have himage₁ : T.map '' S₁.complex.space = C₁ := hmap₁ ▸ S₁.bijOn.image_eq
  have himage₂ : T.map '' S₂.complex.space = C₂ := hmap₂ ▸ S₂.bijOn.image_eq
  have h := T.isPolyhedralBall_image hball hsub
  rwa [image_union, himage₁, himage₂] at h

theorem isPolyhedralBall_union_of_inter_isPolyhedralBall_two
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 3 K) :
    letI := combinatorialChartedSpace K hK
    ∀ {C₁ C₂ : Set K.space}, IsPolyhedralBall (n := 3) 3 C₁ → IsPolyhedralBall (n := 3) 3 C₂ →
      IsPolyhedralBall (n := 3) 2 (C₁ ∩ C₂) → C₁ ∩ C₂ ⊆ frontier C₁ →
      C₁ ∩ C₂ ⊆ frontier C₂ → IsPolyhedralBall (n := 3) 3 (C₁ ∪ C₂) := by
  let _ := combinatorialChartedSpace K hK
  intro C₁ C₂ h₁ h₂ hD hD₁ hD₂
  obtain ⟨p, -⟩ := h₁.nonempty
  exact isPolyhedralBall_union_of_boundary_disk_in_piece (combinatorialPLPieceIn K hK p)
    h₁ h₂ hD hD₁ hD₂ (subset_univ _)

end DifferentialGeometry.Topology.PiecewiseLinear
end
