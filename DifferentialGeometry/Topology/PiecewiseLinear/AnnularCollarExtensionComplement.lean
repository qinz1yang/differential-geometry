module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryMonotonicity
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldComplement
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import DifferentialGeometry.Topology.PiecewiseLinear.ClosedStarNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexNhdsWithin
public import DifferentialGeometry.Topology.PiecewiseLinear.PLManifoldTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PrismBoundary

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isCombinatorialManifoldWithBoundary_surface_prism
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L) {a b : ℝ} (hab : a < b)
    (T : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite T.faces]
    (hT : T.space = L.space ×ˢ Icc a b) :
    IsCombinatorialManifoldWithBoundary 3 T := by
  apply isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods T
  intro p hp
  rw [hT] at hp ⊢
  obtain ⟨D, hD, hDL, hDnhds⟩ :=
    hL.exists_isPLBall_subset_of_mem_nhdsWithin hp.1 (U := univ) Filter.univ_mem
  refine ⟨D ×ˢ Icc a b, isPLBall_three_prod hD (isPLBall_Icc hab),
    prod_mono (hDL.trans inter_subset_left) subset_rfl, ?_⟩
  rw [show p = (p.1, p.2) from rfl, nhdsWithin_prod_eq]
  exact Filter.prod_mem_prod hDnhds self_mem_nhdsWithin

open Classical in
theorem boundaryComplex_space_surface_prism [d : DecidableEq (E × ℝ)]
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L) {a b : ℝ} (hab : a < b)
    (T : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite T.faces]
    (hT : T.space = L.space ×ˢ Icc a b) :
    (boundaryComplex 3 T).space =
      L.space ×ˢ {a, b} ∪ (boundaryComplex 2 L).space ×ˢ Icc a b := by
  have hd : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst hd
  let _ : DecidableEq (E × ℝ) := fun x y => Classical.propDecidable (x = y)
  have hTm := isCombinatorialManifoldWithBoundary_surface_prism hL hab T hT
  have key : ∀ y ∈ L.space, ∀ t ∈ Icc a b,
      ((y, t) ∈ (boundaryComplex 3 T).space ↔
        (t = a ∨ t = b) ∨ y ∈ (boundaryComplex 2 L).space) := by
    intro y hy t ht
    obtain ⟨D, hD, hDL, hDnhds⟩ :=
      hL.exists_isPLBall_subset_of_mem_nhdsWithin hy (U := univ) Filter.univ_mem
    have hDL' : D ⊆ L.space := hDL.trans inter_subset_left
    have hyD : y ∈ D := mem_of_mem_nhdsWithin hy hDnhds
    obtain ⟨Dc, hDcfin, hDcspace⟩ := hD.isPolyhedron.exists_simplicialComplex
    let _ : Finite Dc.faces := hDcfin.to_subtype
    have hDc : IsPLBall 2 Dc.space := hDcspace.symm ▸ hD
    have hprism : IsPLBall 3 (D ×ˢ Icc a b) := isPLBall_three_prod hD (isPLBall_Icc hab)
    obtain ⟨TD, hTDfin, hTDspace⟩ := hprism.isPolyhedron.exists_simplicialComplex
    let _ : Finite TD.faces := hTDfin.to_subtype
    have hTD : IsCombinatorialManifoldWithBoundary 3 TD :=
      IsPLBall.isCombinatorialManifoldWithBoundary (hTDspace.symm ▸ hprism)
    have hTDT : TD.space ⊆ T.space := by
      rw [hTDspace, hT]
      exact prod_mono hDL' subset_rfl
    have hzTD : (y, t) ∈ TD.space := by
      rw [hTDspace]
      exact ⟨hyD, ht⟩
    have hnhds : TD.space ∈ 𝓝[T.space] (y, t) := by
      rw [hTDspace, hT, nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod hDnhds self_mem_nhdsWithin
    have h1 := mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin
      T TD hTm hTD hTDT hzTD hnhds
    have h2 : (boundaryComplex 3 TD).space =
        Dc.space ×ˢ {a, b} ∪ (boundaryComplex 2 Dc).space ×ˢ Icc a b :=
      boundaryComplex_space_prism Dc hDc hab TD (by rw [hTDspace, hDcspace])
    have hDcL : Dc.space ⊆ L.space := by rw [hDcspace]; exact hDL'
    have hyDc : y ∈ Dc.space := by rw [hDcspace]; exact hyD
    have hDcnhds : Dc.space ∈ 𝓝[L.space] y := by rw [hDcspace]; exact hDnhds
    have hyB := mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin
      L Dc hL hDc.isCombinatorialManifoldWithBoundary hDcL hyDc hDcnhds
    change (y, t) ∈ (boundaryComplex 3 TD).space ↔
      (y, t) ∈ (boundaryComplex 3 T).space at h1
    change y ∈ (boundaryComplex 2 Dc).space ↔ y ∈ (boundaryComplex 2 L).space at hyB
    rw [← h1, h2]
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff,
      hyDc, true_and, ht, and_true, hyB]
  ext ⟨y, t⟩
  constructor
  · intro h
    have hz := boundaryComplex_space_subset 3 T h
    rw [hT] at hz
    rcases (key y hz.1 t hz.2).mp h with ht | hy
    · exact Or.inl ⟨hz.1, ht⟩
    · exact Or.inr ⟨hy, hz.2⟩
  · rintro (⟨hy, ht⟩ | ⟨hy, ht⟩)
    · have htI : t ∈ Icc a b := by
        rcases ht with rfl | rfl
        · exact ⟨le_rfl, hab.le⟩
        · exact ⟨hab.le, le_rfl⟩
      exact (key y hy t htI).mpr (Or.inl ht)
    · exact (key y (boundaryComplex_space_subset 2 L hy) t ht).mpr (Or.inr hy)

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_complement_of_surface_collar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hL : IsCombinatorialManifoldWithBoundary 2 L) {a b : ℝ} (hab : a < b)
    {ρ : E × ℝ → E} {W : Set E} (hρ : IsPLHomeomorphOn ρ (L.space ×ˢ Icc a b) W)
    (hWK : W ⊆ K.space) (htrace : W ∩ (boundaryComplex 3 K).space = L.space) :
    ∃ A R : Geometry.SimplicialComplex ℝ E,
      A.faces.Finite ∧ R.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 A ∧
      IsCombinatorialManifoldWithBoundary 3 R ∧ A.space = W ∧
      R.space = closure (K.space \ W) ∧
      (boundaryComplex 3 A).space =
        ρ '' (L.space ×ˢ {a, b} ∪ (boundaryComplex 2 L).space ×ˢ Icc a b) ∧
      W ∩ R.space ⊆ (boundaryComplex 3 R).space ∧
      (boundaryComplex 3 K).space ∩ R.space ⊆ (boundaryComplex 3 R).space := by
  have hprod := (isPolyhedron_space L).prod (isHPolytope_Icc (a := a) (b := b)).isPolyhedron
  have hW : IsPolyhedron W := by
    rw [← hρ.image_eq]
    exact hprod.image_of_isPiecewiseAffineOn hρ.isPiecewiseAffineOn hρ.bijOn.injOn
  obtain ⟨T, hTfin, hTspace⟩ := hprod.exists_simplicialComplex
  let _ : Finite T.faces := hTfin.to_subtype
  have hT := isCombinatorialManifoldWithBoundary_surface_prism hL hab T hTspace
  obtain ⟨K', hK', hK'fin, hK'W⟩ := exists_isSubdivision_restrict_space K hW hWK
  let _ : Finite K'.faces := hK'fin.to_subtype
  let A := PiecewiseLinear.restrict K' W
  let _ : Finite A.faces := (restrict_faces_finite K' W).to_subtype
  have hAspace : A.space = W := hK'W
  have hρT : IsPLHomeomorphOn ρ T.space A.space := by
    rw [hTspace, hAspace]
    exact hρ
  have hA : IsCombinatorialManifoldWithBoundary 3 A := hT.of_isPLHomeomorphOn hρT
  let D := PiecewiseLinear.restrict A (boundaryComplex 3 K').space
  let _ : Finite D.faces := (restrict_faces_finite A _).to_subtype
  have hDspace : D.space = L.space := by
    rw [show D.space = (PiecewiseLinear.restrict A (boundaryComplex 3 K').space).space from rfl,
      restrict_space_eq_inter_of_faces_subset K' A (boundaryComplex 3 K')
        (restrict_faces_subset K' W) (boundaryComplex_faces_subset 3 K'), hAspace,
      boundaryComplex_space_of_isSubdivision K K' hK hK', htrace]
  have hD : IsCombinatorialManifoldWithBoundary 2 D := by
    apply hL.of_isPLHomeomorphOn (f := id)
    rw [hDspace]
    exact (isPolyhedron_space L).isPLHomeomorphOn_id
  let R := subcomplexGeneratedBy K' A.facesᶜ
  let _ : Finite R.faces := (subcomplexGeneratedBy_faces_finite K' A.facesᶜ).to_subtype
  have hR : IsCombinatorialManifoldWithBoundary 3 R :=
    (hK.of_isSubdivision hK').complement K' A hA (restrict_faces_subset K' W) hD
  have hRspace : R.space = closure (K.space \ W) := by
    have h := closure_space_sdiff_space_eq_subcomplexGeneratedBy K' K' A Subset.rfl
      (restrict_faces_subset K' W)
    rw [hK'.space_eq, hAspace] at h
    exact h.symm
  have hAK : A.space ⊆ K.space := hAspace ▸ hWK
  have hRK : R.space ⊆ K.space := by
    rw [hRspace]
    exact closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  refine ⟨A, R, Set.toFinite A.faces, Set.toFinite R.faces, hA, hR, hAspace, hRspace,
    ?_, ?_, ?_⟩
  · exact (boundaryComplex_space_of_isPLHomeomorphOn T A hT hρT).trans
      (congrArg (fun S => ρ '' S) (boundaryComplex_space_surface_prism
        (d := fun x y => Classical.propDecidable (x = y)) hL hab T hTspace))
  · have h := inter_space_complement_subset_boundaryComplex K A R hK hA hAK hR
      (by rw [hAspace]; exact hRspace)
    simpa only [hAspace] using h
  · intro x hx
    exact inter_boundaryComplex_space_subset_of_subset K R hK hR hRK ⟨hx.2, hx.1⟩

end DifferentialGeometry.Topology.PiecewiseLinear
