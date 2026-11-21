module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellPullback
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCompactModelEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.MobiusEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellCapDeletion
public import DifferentialGeometry.Topology.PiecewiseLinear.SphericalCircleBicollar

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsPLCellOn.exists_boundary_annular_neighborhood {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B J O : Set M} (hS : IsPLCellOn 3 S B)
    (hJ : IsPolyhedralSphere (n := 3) 1 J) (hJB : J ⊆ B) (hO : O ∈ 𝓝ˢ[B] J) :
    let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
    ∃ (Q C : Set (EuclideanSpace ℝ (Fin 3))) (v : EuclideanSpace ℝ (Fin 3) → M)
      (A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)) (V : Set M),
      ∃ hAfin : A.faces.Finite, let _ : Finite A.faces := hAfin.to_subtype
      IsPLBall 3 Q ∧ IsPLHomeomorphInto 3 v Q ∧ v '' Q = S ∧ v '' frontier Q = B ∧
      IsPLSphere 1 C ∧ v '' C = J ∧ C ⊆ A.space ∧
      IsCombinatorialManifoldWithBoundary 2 A ∧ IsOrientable 2 A ∧
      A.space ⊆ frontier Q ∧ IsPLHomeomorphOn ρ (C ×ˢ Icc (-1 : ℝ) 1) A.space ∧
      (∀ x ∈ C, ρ (x, 0) = x) ∧ Disjoint C (boundaryComplex 2 A).space ∧
      v '' A.space ⊆ O ∧ IsOpen V ∧ J ⊆ V ∧ V ∩ B = V ∩ (v '' A.space) := by
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨Q, r, v, hr, hv, hSimage, hB⟩ := hS
  have hQ : IsPLBall 3 Q := ⟨r, hr⟩
  have hfront : frontier Q ⊆ Q := hQ.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary] at hB
  have hJP : J ⊆ v '' Q := hJB.trans (hB ▸ image_mono hfront)
  let C := Function.invFunOn v Q '' J
  have hC : IsPLSphere 1 C := hv.isPLSphere_invFunOn_image hJ hJP
  have hCS : C ⊆ frontier Q := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ : x ∈ v '' frontier Q := hB ▸ hJB hx
    rw [hv.injOn.leftInvOn_invFunOn (hfront hy)]
    exact hy
  have hvC : v '' C = J := by
    rw [image_image]
    exact (image_congr fun x hx => hv.injOn.bijOn_image.invOn_invFunOn.2 (hJP hx)).trans
      (image_id' J)
  have hpre := (hv.continuousOn.mono hfront).preimage_mem_nhdsSetWithin hO
  have hfull : frontier Q ∩ v ⁻¹' B = frontier Q :=
    inter_eq_left.mpr fun x hx => hB.symm ▸ mem_image_of_mem v hx
  rw [hfull] at hpre
  have hcenter : C ⊆ frontier Q ∩ v ⁻¹' J :=
    fun x hx => ⟨hCS hx, hvC ▸ mem_image_of_mem v hx⟩
  have hnear : v ⁻¹' O ∈ 𝓝ˢ[frontier Q] C := (nhdsSetWithin_mono_left hcenter) hpre
  obtain ⟨W, ρ, -, hWS, hWO, hWnear, hρ, hρ₀⟩ :=
    hQ.isPLSphere_frontier.exists_bicollar_of_isPLSphere_one hC hCS hnear
  obtain ⟨A, hAfin, hA, -, hAW, hAbd⟩ :=
    hρ.exists_annulus_complex hC (by norm_num : (-1 : ℝ) < 1)
  let _ : Finite A.faces := hAfin.to_subtype
  have hAS : A.space ⊆ frontier Q := hAW.subset.trans hWS
  have hρA : IsPLHomeomorphOn ρ (C ×ˢ Icc (-1 : ℝ) 1) A.space := hAW.symm ▸ hρ
  have hCA : C ⊆ A.space :=
    fun x hx => hρ₀ x hx ▸ hρA.bijOn.mapsTo ⟨hx, by norm_num⟩
  obtain ⟨K, hKfin, hKS⟩ := hQ.isPLSphere_frontier.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hKSphere : IsPLSphere 2 K.space := hKS.symm ▸ hQ.isPLSphere_frontier
  have hor : IsOrientable 2 A :=
    (isOrientable_of_isPLSphere hKSphere).of_space_subset K A (hAS.trans hKS.symm.subset)
      hKSphere.isCombinatorialManifold.isCombinatorialManifoldWithBoundary hA
  have hdis : Disjoint C (boundaryComplex 2 A).space := by
    rw [hAbd]
    refine disjoint_left.mpr ?_
    rintro x hx ⟨⟨y, t⟩, ⟨hy, ht⟩, heq⟩
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    have htI : t ∈ Icc (-1 : ℝ) 1 := by
      rcases ht with ht | ht <;> rw [ht] <;> norm_num
    have heq' := hρ.bijOn.injOn (show (y, t) ∈ C ×ˢ Icc (-1 : ℝ) 1 from
      ⟨hy, htI⟩)
      (show (x, (0 : ℝ)) ∈ C ×ˢ Icc (-1 : ℝ) 1 from ⟨hx, by norm_num⟩)
      (heq.trans (hρ₀ x hx).symm)
    have ht0 : t = 0 := congrArg Prod.snd heq'
    rcases ht with ht | ht <;> rw [ht] at ht0 <;> norm_num at ht0
  obtain ⟨D, hD, hCD, hDW⟩ := mem_nhdsSetWithin.mp hWnear
  have hclosed : IsClosed (v '' (frontier Q \ D)) :=
    ((hQ.isPLSphere_frontier.isPolyhedron.isCompact.diff hD).image_of_continuousOn
      (hv.continuousOn.mono (sdiff_subset.trans hfront))).isClosed
  let V := (v '' (frontier Q \ D))ᶜ
  have hJV : J ⊆ V := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hvC.symm.subset hx
    rintro ⟨z, hz, hzy⟩
    have heq := hv.injOn (hfront hz.1) (hfront (hCS hy)) hzy
    exact hz.2 (heq.symm ▸ hCD hy)
  refine ⟨Q, C, v, A, ρ, V, hAfin, hQ, hv, hSimage.symm, hB.symm, hC, hvC, hCA,
    hA, hor, hAS, hρA, hρ₀, hdis, ?_, hclosed.isOpen_compl, hJV, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hWO (hAW.subset hx)
  · apply Subset.antisymm
    · rintro x ⟨hxV, hxB⟩
      obtain ⟨y, hy, rfl⟩ := hB.subset hxB
      have hyD : y ∈ D := by
        by_contra hn
        exact hxV ⟨y, ⟨hy, hn⟩, rfl⟩
      exact ⟨hxV, y, hAW.symm.subset (hDW ⟨hyD, hy⟩), rfl⟩
    · rintro x ⟨hxV, y, hy, rfl⟩
      exact ⟨hxV, hB.symm ▸ mem_image_of_mem v (hAS hy)⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsPLHomeomorphInto.exists_annular_surface_complex_in_model {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) {S B J O : Set M} (hS : IsPLCellOn 3 S B)
    (hJ : IsPolyhedralSphere (n := 3) 1 J) (hJB : J ⊆ B)
    (hJP : J ⊆ interior (u '' P)) (hO : O ∈ 𝓝ˢ[B] J)
    (hOP : O ⊆ interior (u '' P)) :
    let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
    ∃ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (N : Set (EuclideanSpace ℝ (Fin 3))), ∃ hKfin : K.faces.Finite,
      let _ : Finite K.faces := hKfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 K ∧ IsOrientable 2 K ∧
      K.space ⊆ interior P ∧ u '' K.space ⊆ B ∩ O ∧
      IsPLSphere 1 (Function.invFunOn u P '' J) ∧
      Function.invFunOn u P '' J ⊆ K.space ∧
      Disjoint (Function.invFunOn u P '' J) (boundaryComplex 2 K).space ∧
      IsOpen N ∧ Function.invFunOn u P '' J ⊆ N ∧ N ⊆ interior P ∧
      N ∩ K.space = N ∩ u ⁻¹' B := by
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨Q, C, v, A, -, V, hAfin, hQ, hv, -, hvfront, -, hvC, hCA,
    hA, horA, hAS, -, -, hCbd, hAO, hV, hJV, hVtrace⟩ :=
    hS.exists_boundary_annular_neighborhood hJ hJB hO
  let _ : Finite A.faces := hAfin.to_subtype
  have hAP : A.space ⊆ Q := hAS.trans hQ.isPolyhedron.isClosed.frontier_subset
  have hvA : IsPLHomeomorphInto 3 v A.space :=
    (hv.isPLOn.mono_of_isPolyhedron (isPolyhedron_space A) hAP).isPLHomeomorphInto_model
      (isPolyhedron_space A).isCompact (hv.injOn.mono hAP)
  have hAU : v '' A.space ⊆ u '' P := hAO.trans (hOP.trans interior_subset)
  let τ := Function.invFunOn u P
  let f := τ ∘ v
  have hf := hvA.isPLHomeomorphOn_invFunOn_comp (isPolyhedron_space A) hu hAU
  have hfpoly : IsPolyhedron (f '' A.space) :=
    (isPolyhedron_space A).image_of_isPiecewiseAffineOn hf.isPiecewiseAffineOn hf.bijOn.injOn
  obtain ⟨K, hKfin, hKspace⟩ := hfpoly.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hfK : IsPLHomeomorphOn f A.space K.space := hKspace.symm ▸ hf
  have hK := hA.of_isPLHomeomorphOn hfK
  have horK : IsOrientable 2 K := (isOrientable_iff_of_isPLHomeomorphOn hA hfK).mp horA
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτint : MapsTo τ (interior (u '' P)) (interior P) := by
    intro x hx
    rw [← hu.image_interior] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hleft (interior_subset hy)]
    exact hy
  have hKint : K.space ⊆ interior P := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hKspace.subset hx
    exact hτint (hOP (hAO ⟨y, hy, rfl⟩))
  have hback : u '' K.space = v '' A.space := by
    rw [hKspace, image_image]
    exact image_congr fun x hx => hright (hAU ⟨x, hx, rfl⟩)
  have hJimage : f '' C = τ '' J := by rw [image_comp, hvC]
  have hJK : τ '' J ⊆ K.space := hJimage ▸
    (image_mono hCA).trans hfK.image_eq.subset
  have hJKbd : Disjoint (τ '' J) (boundaryComplex 2 K).space := by
    rw [← hJimage, boundaryComplex_space_of_isPLHomeomorphOn A K hA hfK]
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hyA := boundaryComplex_space_subset 2 A hy
    have heq := hfK.bijOn.injOn hyA (hCA hx) hyx
    exact disjoint_left.mp hCbd hx (heq ▸ hy)
  let N := interior P ∩ u ⁻¹' V
  have hN : IsOpen N := (hu.continuousOn.mono interior_subset).isOpen_inter_preimage
    isOpen_interior hV
  have hJN : τ '' J ⊆ N := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hτint (hJP hx), ?_⟩
    change u (τ x) ∈ V
    rw [hright (interior_subset (hJP hx))]
    exact hJV hx
  refine ⟨K, N, hKfin, hK, horK, hKint, ?_,
    hu.isPLSphere_invFunOn_image hJ (hJP.trans interior_subset), hJK, hJKbd,
    hN, hJN, inter_subset_left, ?_⟩
  · rw [hback]
    exact subset_inter (hvfront ▸ image_mono hAS) hAO
  · apply Subset.antisymm
    · rintro x ⟨hxN, hxK⟩
      refine ⟨hxN, ?_⟩
      have hxv : u x ∈ v '' A.space := hback ▸ mem_image_of_mem u hxK
      obtain ⟨y, hy, hyx⟩ := hxv
      change u x ∈ B
      rw [← hyx]
      exact hvfront ▸ mem_image_of_mem v (hAS hy)
    · rintro x ⟨hxN, hxB⟩
      have hxW : u x ∈ v '' A.space := (hVtrace.subset ⟨hxN.2, hxB⟩).2
      obtain ⟨y, hy, hyx⟩ := hback.symm.subset hxW
      have heq := hu.injOn (interior_subset (hKint hy)) (interior_subset hxN.1) hyx
      exact ⟨hxN, heq ▸ hy⟩

open Classical in
theorem IsPLHomeomorphInto.exists_spherical_surface_complex_in_model {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) {S B : Set M} (hS : IsPLCellOn 3 S B)
    (hSP : S ⊆ u '' P) :
    let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
    ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
      ∃ hKfin : K.faces.Finite, let _ : Finite K.faces := hKfin.to_subtype
      IsPLSphere 2 K.space ∧ IsCombinatorialManifold 2 K ∧ IsOrientable 2 K ∧
      K.space = Function.invFunOn u P '' B ∧ K.space ⊆ P ∧ u '' K.space = B ∧
      (boundaryComplex 2 K).space = ∅ := by
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨q, hq, hqb⟩ := hS.exists_isPLHomeomorphOn_invFunOn hu hSP
  have hSphere : IsPLSphere 2 (Function.invFunOn u P '' B) :=
    hqb.symm ▸ hq.isPLSphere_image_stdSimplexBoundary
  obtain ⟨K, hKfin, hKspace⟩ := hSphere.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hKSphere : IsPLSphere 2 K.space := hKspace.symm ▸ hSphere
  have hK := hKSphere.isCombinatorialManifold
  have hBP := hS.boundary_subset.trans hSP
  refine ⟨K, hKfin, hKSphere, hK, isOrientable_of_isPLSphere hKSphere, hKspace, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hKspace.subset hx
    exact hu.injOn.bijOn_image.surjOn.mapsTo_invFunOn (hBP hy)
  · rw [hKspace, image_image]
    exact (image_congr fun x hx =>
      hu.injOn.bijOn_image.invOn_invFunOn.2 (hBP hx)).trans (image_id' B)
  · rw [Geometry.SimplicialComplex.space, hK.boundaryComplex_faces_eq_empty K]
    simp

end DifferentialGeometry.Topology.PiecewiseLinear
