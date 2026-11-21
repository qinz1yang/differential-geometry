/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralGraph
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellIntersectionBoundary

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

open Classical in
theorem LocallyFinitePLPieceIn.continuousOn_invFunOn {Y : Set X}
    (T : LocallyFinitePLPieceIn E n X Y) :
    ContinuousOn (Function.invFunOn T.map T.complex.space) Y := by
  let g : Y → T.complex.space := fun y =>
    ⟨Function.invFunOn T.map T.complex.space y, T.bijOn.surjOn.mapsTo_invFunOn y.2⟩
  have hg : Continuous g := T.isEmbedding.continuous_iff.mpr (by
    have hval : Continuous (fun y : Y => (y : X)) := continuous_subtype_val
    exact hval.congr (fun y => (T.bijOn.invOn_invFunOn.2 y.2).symm))
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hg)

theorem LocallyFinitePLPieceIn.isPLOn_comp {Y : Set X}
    (T : LocallyFinitePLPieceIn E n X Y)
    {f : EuclideanSpace ℝ (Fin m) → E} {P : Set (EuclideanSpace ℝ (Fin m))}
    (hf : IsPiecewiseAffineOn f P) (hmap : MapsTo f P T.complex.space) :
    IsPLOn m n (T.map ∘ f) P := by
  have hcont := T.continuousOn.comp hf.continuousOn hmap
  intro x hx
  apply (StructureGroupoid.liftPropWithinAt_self_source).mpr
  refine ⟨hcont x hx, ?_⟩
  let e := chartAt (EuclideanSpace ℝ (Fin n)) (T.map (f x))
  have hfx : f x ∈ T.complex.space ∩ T.map ⁻¹' e.source :=
    ⟨hmap hx, mem_chart_source _ _⟩
  have hpl := (T.isPiecewiseAffineOn_chart e (chart_mem_atlas _ _) (f x) hfx).comp (hf x hx)
  have hnhds : P ∩ f ⁻¹' (T.complex.space ∩ T.map ⁻¹' e.source) ∈ 𝓝[P] x := by
    have hevent := (hcont x hx).preimage_mem_nhdsWithin
      (e.open_source.mem_nhds (mem_chart_source _ _))
    filter_upwards [self_mem_nhdsWithin, hevent] with y hy hye
    exact ⟨hy, hmap hy, hye⟩
  have hfilter : 𝓝[P] x = 𝓝[P ∩ f ⁻¹' (T.complex.space ∩ T.map ⁻¹' e.source)] x := by
    rw [← nhdsWithin_inter_of_mem' hnhds, inter_eq_right.mpr inter_subset_left]
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hpl
  refine ⟨ι, hι, C, A, fun i =>
    ⟨(hC i).1, (hC i).2.1.trans inter_subset_left, (hC i).2.2⟩, ?_⟩
  rwa [hfilter]

open Classical in
theorem LocallyFinitePLPieceIn.isPLHomeomorphInto_comp [FiniteDimensional ℝ E]
    {Y : Set X} (T : LocallyFinitePLPieceIn E n X Y)
    {ρ : EuclideanSpace ℝ (Fin n) → E} {Q : Set (EuclideanSpace ℝ (Fin n))} {P : Set E}
    (hρ : IsPLHomeomorphOn ρ Q P) (hPK : P ⊆ T.complex.space) :
    IsPLHomeomorphInto n (T.map ∘ ρ) Q := by
  let g := Function.invFunOn ρ Q ∘ Function.invFunOn T.map T.complex.space
  have himage : (T.map ∘ ρ) '' Q = T.map '' P := by rw [image_comp, hρ.image_eq]
  have hinvP : MapsTo (Function.invFunOn T.map T.complex.space) (T.map '' P) P := by
    rintro _ ⟨z, hz, rfl⟩
    simpa only [T.bijOn.invOn_invFunOn.1 (hPK hz)] using hz
  have himageY : T.map '' P ⊆ Y := by
    rintro _ ⟨z, hz, rfl⟩
    exact T.bijOn.mapsTo (hPK hz)
  have hgcont : ContinuousOn g (T.map '' P) :=
    hρ.isPiecewiseAffineOn_invFunOn.continuousOn.comp
      (T.continuousOn_invFunOn.mono himageY) hinvP
  have hgpl : IsPLOn n n g (T.map '' P) := by
    intro y hy
    let e := chartAt (EuclideanSpace ℝ (Fin n)) y
    have hey : y ∈ e.source := mem_chart_source _ _
    apply (StructureGroupoid.liftPropWithinAt_self_target).mpr
    refine ⟨hgcont y hy, ?_⟩
    have hlocal := hρ.isPiecewiseAffineOn_invFunOn.comp
      (T.isPiecewiseAffineOn_chart_symm e (chart_mem_atlas _ _))
    have hdomain :
        (e.target ∩ e.symm ⁻¹' Y) ∩
          (Function.invFunOn T.map T.complex.space ∘ e.symm) ⁻¹' P =
        e.symm ⁻¹' (T.map '' P) ∩ e.target := by
      ext z
      constructor
      · rintro ⟨⟨hzT, hzY⟩, hzP⟩
        exact ⟨⟨Function.invFunOn T.map T.complex.space (e.symm z), hzP,
          T.bijOn.invOn_invFunOn.2 hzY⟩, hzT⟩
      · rintro ⟨⟨w, hw, hwe⟩, hzT⟩
        refine ⟨⟨hzT, ?_⟩, ?_⟩
        · change e.symm z ∈ Y
          rw [← hwe]
          exact T.bijOn.mapsTo (hPK hw)
        · change Function.invFunOn T.map T.complex.space (e.symm z) ∈ P
          rw [← hwe, T.bijOn.invOn_invFunOn.1 (hPK hw)]
          exact hw
    rw [hdomain] at hlocal
    have hpoint : e y ∈ e.symm ⁻¹' (T.map '' P) ∩ e.target := by
      exact ⟨by simpa only [mem_preimage, e.left_inv hey] using hy, e.map_source hey⟩
    exact (hlocal (e y) hpoint).of_inter_of_mem_nhds
      (e.open_target.mem_nhds (e.map_source hey))
  rw [isPLHomeomorphInto_iff_exists_inverse]
  refine ⟨T.isPLOn_comp hρ.isPiecewiseAffineOn
    (fun z hz => hPK (hρ.bijOn.mapsTo hz)), ?_, g, ?_, ?_⟩
  · intro x hx z hz hxz
    exact hρ.bijOn.injOn hx hz (T.bijOn.injOn
      (hPK (hρ.bijOn.mapsTo hx)) (hPK (hρ.bijOn.mapsTo hz)) hxz)
  · rwa [himage]
  · intro x hx
    dsimp [g]
    rw [T.bijOn.invOn_invFunOn.1 (hPK (hρ.bijOn.mapsTo hx)),
      hρ.bijOn.invOn_invFunOn.1 hx]

section Cells

variable [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}

open Classical in
theorem LocallyFinitePLPieceIn.isPLCellOn_image
    (T : LocallyFinitePLPieceIn E 3 M U) {d : ℕ} (hd : d ≤ 3)
    {P : Set E} {r : (Fin (d + 1) → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1))) P)
    (hPK : P ⊆ T.complex.space) :
    IsPLCellOn d (T.map '' P) (T.map '' (r '' stdSimplexBoundary d)) := by
  obtain ⟨S, B, ⟨Q, p, u, hp, -, -, -⟩, -⟩ := exists_isPLCellOn_of_le_three d hd
  let ρ := r ∘ Function.invFunOn p (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1)))
  have hρ : IsPLHomeomorphOn ρ Q P := hp.symm.trans hr
  have hbsub : stdSimplexBoundary d ⊆ Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1)) :=
    fun _ hx => hx.1
  have hbd : ρ '' (p '' stdSimplexBoundary d) = r '' stdSimplexBoundary d := by
    have h : EqOn
        (Function.invFunOn p (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1))) ∘ p) id
        (stdSimplexBoundary d) :=
      fun x hx => hp.bijOn.invOn_invFunOn.1 (hbsub hx)
    calc
      ρ '' (p '' stdSimplexBoundary d) = (ρ ∘ p) '' stdSimplexBoundary d := by
        rw [← image_comp]
      _ = (r ∘ (Function.invFunOn p (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1))) ∘ p)) ''
          stdSimplexBoundary d := by rfl
      _ = r '' ((Function.invFunOn p (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1))) ∘ p) ''
          stdSimplexBoundary d) := by rw [image_comp]
      _ = r '' stdSimplexBoundary d :=
        congrArg (fun A => r '' A) (h.image_eq.trans (image_id _))
  refine ⟨Q, p, T.map ∘ ρ, hp, T.isPLHomeomorphInto_comp hρ hPK, ?_, ?_⟩
  · rw [image_comp, hρ.image_eq]
  · rw [image_comp, hbd]

end Cells

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} (T : LocallyFinitePLPieceIn E 3 M U)

theorem LocallyFinitePLPieceIn.inter_subset_image_boundary_of_isPLBall
    {A B : Set E} {r : (Fin 4 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) A) (hB : IsPLBall 3 B)
    (hAK : A ⊆ T.complex.space) (hBK : B ⊆ T.complex.space)
    (hI : IsPLBall 2 (A ∩ B)) : A ∩ B ⊆ r '' stdSimplexBoundary 3 := by
  obtain ⟨s, hs⟩ := hB
  obtain ⟨q, hq⟩ := hI
  have hCA := T.isPLCellOn_image (by decide : 3 ≤ 3) hr hAK
  have hCB := T.isPLCellOn_image (by decide : 3 ≤ 3) hs hBK
  have hCI := T.isPLCellOn_image (by decide : 2 ≤ 3) hq (inter_subset_left.trans hAK)
  rw [T.bijOn.injOn.image_inter hAK hBK] at hCI
  have hbound := hCA.inter_subset_boundary_of_isPLCellOn hCB hCI
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hbound ⟨mem_image_of_mem T.map hx.1, mem_image_of_mem T.map hx.2⟩
  have hyA : y ∈ A := by
    obtain ⟨z, hz, rfl⟩ := hy
    exact hr.bijOn.mapsTo hz.1
  exact (T.bijOn.injOn (hAK hyA) (hAK hx.1) hyx) ▸ hy

open Classical in
theorem LocallyFinitePLPieceIn.inter_subset_boundaryComplex_of_isPLBall
    {A B : Set E} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : K.space = A) (hA : IsPLBall 3 A) (hB : IsPLBall 3 B)
    (hAK : A ⊆ T.complex.space) (hBK : B ⊆ T.complex.space)
    (hI : IsPLBall 2 (A ∩ B)) : A ∩ B ⊆ (boundaryComplex 3 K).space := by
  classical
  obtain ⟨r, hr⟩ := hA
  have hrK : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) K.space := hK.symm ▸ hr
  rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K hrK,
    simplexBoundary_stdVertices_space]
  exact T.inter_subset_image_boundary_of_isPLBall hr hB hAK hBK hI

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} (T : LocallyFinitePLPieceIn E 3 M U)

theorem LocallyFinitePLPieceIn.isPLBall_union_of_inter_isPLBall_two
    {A B : Set E} (hA : IsPLBall 3 A) (hB : IsPLBall 3 B)
    (hAK : A ⊆ T.complex.space) (hBK : B ⊆ T.complex.space)
    (hI : IsPLBall 2 (A ∩ B)) : IsPLBall 3 (A ∪ B) := by
  classical
  obtain ⟨K, hKfin, hKA⟩ := hA.isPolyhedron.exists_simplicialComplex
  obtain ⟨L, hLfin, hLB⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  have hIK : A ∩ B ⊆ (boundaryComplex 3 K).space :=
    T.inter_subset_boundaryComplex_of_isPLBall K hKA hA hB hAK hBK hI
  have hIL : A ∩ B ⊆ (boundaryComplex 3 L).space := by
    have h := T.inter_subset_boundaryComplex_of_isPLBall L hLB hB hA hBK hAK
      (show IsPLBall 2 (B ∩ A) by simpa only [inter_comm] using hI)
    simpa only [inter_comm] using h
  rw [← hKA, ← hLB] at hI hIK hIL ⊢
  exact isPLBall_union_of_boundary_disk K L (hKA.symm ▸ hA) (hLB.symm ▸ hB) hI hIK hIL

theorem LocallyFinitePLPieceIn.isPLBall_union_iUnion_of_disk_intersections
    {ι : Type*} {R : Set E} (hR : IsPLBall 3 R)
    (s : Finset ι) (A : ι → Set E) (hRK : R ⊆ T.complex.space)
    (hA : ∀ i ∈ s, IsPLBall 3 (A i)) (hAK : ∀ i ∈ s, A i ⊆ T.complex.space)
    (hAR : ∀ i ∈ s, IsPLBall 2 (A i ∩ R))
    (hAA : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (A i ∩ A j).Nonempty → IsPLBall 2 (A i ∩ A j))
    (hARA : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (A i ∩ A j).Nonempty → IsPLBall 1 ((A i ∩ R) ∩ A j))
    (htriple : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s,
      i ≠ j → i ≠ k → j ≠ k → (A i ∩ A j) ∩ A k = ∅) :
    IsPLBall 3 (R ∪ ⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hR
  | @insert i s hi ih =>
    have hm (j : ι) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have hi' : i ∈ insert i s := Finset.mem_insert_self _ _
    have hij (j : ι) (hj : j ∈ s) : i ≠ j := fun h => hi (h.symm ▸ hj)
    have hprev := ih (fun j hj => hA j (hm j hj)) (fun j hj => hAK j (hm j hj))
      (fun j hj => hAR j (hm j hj))
      (fun j hj k hk hne => hAA j (hm j hj) k (hm k hk) hne)
      (fun j hj k hk hne => hARA j (hm j hj) k (hm k hk) hne)
      (fun j hj k hk l hl hjk hjl hkl =>
        htriple j (hm j hj) k (hm k hk) l (hm l hl) hjk hjl hkl)
    have hprevK : (R ∪ ⋃ j ∈ s, A j) ⊆ T.complex.space :=
      union_subset hRK (iUnion₂_subset fun j hj => hAK j (hm j hj))
    obtain ⟨K, hKfin, hKA⟩ := (hA i hi').isPolyhedron.exists_simplicialComplex
    let _ : Finite K.faces := hKfin.to_subtype
    let L := boundaryComplex 3 K
    let _ : Finite L.faces := (boundaryComplex_faces_finite 3 K).to_subtype
    have hLSphere : IsPLSphere 2 L.space :=
      isPLSphere_boundaryComplex_space_of_isPLBall K (hKA.symm ▸ hA i hi')
    have hL : IsCombinatorialManifoldWithBoundary 2 L :=
      (IsPLSphere.isCombinatorialManifold (n := 1) hLSphere).isCombinatorialManifoldWithBoundary
    have hPL : A i ∩ R ⊆ L.space :=
      T.inter_subset_boundaryComplex_of_isPLBall K hKA (hA i hi') hR (hAK i hi') hRK
        (hAR i hi')
    let D : ι → Set E := fun j => A i ∩ A j
    let d := s.filter fun j => (D j).Nonempty
    have hd (j : ι) (hj : j ∈ d) : j ∈ s ∧ (D j).Nonempty := Finset.mem_filter.mp hj
    have hD (j : ι) (hj : j ∈ d) : IsPLBall 2 (D j) :=
      hAA i hi' j (hm j (hd j hj).1) (hij j (hd j hj).1) (hd j hj).2
    have hDL (j : ι) (hj : j ∈ d) : D j ⊆ L.space :=
      T.inter_subset_boundaryComplex_of_isPLBall K hKA (hA i hi')
        (hA j (hm j (hd j hj).1)) (hAK i hi') (hAK j (hm j (hd j hj).1)) (hD j hj)
    have hPD (j : ι) (hj : j ∈ d) : IsPLBall 1 ((A i ∩ R) ∩ D j) := by
      have heq : (A i ∩ R) ∩ D j = (A i ∩ R) ∩ A j := by
        ext x
        simp only [D, mem_inter_iff]
        tauto
      rw [heq]
      exact hARA i hi' j (hm j (hd j hj).1) (hij j (hd j hj).1) (hd j hj).2
    have hdis (j : ι) (hj : j ∈ d) (k : ι) (hk : k ∈ d) (hjk : j ≠ k) :
        Disjoint (D j) (D k) := by
      apply disjoint_left.mpr
      intro x hxj hxk
      exact (eq_empty_iff_forall_notMem.mp
        (htriple i hi' j (hm j (hd j hj).1) k (hm k (hd k hk).1)
          (hij j (hd j hj).1) (hij k (hd k hk).1) hjk)) x ⟨hxj, hxk.2⟩
    have hattach := hL.isPLBall_union_iUnion_of_pairwiseDisjoint_in_surface
      (hAR i hi') hPL d D hD hDL hPD hdis
    have hDU : (⋃ j ∈ d, D j) = ⋃ j ∈ s, D j := by
      ext x
      constructor
      · rintro hx
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨j, (hd j hj).1, hxj⟩
      · rintro hx
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, x, hxj⟩, hxj⟩
    rw [hDU] at hattach
    have hmeet : IsPLBall 2 (A i ∩ (R ∪ ⋃ j ∈ s, A j)) := by
      simpa only [inter_union_distrib_left, inter_iUnion, D] using hattach
    have hball := T.isPLBall_union_of_inter_isPLBall_two (hA i hi') hprev
      (hAK i hi') hprevK hmeet
    simpa only [Finset.set_biUnion_insert, union_assoc, union_left_comm, union_comm] using hball

end DifferentialGeometry.Topology.PiecewiseLinear
