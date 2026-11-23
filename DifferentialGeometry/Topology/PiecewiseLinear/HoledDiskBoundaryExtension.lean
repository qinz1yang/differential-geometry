/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Order.Filter.Finite
public import DifferentialGeometry.Topology.PiecewiseLinear.BallComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleAnnulusOrientation
public import DifferentialGeometry.Topology.PiecewiseLinear.DisjointGluing
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBoundaryTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarDiskFamilyMove
public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarOuterCollar

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem exists_boundary_collars_holed_disk
    {ι : Type*} [Finite ι] {D : Set Plane} {H : ι → Set Plane}
    (hD : IsPLBall 2 D) (hH : ∀ i, IsPLBall 2 (H i))
    (hHD : ∀ i, H i ⊆ interior D)
    (hdis : Pairwise fun i j => Disjoint (H i) (H j)) :
    let J : Option ι → Set Plane := fun i => Option.elim i (frontier D) (fun j => frontier (H j))
    ∃ (A : Option ι → Set Plane) (B : Set Plane) (ρ : Option ι → Plane × ℝ → Plane),
      IsPolyhedron B ∧ (D \ ⋃ i, interior (H i)) = B ∪ ⋃ i, A i ∧
      (∀ i, IsPLHomeomorphOn (ρ i) (J i ×ˢ Icc (0 : ℝ) 1) (A i)) ∧
      (∀ i x, x ∈ J i → ρ i (x, 1) = x) ∧
      (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      ∀ i, A i ∩ B ⊆ ρ i '' (J i ×ˢ ({0} : Set ℝ)) := by
  classical
  let J : Option ι → Set Plane := fun i => Option.elim i (frontier D) (fun j => frontier (H j))
  let P := D \ ⋃ i, interior (H i)
  let C : Option ι → Set Plane := fun i => Option.elim i (interior D)ᶜ H
  have hC : ∀ i, IsClosed (C i) := by
    rintro (_ | i)
    · exact isOpen_interior.isClosed_compl
    · exact (hH i).isPolyhedron.isClosed
  have hCd : Pairwise fun i j => Disjoint (C i) (C j) := by
    rintro (_ | i) (_ | j) hne
    · exact (hne rfl).elim
    · exact disjoint_left.mpr fun x hx hy => hx (hHD j hy)
    · exact disjoint_left.mpr fun x hx hy => hy (hHD i hx)
    · exact hdis (fun hij => hne (congrArg some hij))
  have hfilters : Pairwise fun i j => Disjoint (𝓝ˢ (C i)) (𝓝ˢ (C j)) :=
    fun i j hij => disjoint_nhdsSet_nhdsSet (hC i) (hC j) (hCd hij)
  obtain ⟨V, hV, hVdis⟩ := hfilters.exists_mem_filter_of_disjoint
  let U := fun i => interior (V i)
  have hU (i : Option ι) : IsOpen (U i) := isOpen_interior
  have hCU (i : Option ι) : C i ⊆ U i := subset_interior_iff_mem_nhdsSet.mpr (hV i)
  have hUdis : Pairwise fun i j => Disjoint (U i) (U j) :=
    fun i j hij => (hVdis hij).mono interior_subset interior_subset
  have hJC (i : Option ι) : J i ⊆ C i := by
    cases i with
    | none => exact fun _ hx => hx.2
    | some i => exact (hH i).isPolyhedron.isClosed.frontier_subset
  let Q : Option ι → Set Plane := fun i => Option.elim i D (fun j => D \ interior (H j))
  have hlocal (i : Option ι) : ∃ (A R : Set Plane) (ρ : Plane × ℝ → Plane),
      IsPolyhedron A ∧ IsPolyhedron R ∧ A ⊆ U i ∧ Q i = R ∪ A ∧
      IsPLHomeomorphOn ρ (J i ×ˢ Icc (0 : ℝ) 1) A ∧
      (∀ x ∈ J i, ρ (x, 1) = x) ∧
      A ∩ R = ρ '' (J i ×ˢ ({0} : Set ℝ)) := by
    cases i with
    | none =>
      obtain ⟨r, hr⟩ := id hD
      have hUn : U none ∈ 𝓝ˢ[D] (r '' stdSimplexBoundary 2) := by
        rw [hr.image_stdSimplexBoundary]
        exact mem_nhdsSetWithin.mpr
          ⟨U none, hU none, (hJC none).trans (hCU none), inter_subset_left⟩
      obtain ⟨A, R, ρ, hA, hR, hAU, hcover, hρ, hfix, hmeet, -, -⟩ :=
        hr.exists_disk_boundary_collar hUn
      rw [hr.image_stdSimplexBoundary] at hρ hfix hmeet
      exact ⟨A, R, ρ, hA, hR.isPolyhedron, hAU, hcover, hρ, hfix, hmeet⟩
    | some i =>
      obtain ⟨A, R, ρ, hA, hR, hAU, hcover, hρ, hfix, hmeet, -⟩ :=
        hD.exists_outer_boundary_collar (hH i) (hHD i) (hU (some i))
          ((hJC (some i)).trans (hCU (some i)))
      exact ⟨A, R, ρ, hA, hR, hAU.trans inter_subset_left, hcover, hρ, hfix, hmeet⟩
  choose A R ρ hA hR hAU hcover hρ hfix hmeet using hlocal
  have hPQ (i : Option ι) : P ⊆ Q i := by
    cases i with
    | none => exact sdiff_subset
    | some i => exact fun x hx => ⟨hx.1, fun hi => hx.2 (mem_iUnion.mpr ⟨i, hi⟩)⟩
  have hAP (i : Option ι) : A i ⊆ P := by
    intro x hx
    have hxQ : x ∈ Q i := (hcover i).symm ▸ Or.inr hx
    refine ⟨?_, ?_⟩
    · cases i with
      | none => exact hxQ
      | some i => exact hxQ.1
    · intro hxhole
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxhole
      by_cases hij : i = some j
      · subst i
        exact hxQ.2 hj
      · exact disjoint_left.mp (hUdis hij) (hAU i hx)
          (hCU (some j) (interior_subset hj))
  have hAdis : Pairwise fun i j => Disjoint (A i) (A j) :=
    fun i j hij => (hUdis hij).mono (hAU i) (hAU j)
  have hP : IsPolyhedron P :=
    hD.isPolyhedron.sdiff_iUnion_interior_of_isPLBall_of_finrank (n := 1) (by simp) hH
  let B := closure (P \ ⋃ i, A i)
  have hB : IsPolyhedron B := hP.closure_sdiff (IsPolyhedron.iUnion hA)
  have hBP : B ⊆ P := closure_minimal sdiff_subset hP.isClosed
  have hBR (i : Option ι) : B ⊆ R i := by
    apply closure_minimal _ (hR i).isClosed
    rintro x ⟨hxP, hxA⟩
    exact ((hcover i) ▸ hPQ i hxP).resolve_right fun hi => hxA (mem_iUnion.mpr ⟨i, hi⟩)
  have hPcover : P = B ∪ ⋃ i, A i := by
    apply Subset.antisymm ?_ (union_subset hBP (iUnion_subset hAP))
    intro x hx
    by_cases hxA : x ∈ ⋃ i, A i
    · exact Or.inr hxA
    · exact Or.inl (subset_closure ⟨hx, hxA⟩)
  refine ⟨A, B, ρ, hB, hPcover, hρ, hfix, hAdis, ?_⟩
  intro i x hx
  exact (hmeet i).subset ⟨hx.1, hBR i hx.2⟩

theorem exists_isPLHomeomorphOn_holed_disk_of_positive_boundary_maps
    {ι : Type*} [Finite ι] {D : Set Plane} {H : ι → Set Plane}
    (hD : IsPLBall 2 D) (hH : ∀ i, IsPLBall 2 (H i))
    (hHD : ∀ i, H i ⊆ interior D)
    (hdis : Pairwise fun i j => Disjoint (H i) (H j))
    {u : Option ι → Plane → Plane}
    (hu : ∀ i, IsPLHomeomorphOn (u i)
      (Option.elim i (frontier D) (fun j => frontier (H j)))
      (Option.elim i (frontier D) (fun j => frontier (H j))))
    (hpos : ∀ i, IsPLCirclePositive
      (Option.elim i (frontier D) (fun j => frontier (H j))) (u i)) :
    ∃ g : Plane → Plane,
      IsPLHomeomorphOn g (D \ ⋃ i, interior (H i)) (D \ ⋃ i, interior (H i)) ∧
      ∀ i, EqOn g (u i) (Option.elim i (frontier D) (fun j => frontier (H j))) := by
  let J : Option ι → Set Plane := fun i => Option.elim i (frontier D) (fun j => frontier (H j))
  have hJ : ∀ i, IsPLSphere 1 (J i) := by
    rintro (_ | i)
    · exact hD.isPLSphere_frontier
    · exact (hH i).isPLSphere_frontier
  obtain ⟨A, B, ρ, hB, hcover, hρ, hfix, hAdis, hmeet⟩ :=
    exists_boundary_collars_holed_disk hD hH hHD hdis
  obtain ⟨g, hg, -, -, hgu, -⟩ :=
    exists_isPLHomeomorphOn_of_circle_collars hJ hB hρ hAdis hmeet hu hpos
  refine ⟨g, hcover.symm ▸ hg, ?_⟩
  intro i x hx
  have h := hgu i x hx
  rw [hfix i x hx, hfix i (u i x) ((hu i).bijOn.mapsTo hx)] at h
  exact h

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem isPLCirclePositive_of_eqOn {S : Set Plane} {u v : Plane → Plane}
    (hu : IsPLCirclePositive S u) (hvu : EqOn v u S) : IsPLCirclePositive S v := by
  obtain ⟨c, hc, hcb, hcu⟩ := hu
  refine ⟨c, hc, hcb, hcu.congr fun t => ?_⟩
  change Function.invFunOn c univ (v (c t)) = Function.invFunOn c univ (u (c t))
  rw [hvu (hcb.mapsTo (mem_univ t))]

private theorem invFunOn_eqOn_image_of_subset {D A : Set Plane} {f : Plane → Plane}
    (hf : InjOn f D) (hAD : A ⊆ D) :
    EqOn (Function.invFunOn f D) (Function.invFunOn f A) (f '' A) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [hf.leftInvOn_invFunOn (hAD hx), (hf.mono hAD).leftInvOn_invFunOn hx]

theorem IsPLHomeomorphOn.exists_holed_disk_extension_of_positive_boundary_corrections
    {ι : Type*} [Finite ι] {D D' : Set Plane} {A B : ι → Set Plane}
    {f : Plane → Plane} {ψ : ι → Plane → Plane}
    (hf : IsPLHomeomorphOn f D D') (hD : IsPLBall 2 D) (hD' : IsPLBall 2 D')
    (hA : ∀ i, IsPLBall 2 (A i)) (hB : ∀ i, IsPLBall 2 (B i))
    (hAD : ∀ i, A i ⊆ D) (hBD : ∀ i, B i ⊆ interior D')
    (hBdis : Pairwise fun i j => Disjoint (B i) (B j))
    (hmatch : ∀ i, f '' A i = B i)
    (hψ : ∀ i, IsPLHomeomorphOn (ψ i) (frontier (A i)) (frontier (B i)))
    (hpos : ∀ i, IsPLCirclePositive (frontier (B i)) (ψ i ∘ Function.invFunOn f D)) :
    ∃ g : Plane → Plane,
      IsPLHomeomorphOn g (D \ ⋃ i, interior (A i)) (D' \ ⋃ i, interior (B i)) ∧
      EqOn g f (frontier D) ∧ ∀ i, EqOn g (ψ i) (frontier (A i)) := by
  have hfi (i : ι) : IsPLHomeomorphOn f (A i) (B i) := by
    rw [← hmatch i]
    exact hf.restrict (hA i).isPolyhedron (hAD i)
  have hfront (i : ι) : f '' frontier (A i) = frontier (B i) :=
    (hfi i).image_frontier rfl (hA i).isPolyhedron.isClosed (hB i).isPolyhedron.isClosed
  have hfinv (i : ι) :
      IsPLHomeomorphOn (Function.invFunOn f D) (frontier (B i)) (frontier (A i)) := by
    have himage : Function.invFunOn f D '' frontier (B i) = frontier (A i) := by
      rw [← hfront i]
      exact hf.bijOn.injOn.invFunOn_image ((hA i).isPolyhedron.isClosed.frontier_subset.trans
        (hAD i))
    have h := hf.symm.restrict (hB i).isPLSphere_frontier.isPolyhedron
      ((hB i).isPolyhedron.isClosed.frontier_subset.trans ((hBD i).trans interior_subset))
    rwa [himage] at h
  let u : Option ι → Plane → Plane :=
    fun i => Option.elim i id (fun j => ψ j ∘ Function.invFunOn f D)
  have hu : ∀ i, IsPLHomeomorphOn (u i)
      (Option.elim i (frontier D') (fun j => frontier (B j)))
      (Option.elim i (frontier D') (fun j => frontier (B j))) := by
    rintro (_ | i)
    · exact hD'.isPLSphere_frontier.isPolyhedron.isPLHomeomorphOn_id
    · exact (hfinv i).trans (hψ i)
  have hupos : ∀ i, IsPLCirclePositive
      (Option.elim i (frontier D') (fun j => frontier (B j))) (u i) := by
    rintro (_ | i)
    · exact isPLCirclePositive_id hD'.isPLSphere_frontier
    · exact hpos i
  obtain ⟨q, hq, hqbd⟩ :=
    exists_isPLHomeomorphOn_holed_disk_of_positive_boundary_maps hD' hB hBD hBdis hu hupos
  have hinner : f '' (⋃ i, interior (A i)) = ⋃ i, interior (B i) := by
    rw [image_iUnion]
    congr 1
    funext i
    exact (hfi i).image_interior rfl
  have himage : f '' (D \ ⋃ i, interior (A i)) = D' \ ⋃ i, interior (B i) := by
    rw [hf.bijOn.injOn.image_sdiff_subset
      (iUnion_subset fun i => interior_subset.trans (hAD i)), hf.image_eq, hinner]
  have hholes := hf.restrict
    (hD.isPolyhedron.sdiff_iUnion_interior_of_isPLBall_of_finrank (n := 1) (by simp) hA)
    sdiff_subset
  rw [himage] at hholes
  refine ⟨q ∘ f, hholes.trans hq, ?_, ?_⟩
  · intro x hx
    have hfx : f x ∈ frontier D' :=
      (hf.image_frontier rfl hD.isPolyhedron.isClosed hD'.isPolyhedron.isClosed).subset
        ⟨x, hx, rfl⟩
    exact hqbd none hfx
  · intro i x hx
    change q (f x) = ψ i x
    rw [hqbd (some i) ((hfront i).subset ⟨x, hx, rfl⟩)]
    change ψ i (Function.invFunOn f D (f x)) = ψ i x
    rw [hf.bijOn.invOn_invFunOn.1 (hAD i ((hA i).isPolyhedron.isClosed.frontier_subset hx))]

theorem exists_isPLHomeomorphOn_holed_disk_with_boundary_extension
    {ι : Type*} [Finite ι] {D D' : Set Plane} {A B : ι → Set Plane} {φ : Plane → Plane}
    (hD : IsPLBall 2 D) (hD' : IsPLBall 2 D')
    (hA : ∀ i, IsPLBall 2 (A i)) (hB : ∀ i, IsPLBall 2 (B i))
    (hAD : ∀ i, A i ⊆ interior D) (hBD : ∀ i, B i ⊆ interior D')
    (hAdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hBdis : Pairwise fun i j => Disjoint (B i) (B j))
    (hφ : IsPLHomeomorphOn φ (frontier D) (frontier D')) :
    ∃ f : Plane → Plane, IsPLHomeomorphOn f D D' ∧ EqOn f φ (frontier D) ∧
      (∀ i, f '' A i = B i) ∧
      ∀ ψ : ι → Plane → Plane,
        (∀ i, IsPLHomeomorphOn (ψ i) (frontier (A i)) (frontier (B i))) →
        (∀ i, IsPLCirclePositive (frontier (B i))
          (ψ i ∘ Function.invFunOn f (frontier (A i)))) →
        ∃ g : Plane → Plane,
          IsPLHomeomorphOn g (D \ ⋃ i, interior (A i)) (D' \ ⋃ i, interior (B i)) ∧
          EqOn g φ (frontier D) ∧ ∀ i, EqOn g (ψ i) (frontier (A i)) := by
  obtain ⟨f, hf, -, hfφ, hmatch⟩ :=
    exists_isPLHomeomorphOn_holed_disk_eqOn_outer_boundary
      hD hD' hA hB hAD hBD hAdis hBdis hφ
  refine ⟨f, hf, hfφ, fun i => (hmatch i).1, ?_⟩
  intro ψ hψ hpos
  have hcorrection (i : ι) :
      IsPLCirclePositive (frontier (B i)) (ψ i ∘ Function.invFunOn f D) := by
    apply isPLCirclePositive_of_eqOn (hpos i)
    intro y hy
    have hsub : frontier (A i) ⊆ D :=
      (hA i).isPolyhedron.isClosed.frontier_subset.trans ((hAD i).trans interior_subset)
    have hinv := invFunOn_eqOn_image_of_subset hf.bijOn.injOn hsub
    change ψ i (Function.invFunOn f D y) = ψ i (Function.invFunOn f (frontier (A i)) y)
    rw [hinv ((hmatch i).2.symm ▸ hy)]
  obtain ⟨g, hg, hgf, hgψ⟩ := hf.exists_holed_disk_extension_of_positive_boundary_corrections
    hD hD' hA hB (fun i => (hAD i).trans interior_subset) hBD hBdis
    (fun i => (hmatch i).1) hψ hcorrection
  exact ⟨g, hg, hgf.trans hfφ, hgψ⟩

end DifferentialGeometry.Topology.PiecewiseLinear
