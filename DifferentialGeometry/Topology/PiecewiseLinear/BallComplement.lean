/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexComplement
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskComplement

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsPLBall.isPLSphere_frontier_of_finrank [FiniteDimensional ℝ E] {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {P : Set E} (hP : IsPLBall (n + 1) P) :
    IsPLSphere n (frontier P) := by
  classical
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall (n + 1) K.space := hKP.symm ▸ hP
  rw [← hKP, frontier_space_eq_boundaryComplex_space_of_finrank hdim K
    hK.isCombinatorialManifoldWithBoundary]
  exact isPLSphere_boundaryComplex_space_of_isPLBall K hK

theorem IsPolyhedron.sdiff_interior_of_isPLBall_of_finrank [FiniteDimensional ℝ E] {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {P D : Set E} (hP : IsPolyhedron P)
    (hD : IsPLBall (n + 1) D) : IsPolyhedron (P \ interior D) := by
  have heq : P \ interior D = closure (P \ D) ∪ (P ∩ frontier D) := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxD : x ∈ D
      · exact Or.inr ⟨hx.1, subset_closure hxD, hx.2⟩
      · exact Or.inl (subset_closure ⟨hx.1, hxD⟩)
    · refine union_subset ?_ (fun _ hx => ⟨hx.1, hx.2.2⟩)
      exact closure_minimal (fun _ hx => ⟨hx.1, fun h => hx.2 (interior_subset h)⟩)
        (hP.isClosed.sdiff isOpen_interior)
  rw [heq]
  exact (hP.closure_sdiff hD.isPolyhedron).union
    (hP.inter (hD.isPLSphere_frontier_of_finrank hdim).isPolyhedron)

theorem IsPolyhedron.sdiff_interior_of_isPLBall {n : ℕ}
    {P D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hP : IsPolyhedron P)
    (hD : IsPLBall (n + 1) D) : IsPolyhedron (P \ interior D) := by
  simpa using IsPolyhedron.sdiff_interior_of_isPLBall_of_finrank (n := n) (by simp) hP hD

theorem IsPolyhedron.sdiff_iUnion_interior_of_isPLBall_of_finrank [FiniteDimensional ℝ E]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) {ι : Type*} [Finite ι]
    {P : Set E} {D : ι → Set E} (hP : IsPolyhedron P)
    (hD : ∀ i, IsPLBall (n + 1) (D i)) : IsPolyhedron (P \ ⋃ i, interior (D i)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hind : ∀ s : Finset ι, IsPolyhedron (P \ ⋃ i ∈ s, interior (D i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hP
    | @insert i s hi ih =>
      rw [Finset.set_biUnion_insert]
      convert ih.sdiff_interior_of_isPLBall_of_finrank (n := n) hdim (hD i) using 1
      ext x
      simp only [mem_sdiff, mem_union]
      tauto
  simpa only [Finset.mem_univ, iUnion_true] using hind Finset.univ

theorem IsPLBall.of_isPLSphere_union_isPLBall [FiniteDimensional ℝ E]
    {A D S : Set E} (hD : IsPLBall 2 D) (hS : IsPLSphere 2 S) (hDS : D ⊆ S)
    (hA : IsClosed A) (hUnion : S = A ∪ D)
    (hAD : A ∩ D = D ∩ closure (S \ D)) : IsPLBall 2 A := by
  have hsub : closure (S \ D) ⊆ A := by
    refine closure_minimal ?_ hA
    intro x hx
    rw [hUnion] at hx
    exact hx.1.resolve_right hx.2
  have hAeq : A = closure (S \ D) := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxD : x ∈ D
      · have hxAD : x ∈ A ∩ D := ⟨hx, hxD⟩
        rw [hAD] at hxAD
        exact hxAD.2
      · exact subset_closure ⟨by rw [hUnion]; exact Or.inl hx, hxD⟩
    · exact hsub
  rw [hAeq]
  exact hS.isPLBall_closure_sdiff hD hDS

end DifferentialGeometry.Topology.PiecewiseLinear
