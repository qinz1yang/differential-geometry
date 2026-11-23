/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Geometry.Manifold.HasGroupoid
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSubcomplexTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.LinkDimension
public import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem closure_space_sdiff_space_eq_subcomplexGeneratedBy
    (K A B : Geometry.SimplicialComplex ℝ E) [Finite A.faces]
    (hA : A.faces ⊆ K.faces) (hB : B.faces ⊆ K.faces) :
    closure (A.space \ B.space) = (subcomplexGeneratedBy A B.facesᶜ).space := by
  let R := subcomplexGeneratedBy A B.facesᶜ
  have : Finite R.faces := (subcomplexGeneratedBy_faces_finite A B.facesᶜ).to_subtype
  apply Subset.antisymm
  · apply closure_minimal ?_ (isPolyhedron_space R).isCompact.isClosed
    rintro x ⟨hxA, hxB⟩
    obtain ⟨s, hs, hxs⟩ := A.mem_space_iff.mp hxA
    have hsB : s ∉ B.faces := fun h => hxB (B.convexHull_subset_space h hxs)
    exact R.convexHull_subset_space
      ⟨s, ⟨hs, hsB⟩, Finset.Subset.rfl, A.nonempty_of_mem_faces hs⟩ hxs
  · intro x hx
    obtain ⟨s, ⟨t, ht, hst, -⟩, hxs⟩ := R.mem_space_iff.mp hx
    have hxt : x ∈ convexHull ℝ (t : Set E) := convexHull_mono (Finset.coe_subset.mpr hst) hxs
    apply closure_mono (s := Analysis.Convex.openSimplex t) ?_
      (convexHull_subset_closure_openSimplex (A.nonempty_of_mem_faces ht.1) hxt)
    intro y hy
    exact ⟨A.convexHull_subset_space ht.1 (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull t hy),
      notMem_space_of_notMem_faces hB (hA ht.1) ht.2 hy⟩

theorem closure_space_sdiff_convexHull_eq_subcomplexGeneratedBy
    (K A : Geometry.SimplicialComplex ℝ E) [Finite A.faces] (hA : A.faces ⊆ K.faces)
    {t : Finset E} (ht : t ∈ K.faces) :
    closure (A.space \ convexHull ℝ (t : Set E)) =
      (subcomplexGeneratedBy A {s | ¬s ⊆ t}).space := by
  let B := subcomplexGeneratedBy K {t}
  have hB : B.faces ⊆ K.faces := subcomplexGeneratedBy_faces_subset K {t}
  have hBspace : B.space = convexHull ℝ (t : Set E) := by
    simp [B, subcomplexGeneratedBy_space, ht]
  have hgen : subcomplexGeneratedBy A B.facesᶜ = subcomplexGeneratedBy A {s | ¬s ⊆ t} := by
    ext s
    simp only [B, subcomplexGeneratedBy, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, ⟨huA, huB⟩, hsu, hsne⟩
      refine ⟨u, ⟨huA, ?_⟩, hsu, hsne⟩
      intro hut
      exact huB ⟨t, ⟨ht, rfl⟩, hut, A.nonempty_of_mem_faces huA⟩
    · rintro ⟨u, ⟨huA, hut⟩, hsu, hsne⟩
      exact ⟨u, ⟨huA, by
        rintro ⟨v, ⟨-, rfl⟩, huv, -⟩
        exact hut huv⟩, hsu, hsne⟩
  rw [← hBspace, ← hgen]
  exact closure_space_sdiff_space_eq_subcomplexGeneratedBy K A B hA hB

protected theorem IsPolyhedron.closure_sdiff {P Q : Set E} (hP : IsPolyhedron P)
    (hQ : IsPolyhedron Q) : IsPolyhedron (closure (P \ Q)) := by
  classical
  obtain ⟨K, hKfin, hK⟩ := hP.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  obtain ⟨R, hR, hRfin, hRQ⟩ := exists_isSubdivision_restrict_space K (hP.inter hQ)
    (inter_subset_left.trans hK.ge)
  let _ : Finite R.faces := hRfin.to_subtype
  have hRspace : R.space = P := hR.space_eq.trans hK
  have hdiff : R.space \ (restrict R (P ∩ Q)).space = P \ Q := by
    rw [hRspace, hRQ]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [← hdiff, closure_space_sdiff_space_eq_subcomplexGeneratedBy R R
    (restrict R (P ∩ Q)) subset_rfl (restrict_faces_subset R _)]
  let _ : Finite (subcomplexGeneratedBy R (restrict R (P ∩ Q)).facesᶜ).faces :=
    (subcomplexGeneratedBy_faces_finite R _).to_subtype
  exact isPolyhedron_space _

theorem closure_space_sdiff_closure_sdiff_space_eq
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {n : ℕ}
    (hAK : A.faces ⊆ K.faces) (hK : ∀ t ∈ K.faces, t.card ≤ n)
    (hA : ∀ s ∈ A.faces, ∃ t ∈ A.faces, s ⊆ t ∧ t.card = n) :
    closure (K.space \ closure (K.space \ A.space)) = A.space := by
  rw [closure_space_sdiff_space_eq_subcomplexGeneratedBy K K A Subset.rfl hAK,
    closure_space_sdiff_space_eq_subcomplexGeneratedBy K K (subcomplexGeneratedBy K A.facesᶜ)
      Subset.rfl (subcomplexGeneratedBy_faces_subset K A.facesᶜ),
    subcomplexGeneratedBy_compl_compl K A hAK hK hA]

end DifferentialGeometry.Topology.PiecewiseLinear
