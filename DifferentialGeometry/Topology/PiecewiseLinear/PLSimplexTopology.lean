/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexCollapse
public import DifferentialGeometry.Topology.PiecewiseLinear.SlabFiberInterior
public import DifferentialGeometry.Topology.PiecewiseLinear.StdSimplexCone
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Geometry.Manifold.HasGroupoid
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

section SimplexSlabInterior

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem exists_lt_and_gt_of_mem_convexHull_inter_slab
    (T : Finset E) (ℓ : E →ᵃ[ℝ] ℝ) {a b : ℝ}
    (havoid : ∀ v ∈ T, ℓ v ≠ a ∧ ℓ v ≠ b)
    (hne : (convexHull ℝ (T : Set E) ∩ ℓ ⁻¹' Icc a b).Nonempty) :
    (∃ x ∈ convexHull ℝ (T : Set E), ℓ x < b) ∧
      ∃ x ∈ convexHull ℝ (T : Set E), a < ℓ x := by
  obtain ⟨p, hp, hpa, hpb⟩ := hne
  constructor
  · rcases lt_or_eq_of_le hpb with hpb | hpb
    · exact ⟨p, hp, hpb⟩
    · obtain ⟨⟨v, hv, hvb⟩, -⟩ := exists_lt_and_gt_of_mem_convexHull_fiber T ℓ
        (fun v hv => (havoid v hv).2) ⟨p, hp, hpb⟩
      exact ⟨v, subset_convexHull ℝ _ hv, hvb⟩
  · rcases lt_or_eq_of_le hpa with hpa | hpa
    · exact ⟨p, hp, hpa⟩
    · obtain ⟨-, v, hv, hav⟩ := exists_lt_and_gt_of_mem_convexHull_fiber T ℓ
        (fun v hv => (havoid v hv).1) ⟨p, hp, hpa.symm⟩
      exact ⟨v, subset_convexHull ℝ _ hv, hav⟩

theorem interior_convexHull_inter_slab_nonempty
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : T.card = Module.finrank ℝ E + 1) (ℓ : E →ᵃ[ℝ] ℝ) {a b : ℝ} (hab : a < b)
    (havoid : ∀ v ∈ T, ℓ v ≠ a ∧ ℓ v ≠ b)
    (hne : (convexHull ℝ (T : Set E) ∩ ℓ ⁻¹' Icc a b).Nonempty) :
    (interior (convexHull ℝ (T : Set E) ∩ ℓ ⁻¹' Icc a b)).Nonempty := by
  obtain ⟨hbelow, habove⟩ := exists_lt_and_gt_of_mem_convexHull_inter_slab T ℓ havoid hne
  exact interior_convexHull_inter_slab_nonempty_of_lt_of_lt T hT hcard ℓ hab hbelow habove

theorem closure_interior_convexHull_inter_slab
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : T.card = Module.finrank ℝ E + 1) (ℓ : E →ᵃ[ℝ] ℝ) {a b : ℝ} (hab : a < b)
    (havoid : ∀ v ∈ T, ℓ v ≠ a ∧ ℓ v ≠ b) :
    closure (interior (convexHull ℝ (T : Set E) ∩ ℓ ⁻¹' Icc a b)) =
      convexHull ℝ (T : Set E) ∩ ℓ ⁻¹' Icc a b := by
  by_cases hne : (convexHull ℝ (T : Set E) ∩ ℓ ⁻¹' Icc a b).Nonempty
  · have hpoly : IsHPolytope (convexHull ℝ (T : Set E) ∩ ℓ ⁻¹' Icc a b) :=
      (isHPolytope_convexHull_of_affineIndependent T hT).inter_preimage isHPolytope_Icc ℓ
    obtain ⟨hbelow, habove⟩ := exists_lt_and_gt_of_mem_convexHull_inter_slab T ℓ havoid hne
    exact (hpoly.convex.closure_interior_eq_closure_of_nonempty_interior
      (interior_convexHull_inter_slab_nonempty_of_lt_of_lt T hT hcard ℓ hab hbelow habove)).trans
          hpoly.isClosed.closure_eq
  · rw [not_nonempty_iff_eq_empty.mp hne, interior_empty, closure_empty]

theorem closure_interior_space_inter_slab
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hreg : closure (interior K.space) = K.space) (ℓ : E →ᵃ[ℝ] ℝ) {a b : ℝ} (hab : a < b)
    (havoid : ∀ v ∈ K.vertices, ℓ v ≠ a ∧ ℓ v ≠ b) :
    closure (interior (K.space ∩ ℓ ⁻¹' Icc a b)) = K.space ∩ ℓ ⁻¹' Icc a b := by
  have hclosed : IsClosed (K.space ∩ ℓ ⁻¹' Icc a b) :=
    (isPolyhedron_space K).isClosed.inter (isClosed_Icc.preimage ℓ.continuous_of_finiteDimensional)
  apply Subset.antisymm (closure_minimal interior_subset hclosed)
  rintro x ⟨hxK, hxab⟩
  obtain ⟨T, hT, hcard, hxT⟩ := exists_face_card_eq_finrank_succ_of_mem_closure K
    isOpen_interior interior_subset (hreg.symm.subset hxK)
  have hTreg := closure_interior_convexHull_inter_slab T (K.indep hT) hcard ℓ hab
    (fun v hv => havoid v (K.down_closed hT (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)))
  exact closure_mono (interior_mono (inter_subset_inter_left _ (K.convexHull_subset_space hT)))
    (hTreg.symm.subset ⟨hxT, hxab⟩)

end DifferentialGeometry.Topology.PiecewiseLinear

end SimplexSlabInterior

section SimplicialImageIn

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
theorem exists_subcomplex_space_eq_image_simplicialMap
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ F) (φ : E → F)
    (hφ : ∀ s ∈ K.faces, s.image φ ∈ L.faces) :
    ∃ A : Geometry.SimplicialComplex ℝ F, A.faces ⊆ L.faces ∧
      A.faces = simplicialImageFaces K φ ∧ A.space = simplicialMap K φ '' K.space := by
  have hsub : simplicialImageFaces K φ ⊆ L.faces := by
    rintro t ⟨s, hs, rfl⟩
    exact hφ s hs
  let A : Geometry.SimplicialComplex ℝ F :=
    { faces := simplicialImageFaces K φ
      isRelLowerSet_faces := simplicialImageFaces_isRelLowerSet K φ
      indep := fun hs => L.indep (hsub hs)
      inter_subset_convexHull := fun hs ht => L.inter_subset_convexHull (hsub hs) (hsub ht) }
  refine ⟨A, hsub, rfl, ?_⟩
  apply Subset.antisymm
  · intro y hy
    obtain ⟨t, ⟨s, hs, rfl⟩, hys⟩ := A.mem_space_iff.mp hy
    rw [← image_convexHull_simplicialMap_of_finiteDimensional K φ hs] at hys
    exact image_mono (K.convexHull_subset_space hs) hys
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
    exact A.mem_space_iff.mpr
      ⟨s.image φ, ⟨s, hs, rfl⟩, simplicialMap_mem_convexHull_image K φ hs hxs⟩

open Classical in
theorem exists_finite_subcomplex_space_eq_image_simplicialMap
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (L : Geometry.SimplicialComplex ℝ F) (φ : E → F)
    (hφ : ∀ s ∈ K.faces, s.image φ ∈ L.faces) :
    ∃ A : Geometry.SimplicialComplex ℝ F, A.faces.Finite ∧ A.faces ⊆ L.faces ∧
      A.faces = simplicialImageFaces K φ ∧ A.space = simplicialMap K φ '' K.space := by
  obtain ⟨A, hAL, hfaces, hspace⟩ := exists_subcomplex_space_eq_image_simplicialMap K L φ hφ
  refine ⟨A, ?_, hAL, hfaces, hspace⟩
  rw [hfaces]
  exact ((Set.toFinite K.faces).image (fun s => s.image φ)).subset
    (fun t ⟨s, hs, hts⟩ => ⟨s, hs, hts.symm⟩)

end DifferentialGeometry.Topology.PiecewiseLinear

end SimplicialImageIn

section StandardTriangleCoordinates

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isPLHomeomorphOn_triangle_coordinate_projection :
    IsPLHomeomorphOn (fun x : Fin 3 → ℝ => (x 1, x 2)) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} := by
  let π : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x => (x 1, x 2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ : IsPLHomeomorphOn π (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} := by
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
      (isHPolytope_stdSimplex (Fin 3)).isPolyhedron
      (isPiecewiseAffineOn_of_affine_of_isHPolytope π.toAffineMap
        (isHPolytope_stdSimplex (Fin 3)))
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun z hz => ?_⟩
    · have hsum : x 0 + x 1 + x 2 = 1 := by
        simpa only [Fin.sum_univ_three] using hx.2
      exact ⟨hx.1 1, hx.1 2, by dsimp [π]; linarith [hx.1 0]⟩
    · have h1 : x 1 = y 1 := congrArg Prod.fst hxy
      have h2 : x 2 = y 2 := congrArg Prod.snd hxy
      have hsx : x 0 + x 1 + x 2 = 1 := by
        simpa only [Fin.sum_univ_three] using hx.2
      have hsy : y 0 + y 1 + y 2 = 1 := by
        simpa only [Fin.sum_univ_three] using hy.2
      funext i
      fin_cases i
      · change x 0 = y 0
        linarith
      · exact h1
      · exact h2
    · refine ⟨![1 - z.1 - z.2, z.1, z.2], ⟨?_, ?_⟩, rfl⟩
      · intro i
        fin_cases i
        · change 0 ≤ 1 - z.1 - z.2
          linarith [hz.2.2]
        · exact hz.1
        · exact hz.2.1
      · simp only [Fin.sum_univ_three]
        change 1 - z.1 - z.2 + z.1 + z.2 = 1
        ring
  exact hπ

theorem stdCenter_mem_interior_coordinate_triangle :
    ((stdCenter 1) 1, (stdCenter 1) 2) ∈
      interior {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} := by
  have hO : IsOpen {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hsub : {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1} ⊆
      {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} :=
    fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  exact interior_maximal hsub hO (by norm_num [stdCenter])

end DifferentialGeometry.Topology.PiecewiseLinear

end StandardTriangleCoordinates

section TriangleCoordinates

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

def triangleBarycentricCoord (z : ℝ × ℝ) : Fin 3 → ℝ := ![1 - z.1 - z.2, z.2, z.1]

theorem sum_triangleBarycentricCoord (z : ℝ × ℝ) : ∑ i, triangleBarycentricCoord z i = 1 := by
  simp [triangleBarycentricCoord, Fin.sum_univ_succ]
  ring

theorem triangleBarycentricCoord_nonneg {z : ℝ × ℝ}
    (hz : 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) (i : Fin 3) :
    0 ≤ triangleBarycentricCoord z i := by
  fin_cases i <;> simp [triangleBarycentricCoord] <;> linarith [hz.1, hz.2.1, hz.2.2]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def triangleAffineMap (v : Fin 3 → E) : (ℝ × ℝ) →ᵃ[ℝ] E :=
  ((LinearMap.toSpanSingleton ℝ E (v 2 - v 0)).comp (LinearMap.fst ℝ ℝ ℝ) +
    (LinearMap.toSpanSingleton ℝ E (v 1 - v 0)).comp (LinearMap.snd ℝ ℝ ℝ)).toAffineMap +
      AffineMap.const ℝ (ℝ × ℝ) (v 0)

theorem triangleAffineMap_apply (v : Fin 3 → E) (z : ℝ × ℝ) :
    triangleAffineMap v z = z.1 • (v 2 - v 0) + z.2 • (v 1 - v 0) + v 0 := rfl

theorem triangleAffineMap_eq_affineCombination (v : Fin 3 → E) (z : ℝ × ℝ) :
    triangleAffineMap v z = Finset.univ.affineCombination ℝ v (triangleBarycentricCoord z) := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_triangleBarycentricCoord z)]
  change z.1 • (v 2 - v 0) + z.2 • (v 1 - v 0) + v 0 =
    (1 - z.1 - z.2) • v 0 + (z.2 • v 1 + (z.1 • v 2 + 0))
  module

theorem triangleAffineMap_injective {v : Fin 3 → E} (hv : AffineIndependent ℝ v) :
    Function.Injective (triangleAffineMap v) := by
  intro z w hzw
  have hcoord := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).mp hv
    (triangleBarycentricCoord z) (triangleBarycentricCoord w)
    (sum_triangleBarycentricCoord z) (sum_triangleBarycentricCoord w) (by
      rwa [← triangleAffineMap_eq_affineCombination, ← triangleAffineMap_eq_affineCombination])
  apply Prod.ext
  · simpa [triangleBarycentricCoord] using congrFun hcoord 2
  · simpa [triangleBarycentricCoord] using congrFun hcoord 1

private theorem convex_coordinate_triangle :
    Convex ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} :=
  (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear 0).inter
    ((convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0).inter
      (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear 1))

theorem triangleAffineMap_image (v : Fin 3 → E) :
    triangleAffineMap v '' {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} =
      convexHull ℝ (range v) := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rw [triangleAffineMap_eq_affineCombination,
      Finset.affineCombination_eq_linear_combination _ _ _ (sum_triangleBarycentricCoord z)]
    exact (convex_convexHull ℝ (range v)).sum_mem
      (fun i _ => triangleBarycentricCoord_nonneg hz i) (sum_triangleBarycentricCoord z)
      (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
  · apply convexHull_min ?_ (Convex.affine_image (triangleAffineMap v) convex_coordinate_triangle)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨(0, 0), by norm_num, by simp [triangleAffineMap_apply]⟩
    · exact ⟨(0, 1), by norm_num, by simp [triangleAffineMap_apply]⟩
    · exact ⟨(1, 0), by norm_num, by simp [triangleAffineMap_apply]⟩

theorem triangleAffineMap_mem_convexHull_image_iff {v : Fin 3 → E}
    (hv : AffineIndependent ℝ v) (I : Set (Fin 3)) {z : ℝ × ℝ}
    (hz : 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1) :
    triangleAffineMap v z ∈ convexHull ℝ (v '' I) ↔
      ∀ i ∉ I, triangleBarycentricCoord z i = 0 := by
  classical
  constructor
  · intro h i hi
    exact hv.eq_zero_of_affineCombination_mem_affineSpan (sum_triangleBarycentricCoord z)
      (by rw [← triangleAffineMap_eq_affineCombination]; exact convexHull_subset_affineSpan _ h)
      (Finset.mem_univ i) hi
  · intro hzero
    let B : Finset (Fin 3) := Finset.univ.filter (fun i => i ∈ I)
    have hB : ∀ i, i ∈ B ↔ i ∈ I := by simp [B]
    have hsum : ∑ i ∈ B, triangleBarycentricCoord z i = 1 := by
      calc
        (∑ i ∈ B, triangleBarycentricCoord z i) = ∑ i, triangleBarycentricCoord z i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i (fun h => hi ((hB i).mpr
              h)))
        _ = 1 := sum_triangleBarycentricCoord z
    have hcomb : ∑ i ∈ B, triangleBarycentricCoord z i • v i =
        ∑ i, triangleBarycentricCoord z i • v i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
        rw [hzero i (fun h => hi ((hB i).mpr h)), zero_smul])
    rw [triangleAffineMap_eq_affineCombination,
      Finset.affineCombination_eq_linear_combination _ _ _ (sum_triangleBarycentricCoord z), ←
          hcomb]
    exact (convex_convexHull ℝ (v '' I)).sum_mem
      (fun i _ => triangleBarycentricCoord_nonneg hz i) hsum
      (fun i hi => subset_convexHull ℝ _ ⟨i, (hB i).mp hi, rfl⟩)

theorem triangleAffineMap_mem_convexHull_image_iff_of_preserving_edges {v : Fin 3 → E}
    (hv : AffineIndependent ℝ v) (I : Set (Fin 3)) {z w : ℝ × ℝ}
    (hz : 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1)
    (hw : 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1)
    (hleft : z.1 = 0 ↔ w.1 = 0) (hbottom : z.2 = 0 ↔ w.2 = 0)
    (hright : z.1 + z.2 = 1 ↔ w.1 + w.2 = 1) :
    triangleAffineMap v z ∈ convexHull ℝ (v '' I) ↔
      triangleAffineMap v w ∈ convexHull ℝ (v '' I) := by
  rw [triangleAffineMap_mem_convexHull_image_iff hv I hz,
    triangleAffineMap_mem_convexHull_image_iff hv I hw]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  fin_cases i
  · change 1 - z.1 - z.2 = 0 ↔ 1 - w.1 - w.2 = 0
    constructor
    · intro h
      have := hright.mp (by linarith)
      linarith
    · intro h
      have := hright.mpr (by linarith)
      linarith
  · exact hbottom
  · exact hleft

end DifferentialGeometry.Topology.PiecewiseLinear

end TriangleCoordinates
