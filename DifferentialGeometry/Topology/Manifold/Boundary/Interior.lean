module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import DifferentialGeometry.Topology.Manifold.OpenSubtype

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.Manifold

theorem extChartAt_coord_eq_zero_of_isBoundaryPoint {m : ℕ} [NeZero m] {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace m) X] {q : X}
    (hq : (𝓡∂ m).IsBoundaryPoint q) : extChartAt (𝓡∂ m) q q 0 = 0 := by
  have h := hq
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace] at h
  exact h.symm

theorem extChartAt_coord_pos_of_isInteriorPoint {m : ℕ} [NeZero m] {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace m) X] {q : X}
    (hq : (𝓡∂ m).IsInteriorPoint q) : 0 < extChartAt (𝓡∂ m) q q 0 := by
  have h := hq
  rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace] at h
  exact h

theorem exists_local_defining_of_frontier_subtype {B : Type u} [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B] (C : Set B)
    (h : ∀ c ∈ frontier C, ∃ U : TopologicalSpace.Opens B, c ∈ U ∧
      ∃ φ : B → ℝ, ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧
        mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧ C ∩ U = {c' | c' ∈ U ∧ 0 ≤ φ c'}) :
    ∀ c ∈ frontier (Subtype.val ⁻¹' C : Set (⊤ : TopologicalSpace.Opens B)),
      ∃ U : TopologicalSpace.Opens (⊤ : TopologicalSpace.Opens B), c ∈ U ∧
        ∃ φ : (⊤ : TopologicalSpace.Opens B) → ℝ, ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧
          mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧
          (Subtype.val ⁻¹' C : Set (⊤ : TopologicalSpace.Opens B)) ∩ U =
            {c' | c' ∈ U ∧ 0 ≤ φ c'} := by
  intro c hc
  have hopen : IsOpenMap (Subtype.val : (⊤ : TopologicalSpace.Opens B) → B) :=
    (⊤ : TopologicalSpace.Opens B).isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  have hfr : c.1 ∈ frontier C := by
    have h' := hopen.preimage_frontier_eq_frontier_preimage continuous_subtype_val C
    exact (h' ▸ hc : c ∈ Subtype.val ⁻¹' frontier C)
  obtain ⟨U, hcU, φ, hφ, hφ0, hφd, hφeq⟩ := h c.1 hfr
  refine ⟨⟨Subtype.val ⁻¹' (U : Set B), U.isOpen.preimage continuous_subtype_val⟩, hcU,
    fun c' => φ c'.1, ?_, hφ0, ?_, ?_⟩
  · exact hφ.comp contMDiff_subtype_val.contMDiffOn (fun c' hc' => hc')
  · rw [DifferentialGeometry.mfderiv_restrict_open (I := 𝓡 1) (J := 𝓘(ℝ, ℝ)) φ ⊤ c]
    exact hφd
  · ext c'
    exact Set.ext_iff.1 hφeq c'.1

end DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Topology

theorem mem_interior_of_isLocalDiffeomorphAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [BoundarylessManifold I M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J ∞ f x) : f x ∈ J.interior N :=
  (hf.isInteriorPoint_iff (by simp)).mp BoundarylessManifold.isInteriorPoint

theorem mem_interior_of_not_mem_boundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M}
    (hx : x ∉ I.boundary M) : x ∈ I.interior M := by
  change I.IsInteriorPoint x
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  exact hx

theorem mem_interior_of_boundary_eq_empty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (h : I.boundary M = ∅) (x : M) : x ∈ I.interior M := by
  rw [← ModelWithCorners.compl_boundary, h]
  exact Set.notMem_empty x

end DifferentialGeometry.Topology
