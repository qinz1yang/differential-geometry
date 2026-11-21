/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarSchoenflies
public import DifferentialGeometry.Topology.PlanarJordan.ArcDiskNeighborhood

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Schoenflies

open Classical in
theorem isPLSphere_one_of_isJordanCurve_of_isPolygonal {J : Set Plane}
    (hJ : IsJordanCurve J) (hpoly : IsPolygonal J) : IsPLSphere 1 J := by
  obtain ⟨m, P, hP⟩ := exists_closedPolygon hJ hpoly
  let Q : LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle := {
    n := m + 3
    three_le := by omega
    vertex := P.vertex
    adjacent_ne := P.vertex_ne
    consecutive_inter := by
      intro i
      have hc := P.corner (i + 1)
      simp only [add_sub_cancel_right, add_assoc, one_add_one_eq_two] at hc
      have hdet : Plane.det (P.vertex (i + 1) - P.vertex i)
          (P.vertex (i + 2) - P.vertex (i + 1)) ≠ 0 := by
        intro hzero
        apply hc
        calc
          Plane.det (P.vertex i - P.vertex (i + 1)) (P.vertex (i + 2) - P.vertex (i + 1)) =
              -Plane.det (P.vertex (i + 1) - P.vertex i) (P.vertex (i + 2) - P.vertex (i + 1)) := by
            simp only [Plane.det, Plane.sub_apply]
            ring
          _ = 0 := by rw [hzero, neg_zero]
      exact Subset.antisymm (segment_inter_shared hdet)
        (singleton_subset_iff.mpr ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
    nonadjacent_disjoint := by
      intro i j hij hprev hnext
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hi := P.edges_meet i j hij hx
      have hj := P.edges_meet j i hij.symm ⟨hx.2, hx.1⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hi hj
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact hij (P.vertex_inj (hi.symm.trans hj))
      · exact hprev (P.vertex_inj (hi.symm.trans hj))
      · exact hnext (P.vertex_inj (hi.symm.trans hj)).symm
      · exact hij (add_right_cancel (P.vertex_inj (hi.symm.trans hj))) }
  have hcarrier : Q.carrier = J := hP
  exact hcarrier ▸ isPLSphere_one_carrier Q

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_isPLBall_neighborhood_of_isArc_aux {A U : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : Schoenflies.IsArc A) (hU : U ∈ 𝓝ˢ A) :
    ∃ D : Set (EuclideanSpace ℝ (Fin 2)), IsPLBall 2 D ∧ A ⊆ interior D ∧ D ⊆ U := by
  obtain ⟨J, hJ, hpoly, hAJ, hJU⟩ :=
    PlanarJordan.exists_polygonal_jordan_neighborhood_of_isArc hA hU
  refine ⟨closure (Schoenflies.inside J),
    isPLBall_closure_inside_of_isPLSphere_one
      (isPLSphere_one_of_isJordanCurve_of_isPolygonal hJ hpoly), ?_, hJU⟩
  intro x hx
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((Schoenflies.jordan_curve_theorem hJ).isOpen_inside.mem_nhds (hAJ hx)) subset_closure)

open Classical in
theorem exists_pairwise_disjoint_isPLBall_neighborhoods_of_isArc
    {ι : Type*} [Finite ι] (A U : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hA : ∀ i, Schoenflies.IsArc (A i)) (hU : ∀ i, U i ∈ 𝓝ˢ (A i))
    (hdis : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ D : ι → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsPLBall 2 (D i) ∧ A i ⊆ interior (D i) ∧ D i ⊆ U i) ∧
      Pairwise fun i j => Disjoint (D i) (D j) := by
  have hfilters : Pairwise fun i j => Disjoint (𝓝ˢ (A i)) (𝓝ˢ (A j)) := by
    intro i j hij
    exact separatedNhds_iff_disjoint.mp (SeparatedNhds.of_isCompact_isCompact_isClosed
      (hA i).isCompact (hA j).isCompact (hA j).isClosed (hdis hij))
  obtain ⟨V, hV, hVdis⟩ := hfilters.exists_mem_filter_of_disjoint
  have hlocal (i : ι) := exists_isPLBall_neighborhood_of_isArc_aux (hA i)
    (Filter.inter_mem (hU i) (hV i))
  choose D hD hAD hDU using hlocal
  exact ⟨D, fun i => ⟨hD i, hAD i, (hDU i).trans inter_subset_left⟩,
    fun i j hij => (hVdis hij).mono ((hDU i).trans inter_subset_right)
      ((hDU j).trans inter_subset_right)⟩

theorem exists_isPLBall_neighborhood_of_isArc {A U : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : Schoenflies.IsArc A) (hU : U ∈ 𝓝ˢ A) :
    ∃ D : Set (EuclideanSpace ℝ (Fin 2)), IsPLBall 2 D ∧ A ⊆ interior D ∧ D ⊆ U := by
  obtain ⟨D, hD, -⟩ :=
    exists_pairwise_disjoint_isPLBall_neighborhoods_of_isArc (ι := Unit)
      (fun _ => A) (fun _ => U) (fun _ => hA) (fun _ => hU)
      (by intro i j hij; exact (hij (Subsingleton.elim i j)).elim)
  exact ⟨D (), (hD ()).1, (hD ()).2.1, (hD ()).2.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
