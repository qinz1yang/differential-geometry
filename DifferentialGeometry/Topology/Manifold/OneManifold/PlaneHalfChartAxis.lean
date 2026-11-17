module

public import DifferentialGeometry.Topology.Manifold.OneManifold.PlaneHalfChart
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpaceExtension

@[expose] public section

set_option autoImplicit false

open Set Function
open scoped ContDiff

noncomputable section

namespace DifferentialGeometry.Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private theorem fderiv_coord_BCF (i : Fin 2) (y : E2) :
    fderiv ℝ (fun x : E2 => x i) 0 y = y i := by
  have := (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).hasFDerivAt (x := (0 : E2))
  exact congrArg (fun L => L y) this.fderiv

private theorem injective_fderiv_id_BCF (x : E2) : Injective (fderiv ℝ (id : E2 → E2) x) := by
  have : fderiv ℝ (id : E2 → E2) x = ContinuousLinearMap.id ℝ E2 := fderiv_id
  rw [this]
  exact fun a b h => h

theorem coordinates_independent :
    Injective fun v : E2 =>
      (fderiv ℝ (fun x : E2 => x 0) 0 v, fderiv ℝ (fun x : E2 => x 1) 0 v) := by
  intro v v' h
  have h0 : ∀ y : E2, fderiv ℝ (fun x : E2 => x 0) 0 y = y 0 := fderiv_coord_BCF 0
  have h1 : ∀ y : E2, fderiv ℝ (fun x : E2 => x 1) 0 y = y 1 := fderiv_coord_BCF 1
  have hh := Prod.mk.inj h
  rw [h0, h0] at hh
  rw [h1, h1] at hh
  ext i
  fin_cases i
  · exact hh.1
  · exact hh.2

theorem exists_halfChart_axis_corner :
    ∃ (B : Set E2) (d : HalfChart B {x : E2 | x 0 = 0 ∧ x 1 ≤ 0}),
      (id (0 : E2)) ∈ d.O ∧ d.L (id (0 : E2)) + d.κ = 0 := by
  have hu : ContDiff ℝ ∞ (fun x : E2 => x 0) := DifferentialGeometry.Analysis.contDiff_euclideanSpace_apply 0
  have hw : ContDiff ℝ ∞ (fun x : E2 => x 1) := DifferentialGeometry.Analysis.contDiff_euclideanSpace_apply 1
  exact exists_halfChart_of_plane_corner (σ := (id : E2 → E2)) contDiff_id
    Topology.IsEmbedding.id injective_fderiv_id_BCF
    (Bs₀ := univ) (Oσ := univ) isOpen_univ (by simp) (subset_univ _) isOpen_univ (mem_univ _)
    hu.contDiffOn hw.contDiffOn rfl rfl coordinates_independent (fun x _ => Iff.rfl)

theorem exists_halfChart_axis_interior :
    ∃ (B : Set E2) (d : HalfChart B {x : E2 | x 0 = 0}),
      (id (0 : E2)) ∈ d.O ∧ 0 < d.L (id (0 : E2)) + d.κ := by
  have hu : ContDiff ℝ ∞ (fun x : E2 => x 0) := DifferentialGeometry.Analysis.contDiff_euclideanSpace_apply 0
  have hw : ContDiff ℝ ∞ (fun x : E2 => x 1) := DifferentialGeometry.Analysis.contDiff_euclideanSpace_apply 1
  exact exists_halfChart_of_plane_interior (σ := (id : E2 → E2)) contDiff_id
    Topology.IsEmbedding.id injective_fderiv_id_BCF
    (Bs₀ := univ) (Oσ := univ) isOpen_univ (by simp) (subset_univ _) isOpen_univ (mem_univ _)
    hu.contDiffOn hw.contDiffOn rfl rfl coordinates_independent (fun x _ => Iff.rfl)

end DifferentialGeometry.Topology
