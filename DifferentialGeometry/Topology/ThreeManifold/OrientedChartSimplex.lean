module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import DifferentialGeometry.Geometry.Bundle.TangentSpace
public import DifferentialGeometry.Topology.Manifold.Background
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

@[expose] public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

def standardThreeOrientation : Orientation ℝ ThreeSpace (Fin 3) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation

def positiveTetrahedronVertex : Fin 4 → ThreeSpace :=
  ![WithLp.toLp 2 ![-1, -1, -1], WithLp.toLp 2 ![1, 0, 0],
    WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]

def positiveTetrahedron : C(Convexity.StdSimplex ℝ (Fin 4), ThreeSpace) where
  toFun q := ∑ i : Fin 4, q.weights i • positiveTetrahedronVertex i
  continuous_toFun := continuous_finsetSum _ fun i _ =>
    (Convexity.StdSimplex.continuous_weights_apply ℝ i).smul continuous_const

theorem positiveTetrahedron_det :
    Matrix.det (fun i j : Fin 3 =>
      (positiveTetrahedronVertex j.succ - positiveTetrahedronVertex 0) i) = 4 := by
  convert Matrix.det_fin_three (fun i j : Fin 3 =>
    (positiveTetrahedronVertex j.succ - positiveTetrahedronVertex 0) i) using 1
  norm_num [positiveTetrahedronVertex, Matrix.cons_val_two, Matrix.cons_val_three]

theorem positiveTetrahedron_coordinate (q : Convexity.StdSimplex ℝ (Fin 4)) (i : Fin 3) :
    positiveTetrahedron q i = q.weights i.succ - q.weights 0 := by
  fin_cases i <;>
    simp [positiveTetrahedron, positiveTetrahedronVertex, Fin.sum_univ_succ] <;> ring

theorem positiveTetrahedron_zero_iff (q : Convexity.StdSimplex ℝ (Fin 4)) :
    positiveTetrahedron q = 0 ↔ ∀ i : Fin 4, q.weights i = (1 / 4 : ℝ) := by
  constructor
  · intro h
    have hc : ∀ i : Fin 3, q.weights i.succ - q.weights 0 = 0 := by
      intro i
      rw [← positiveTetrahedron_coordinate, h]
      rfl
    have hc0 := hc 0
    have hc1 := hc 1
    have hc2 := hc 2
    change q.weights 1 - q.weights 0 = 0 at hc0
    change q.weights 2 - q.weights 0 = 0 at hc1
    change q.weights 3 - q.weights 0 = 0 at hc2
    have hsum := q.total_of_fintype
    rw [Fin.sum_univ_four] at hsum
    have hzero : q.weights 0 = (1 / 4 : ℝ) := by linarith
    exact Fin.cases hzero (fun j => by have hj := hc j; linarith)
  · intro h
    ext i
    rw [positiveTetrahedron_coordinate, h, h]
    simp

theorem positiveTetrahedron_face_ne_zero (q : Convexity.StdSimplex ℝ (Fin 4))
    (i : Fin 4) (hi : q.weights i = 0) : positiveTetrahedron q ≠ 0 := by
  intro h
  have hquarter := (positiveTetrahedron_zero_iff q).mp h i
  linarith

structure OrientedChartSimplex (o : TangentOrientationSection M) (x : M) where
  chart : OpenPartialHomeomorph M ThreeSpace
  center_mem : x ∈ chart.source
  differentiableAt : MDifferentiableAt ThreeModel ThreeModel chart x
  derivative_bijective : Function.Bijective (mfderiv ThreeModel ThreeModel chart x)
  positive : Orientation.map (Fin 3)
    (LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel chart x).toLinearMap
      derivative_bijective) (o.orientation x) = standardThreeOrientation
  radius : ℝ
  radius_pos : 0 < radius
  simplex_inside : ∀ q : Convexity.StdSimplex ℝ (Fin 4),
    chart x + radius • positiveTetrahedron q ∈ chart.target

def OrientedChartSimplex.simplex {o : TangentOrientationSection M} {x : M}
    (S : OrientedChartSimplex o x) : C(Convexity.StdSimplex ℝ (Fin 4), M) where
  toFun q := S.chart.symm (S.chart x + S.radius • positiveTetrahedron q)
  continuous_toFun := S.chart.continuousOn_symm.comp_continuous
    (by fun_prop) S.simplex_inside

end DifferentialGeometry.RicciFlow.Surgery.Topology
