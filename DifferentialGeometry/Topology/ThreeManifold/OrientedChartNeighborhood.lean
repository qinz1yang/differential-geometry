module

public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import DifferentialGeometry.Analysis.Calculus.CompactFamily
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import DifferentialGeometry.Geometry.Bundle.TangentSpace
public import DifferentialGeometry.Topology.Manifold.Background
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

@[expose] public section
section OrientedChartSimplexScope

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]

def standardThreeOrientation : Orientation ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (Fin 3) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation

def positiveTetrahedronVertex : Fin 4 → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace :=
  ![WithLp.toLp 2 ![-1, -1, -1], WithLp.toLp 2 ![1, 0, 0],
    WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]

def positiveTetrahedron : C(Convexity.StdSimplex ℝ (Fin 4), DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) where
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

structure OrientedChartSimplex (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) where
  chart : OpenPartialHomeomorph M DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
  center_mem : x ∈ chart.source
  differentiableAt : MDifferentiableAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel chart x
  derivative_bijective : Function.Bijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel chart x)
  positive : Orientation.map (Fin 3)
    (LinearEquiv.ofBijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel chart x).toLinearMap
      derivative_bijective) (o.orientation x) = standardThreeOrientation
  radius : ℝ
  radius_pos : 0 < radius
  simplex_inside : ∀ q : Convexity.StdSimplex ℝ (Fin 4),
    chart x + radius • positiveTetrahedron q ∈ chart.target

def OrientedChartSimplex.simplex {o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M} {x : M}
    (S : OrientedChartSimplex o x) : C(Convexity.StdSimplex ℝ (Fin 4), M) where
  toFun q := S.chart.symm (S.chart x + S.radius • positiveTetrahedron q)
  continuous_toFun := S.chart.continuousOn_symm.comp_continuous
    (by fun_prop) S.simplex_inside

end DifferentialGeometry.Topology.ThreeManifold
end
end OrientedChartSimplexScope

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology.Manifold.Background

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

theorem exists_orientation_adjustment (o : Orientation ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (Fin 3)) :
    ∃ L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace,
      Orientation.map (Fin 3) L.toLinearEquiv o = standardThreeOrientation := by
  let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let b := b₀.adjustToOrientation o
  let L := (b.equiv b₀ (Equiv.refl (Fin 3))).toContinuousLinearEquiv
  refine ⟨L, ?_⟩
  have hb : b.orientation = o := b₀.orientation_adjustToOrientation o
  have he : b.map L.toLinearEquiv = b₀ := by
    change b.map (b.equiv b₀ (Equiv.refl (Fin 3))) = b₀
    simp
  rw [← hb, ← Module.Basis.orientation_map, he]
  rfl

theorem exists_open_orientedChartSimplex (o : TangentOrientationSection M) (p : M) :
    ∃ (e : OpenPartialHomeomorph M DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (U : Set M),
      IsOpen U ∧ p ∈ U ∧ ∀ y ∈ U, ∃ T : OrientedChartSimplex o y, T.chart = e := by
  have hp : p ∈ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace ThreeModel) p).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace ThreeModel) p
  obtain ⟨L, hL⟩ := exists_orientation_adjustment
    (Orientation.map (Fin 3) (DifferentialGeometry.Topology.Manifold.Background.tangentChartEquiv M p p hp) (o.orientation p))
  obtain ⟨U, hUopen, hpU, hU, hconst⟩ := o.locally_constant p p hp
  let e₀ := chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace p
  let e : OpenPartialHomeomorph M DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace :=
    e₀.trans L.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨e, U, hUopen, hpU, fun y hy => ?_⟩
  have hy₀ : y ∈ e₀.source := hU hy
  have hyE : y ∈ e.source := by
    change y ∈ e₀.source ∩ e₀ ⁻¹' Set.univ
    exact ⟨hy₀, Set.mem_univ _⟩
  have hd₀ : MDifferentiableAt ThreeModel ThreeModel e₀ y :=
    mdifferentiableAt_extChartAt (I := ThreeModel) hy₀
  have hLd : HasMFDerivAt ThreeModel ThreeModel L (e₀ y)
      (L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :=
    L.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  have hd : MDifferentiableAt ThreeModel ThreeModel e y :=
    hLd.mdifferentiableAt.comp y hd₀
  have hD : (mfderiv ThreeModel ThreeModel e₀ y).toLinearMap =
      (DifferentialGeometry.Topology.Manifold.Background.tangentChartEquiv M p y (hU hy)).toLinearMap := by
    rw [mfderiv_chartAt_eq_tangentCoordChange hy₀]
    rfl
  have hderiv : mfderiv ThreeModel ThreeModel e y =
      (L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).comp
        (mfderiv ThreeModel ThreeModel e₀ y) := by
    have h := mfderiv_comp y hLd.mdifferentiableAt hd₀
    change mfderiv ThreeModel ThreeModel e y = _ at h
    rw [hLd.mfderiv] at h
    exact h
  have hbij₀ : Function.Bijective (mfderiv ThreeModel ThreeModel e₀ y) := by
    change Function.Bijective (mfderiv ThreeModel ThreeModel e₀ y).toLinearMap
    rw [hD]
    exact (DifferentialGeometry.Topology.Manifold.Background.tangentChartEquiv M p y (hU hy)).bijective
  have hbij : Function.Bijective (mfderiv ThreeModel ThreeModel e y) := by
    rw [hderiv]
    exact L.bijective.comp hbij₀
  have hlinear :
      LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel e y).toLinearMap hbij =
        (DifferentialGeometry.Topology.Manifold.Background.tangentChartEquiv M p y (hU hy)).trans L.toLinearEquiv := by
    ext v
    change mfderiv ThreeModel ThreeModel e y v = L (DifferentialGeometry.Topology.Manifold.Background.tangentChartEquiv M p y (hU hy) v)
    rw [hderiv]
    exact congrArg L (DFunLike.congr_fun hD v)
  have hpositive : Orientation.map (Fin 3)
      (LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel e y).toLinearMap hbij)
        (o.orientation y) = standardThreeOrientation := by
    refine (congrArg (fun f => Orientation.map (Fin 3) f (o.orientation y)) hlinear).trans ?_
    exact (DifferentialGeometry.Topology.Orientation.VectorBundle.map_orientation_trans_between
      (DifferentialGeometry.Topology.Manifold.Background.tangentChartEquiv M p y (hU hy)) L.toLinearEquiv (o.orientation y)).symm.trans
        ((congrArg (Orientation.map (Fin 3) L.toLinearEquiv) (hconst y hy)).trans hL)
  obtain ⟨r, hr, hins⟩ :=
    DifferentialGeometry.Analysis.exists_pos_forall_add_smul_mem_of_compact positiveTetrahedron
      e.open_target (e.map_source hyE)
  have hins' : ∀ q : Convexity.StdSimplex ℝ (Fin 4),
      e y + r • positiveTetrahedron q ∈ e.target :=
    hins r ⟨hr.le, le_rfl⟩
  exact ⟨{
    chart := e
    center_mem := hyE
    differentiableAt := hd
    derivative_bijective := hbij
    positive := hpositive
    radius := r
    radius_pos := hr
    simplex_inside := hins' }, rfl⟩

end DifferentialGeometry.Topology.ThreeManifold
