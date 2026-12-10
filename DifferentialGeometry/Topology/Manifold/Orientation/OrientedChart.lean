module

public import DifferentialGeometry.Topology.Manifold.BallChart.Defs
public import DifferentialGeometry.Topology.Manifold.ClosedOriented
public import Mathlib.Geometry.Manifold.Instances.Real
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold.Orientation

universe u

def standardOrientation {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Orientation ℝ (TangentSpace (𝓡 n) x) (Fin n) :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (NormedSpace.fromTangentSpace x).symm.toLinearEquiv).orientation

structure OrientedBallChart (n : ℕ) (M : Topology.ClosedOrientedManifold.{u} n)
    extends Topology.BallChart n (𝓡 n) M.Carrier where
  preserves_orientation : ∀ x, ∀ hx : x ∈ chart.source,
    Orientation.map (Fin n)
      (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
        (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ chart hx) (by simp)).toLinearEquiv
      (standardOrientation x) =
      M.orientation.orientation (chart x)

section

variable {n : ℕ}

def pullback {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
    (c' : Topology.BallChart n (𝓡 n) M')
    (Φ : Diffeomorph (𝓡 n) (𝓡 n) M M' ∞) : Topology.BallChart n (𝓡 n) M where
  chart := c'.chart.trans (Diffeomorph.toPartialDiffeomorph Φ.symm)
  closedBall_subset_source := by
    intro x hx
    change x ∈ (c'.chart.toOpenPartialHomeomorph.trans
      (Diffeomorph.toPartialDiffeomorph Φ.symm).toOpenPartialHomeomorph).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨c'.closedBall_subset_source hx, Set.mem_univ _⟩

theorem pullback_apply {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
    (c' : Topology.BallChart n (𝓡 n) M')
    (Φ : Diffeomorph (𝓡 n) (𝓡 n) M M' ∞) (x : EuclideanSpace ℝ (Fin n)) :
    (pullback c' Φ).chart x = Φ.symm (c'.chart x) := by
  change (c'.chart.toOpenPartialHomeomorph.trans
    (Diffeomorph.toPartialDiffeomorph Φ.symm).toOpenPartialHomeomorph) x = _
  rw [OpenPartialHomeomorph.trans_apply]
  rfl

theorem map_pullback {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
    (c' : Topology.BallChart n (𝓡 n) M')
    (Φ : Diffeomorph (𝓡 n) (𝓡 n) M M' ∞) (x : EuclideanSpace ℝ (Fin n)) :
    Φ ((pullback c' Φ).chart x) = c'.chart x := by
  rw [pullback_apply, Diffeomorph.apply_symm_apply]

theorem mem_source_pullback {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
    (c' : Topology.BallChart n (𝓡 n) M')
    (Φ : Diffeomorph (𝓡 n) (𝓡 n) M M' ∞) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (pullback c' Φ).chart.source) : x ∈ c'.chart.source := by
  have h := hx
  rw [pullback, PartialDiffeomorph.trans_toPartialEquiv,
    OpenPartialHomeomorph.trans_source] at h
  exact h.1

def tangentEquiv {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (c : Topology.BallChart n (𝓡 n) M) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ c.chart.source) :
    TangentSpace (𝓡 n) x ≃L[ℝ] TangentSpace (𝓡 n) (c.chart x) :=
  IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
    (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ c.chart hx) (by simp)

end

namespace OrientedBallChart

variable {n : ℕ} {M : Topology.ClosedOrientedManifold.{u} n}

def tangentEquiv (c : OrientedBallChart n M) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ c.chart.source) :
    TangentSpace (𝓡 n) x ≃L[ℝ] TangentSpace (𝓡 n) (c.chart x) :=
  IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
    (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ c.chart hx) (by simp)

theorem orientation_eq_map_tangentEquiv (c : OrientedBallChart n M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ c.chart.source) :
    M.orientation.orientation (c.chart x) =
      Orientation.map (Fin n) (tangentEquiv c hx).toLinearEquiv (standardOrientation x) :=
  (c.preserves_orientation x hx).symm

end OrientedBallChart

section

variable {n : ℕ}

theorem orientation_map_map_trans {A F G : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    (e : A ≃ₗ[ℝ] F) (f : F ≃ₗ[ℝ] G) (o : Orientation ℝ A (Fin n)) :
    Orientation.map (Fin n) (e.trans f) o =
      Orientation.map (Fin n) f (Orientation.map (Fin n) e o) := by
  induction o using Module.Ray.ind with | h v hv => rfl

end

namespace OrientedBallChart

variable {n : ℕ} {M M' : Topology.ClosedOrientedManifold.{u} n}

theorem tangentEquiv_pullback (c' : OrientedBallChart n M')
    (Φ : Diffeomorph (𝓡 n) (𝓡 n) M.Carrier M'.Carrier ∞)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (DifferentialGeometry.Topology.Manifold.Orientation.pullback c'.toBallChart Φ).chart.source)
    (hx' : x ∈ c'.chart.source) :
    (DifferentialGeometry.Topology.Manifold.Orientation.tangentEquiv (DifferentialGeometry.Topology.Manifold.Orientation.pullback c'.toBallChart Φ) hx).toLinearEquiv =
      (tangentEquiv c' hx').toLinearEquiv.trans
        (((Φ.symm).mfderivToContinuousLinearEquiv (by simp)
          (c'.chart x)).toLinearEquiv) := by
  have hcomp := mfderiv_comp (x := x)
    (f := (fun y : EuclideanSpace ℝ (Fin n) => c'.chart y))
    (g := (fun y : M'.Carrier => Φ.symm y))
    ((Φ.symm).mdifferentiable (by simp) (c'.chart x))
    (PartialDiffeomorph.mdifferentiableAt c'.chart (by simp) hx')
  apply LinearEquiv.ext
  intro v
  change (mfderiv (𝓡 n) (𝓡 n)
      (fun y : EuclideanSpace ℝ (Fin n) => Φ.symm (c'.chart y)) x) v =
    (mfderiv (𝓡 n) (𝓡 n) (fun y : M'.Carrier => Φ.symm y) (c'.chart x))
      ((mfderiv (𝓡 n) (𝓡 n) (fun y : EuclideanSpace ℝ (Fin n) => c'.chart y) x) v)
  erw [DFunLike.congr_fun hcomp v]
  rw [ContinuousLinearMap.comp_apply]

theorem pullback_preserves_orientation (c' : OrientedBallChart n M')
    (Φ : Diffeomorph (𝓡 n) (𝓡 n) M.Carrier M'.Carrier ∞)
    (hΦ : Φ.preservesOrientation M.orientation M'.orientation) :
    ∀ x, ∀ hx : x ∈ (DifferentialGeometry.Topology.Manifold.Orientation.pullback c'.toBallChart Φ).chart.source,
      Orientation.map (Fin n)
        (DifferentialGeometry.Topology.Manifold.Orientation.tangentEquiv (DifferentialGeometry.Topology.Manifold.Orientation.pullback c'.toBallChart Φ) hx).toLinearEquiv
        (standardOrientation x) =
      M.orientation.orientation ((DifferentialGeometry.Topology.Manifold.Orientation.pullback c'.toBallChart Φ).chart x) := by
  intro x hx
  have hx' := DifferentialGeometry.Topology.Manifold.Orientation.mem_source_pullback c'.toBallChart Φ hx
  have hchain := tangentEquiv_pullback c' Φ hx hx'
  have hsymm := Diffeomorph.preservesOrientation_symm hΦ
  rw [DifferentialGeometry.Topology.Manifold.Orientation.pullback_apply]
  rw [hchain, DifferentialGeometry.Topology.Manifold.Orientation.orientation_map_map_trans]
  rw [← orientation_eq_map_tangentEquiv c' hx']
  exact hsymm (c'.chart x)

end OrientedBallChart

variable {n : ℕ} {M M' : Topology.ClosedOrientedManifold.{u} n}

theorem exists_orientedBallChart_pullback_of_preservesOrientation
    (c' : OrientedBallChart n M')
    (Φ : Diffeomorph (𝓡 n) (𝓡 n) M.Carrier M'.Carrier ∞)
    (hΦ : Φ.preservesOrientation M.orientation M'.orientation) :
    ∃ c : OrientedBallChart n M,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
        Φ (c.chart x) = c'.chart x :=
  ⟨{ toBallChart := DifferentialGeometry.Topology.Manifold.Orientation.pullback c'.toBallChart Φ
     preserves_orientation := OrientedBallChart.pullback_preserves_orientation c' Φ hΦ },
    fun x _ => DifferentialGeometry.Topology.Manifold.Orientation.map_pullback c'.toBallChart Φ x⟩

end DifferentialGeometry.Topology.Manifold.Orientation
