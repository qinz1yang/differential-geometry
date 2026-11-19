module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksBallChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksFlip
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksSlices
public import DifferentialGeometry.Topology.Separation.FiniteCompact
public import DifferentialGeometry.Analysis.LinearAlgebra.Orientation
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.Finite.Prod
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance ballChartsBallHandleCycle : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

theorem BallHandleCycle.exists_rimSlice_nhds {W : CompactCarrier.{u}} (C : BallHandleCycle W) :
    ∃ O : Fin C.len × Bool → Set W.Carrier, (∀ p, IsOpen (O p)) ∧
      (∀ p, C.rimSlice p.1 p.2 ⊆ O p) ∧ Pairwise (Disjoint on O) :=
  DifferentialGeometry.Topology.exists_pairwise_disjoint_open_nhds
    (K := fun p : Fin C.len × Bool => C.rimSlice p.1 p.2)
    (fun p => C.isCompact_rimSlice p.1 p.2) (fun _ _ hpp' => C.disjoint_rimSlice hpp')

theorem exists_flipNeck_neckPreservesAt_iff {W : CompactCarrier.{u}}
    (N : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model
      (EuclideanSpace ℝ (Fin 2) × ℝ) W.Carrier ∞) {ε' : ℝ} (hε' : 0 < ε')
    (hN : N.source = neckDomain ε') (P : Prop) :
    ∃ F : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      NeckPreservesAt (flipNeck N F) 0 ↔ P := by
  classical
  obtain ⟨R, hR⟩ := LinearEquiv.exists_linearIsometryEquiv_det_neg
  by_cases h : (NeckPreservesAt N 0 ↔ P)
  · refine ⟨LinearIsometryEquiv.refl ℝ _, ?_⟩
    rw [neckPreservesAt_flipNeck_iff hε' hN]
    have h1 : LinearMap.det (LinearIsometryEquiv.refl ℝ
        (EuclideanSpace ℝ (Fin 2))).toLinearMap = 1 := LinearMap.det_id
    rw [h1]
    simp only [zero_lt_one, iff_true]
    exact h
  · refine ⟨R, ?_⟩
    rw [neckPreservesAt_flipNeck_iff hε' hN]
    have h2 : ¬ (0 < LinearMap.det R.toLinearMap) := not_lt.mpr hR.le
    simp only [h2, iff_false]
    tauto

theorem BallHandleCycle.exists_ballCharts {W : CompactCarrier.{u}} (C : BallHandleCycle W)
    (hint : ∀ k, range (C.ball k).map ⊆ (W.interior : Set W.Carrier)) :
    ∃ φ : Fin C.len → PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞,
      ∀ j, closedBall 0 1 ⊆ (φ j).source ∧
        (∀ x : ClosedCell 3, φ j x.val = (C.ball j).map ((C.ballModel j).symm x)) ∧
        ∀ {y}, y ∈ (φ j).source → (φ j y ∈ range (C.ball j).map ↔ ‖y‖ ≤ 1) := by
  have h := fun j => (C.ball j).exists_ballChart (C.ballModel j) (hint j)
  choose φ hsrc _ hφ using h
  exact ⟨φ, fun j => ⟨hsrc j, hφ j, fun hy =>
    ballChart_mem_range_iff (C.ball j) (C.ballModel j) (φ j) (hsrc j) (hφ j) hy⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
