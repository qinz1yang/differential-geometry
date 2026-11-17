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

local instance diskChartsBallHandleCycle : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

theorem BallHandleCycle.exists_rimSlice_nhds {W : CompactCarrier.{u}} (C : BallHandleCycle W) :
    ∃ O : Fin C.len × Bool → Set W.Carrier, (∀ p, IsOpen (O p)) ∧
      (∀ p, C.rimSlice p.1 p.2 ⊆ O p) ∧ Pairwise (Disjoint on O) :=
  DifferentialGeometry.Topology.exists_pairwise_disjoint_open_nhds
    (K := fun p : Fin C.len × Bool => C.rimSlice p.1 p.2)
    (fun p => C.isCompact_rimSlice p.1 p.2) (fun _ _ hpp' => C.disjoint_rimSlice hpp')

theorem BallHandleCycle.rimHeight_lt_one {W : CompactCarrier.{u}} (C : BallHandleCycle W)
    (k : Fin C.len) {a₀ a₁ : ℝ} (ha₀ : 3 / 4 < a₀) (ha₀' : a₀ ≤ 2) (ha₁ : 3 / 4 < a₁)
    (ha₁' : a₁ ≤ 2)
    (A₀ A₁ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {ρ₀ σ₀ ρ₁ σ₁ : ℝ → ℝ} (hσ₀ : ContDiff ℝ ∞ σ₀) (hσ₁ : ContDiff ℝ ∞ σ₁)
    (hρ₀0 : ρ₀ 0 = 1) (hρ₁0 : ρ₁ 0 = 1) (hσ₀0 : σ₀ 0 = 0) (hσ₁0 : σ₁ 0 = 0)
    (hσ₀d : ∀ y ∈ Ico 0 a₀, 0 < deriv σ₀ y) (hσ₁d : ∀ y ∈ Ico 0 a₁, 0 < deriv σ₁ y)
    (heq₀ : ∀ (θ : Circle) (x y : ℝ) (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
      -a₀ < x → x ≤ 0 → 0 ≤ y → y < a₀ →
      (w : EuclideanSpace ℝ (Fin 2)) = ρ₀ x • A₀ (planeOfCircle θ) →
      (t : ℝ) = endCoord false (σ₀ y) → C.rimChart k false (θ, (x, y)) = (C.handle k).map (w, t))
    (heq₁ : ∀ (θ : Circle) (x y : ℝ) (w : ClosedCell 2) (t : Icc (0 : ℝ) 1),
      -a₁ < x → x ≤ 0 → 0 ≤ y → y < a₁ →
      (w : EuclideanSpace ℝ (Fin 2)) = ρ₁ x • A₁ (planeOfCircle θ) →
      (t : ℝ) = endCoord true (σ₁ y) → C.rimChart k true (θ, (x, y)) = (C.handle k).map (w, t))
    {y₀ : ℝ} (hy₀ : y₀ ∈ Ico 0 a₀) : σ₀ y₀ < 1 := by
  have h := C.rimHeight_lt k ha₀ ha₀' ha₁ ha₁' A₀ A₁ hσ₀ hσ₁ hρ₀0 hρ₁0 hσ₀0 hσ₁0 hσ₀d hσ₁d
    heq₀ heq₁ hy₀ (⟨le_rfl, by linarith⟩ : (0 : ℝ) ∈ Ico 0 a₁)
  rw [hσ₁0, sub_zero] at h
  exact h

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
