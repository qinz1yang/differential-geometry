module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import DifferentialGeometry.Topology.Manifold.OpenTarget
public import DifferentialGeometry.Topology.ThreeManifold.TwoBallCover
public import DifferentialGeometry.Topology.Manifold.ClosedBall.InteriorChart
public import DifferentialGeometry.Topology.ThreeManifold.StandardSphere.ClosedCellBall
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
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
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

section

open Set Function Manifold Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance ballChartsNeckChart : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmoothNeckChart : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

section Interior

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem exists_ballChart_of_closedCell_interior_bijective (c : ClosedCell 3 → M)
    (hc : ContMDiff (𝓡∂ 3) I ∞ c) (hinj : Injective c)
    (hcb : ∀ x, Bijective (mfderiv (𝓡∂ 3) I c x)) (hcI : ∀ x, I.IsInteriorPoint (c x)) :
    ∃ φ : PartialDiffeomorph (𝓡 3) I (EuclideanSpace ℝ (Fin 3)) M ∞,
      closedBall 0 1 ⊆ φ.source ∧ (∀ y ∈ φ.target, I.IsInteriorPoint y) ∧
        ∀ x : ClosedCell 3, φ x.val = c x := by
  exact DifferentialGeometry.Topology.Manifold.exists_ballChart_of_closedCell_interior
    (m := 2) c hc hinj hcb hcI

end Interior

theorem PieceEmbedding.exists_ballChart {W : CompactCarrier.{u}} (B : PieceEmbedding W)
    (e : B.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
    (hint : range B.map ⊆ (W.interior : Set W.Carrier)) :
    ∃ φ : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞,
      closedBall 0 1 ⊆ φ.source ∧ (∀ y ∈ φ.target, W.model.IsInteriorPoint y) ∧
        ∀ x : ClosedCell 3, φ x.val = B.map (e.symm x) := by
  have hc : ContMDiff (𝓡∂ 3) W.model ∞ (B.map ∘ e.symm) := B.smooth.comp e.symm.contMDiff
  have hcb : ∀ x, Bijective (mfderiv (𝓡∂ 3) W.model (B.map ∘ e.symm) x) := by
    intro x
    rw [mfderiv_comp x (B.smooth.mdifferentiableAt (by simp))
      (e.symm.contMDiff.mdifferentiableAt (by simp))]
    exact (B.mfderiv_bijective _).comp (e.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  exact exists_ballChart_of_closedCell_interior_bijective (B.map ∘ e.symm) hc
    (B.injective.comp e.symm.injective) hcb (fun x => hint ⟨_, rfl⟩)

theorem ballChart_mem_range_iff {W : CompactCarrier.{u}} (B : PieceEmbedding W)
    (e : B.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
    (φ : PartialDiffeomorph (𝓡 3) W.model (EuclideanSpace ℝ (Fin 3)) W.Carrier ∞)
    (hsrc : closedBall 0 1 ⊆ φ.source) (hφ : ∀ x : ClosedCell 3, φ x.val = B.map (e.symm x))
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ φ.source) :
    φ y ∈ range B.map ↔ ‖y‖ ≤ 1 := by
  constructor
  · rintro ⟨p, hp⟩
    have hxs : ((e p : ClosedCell 3) : EuclideanSpace ℝ (Fin 3)) ∈ φ.source :=
      hsrc (mem_closedBall_zero_iff.mpr (e p).2)
    have heq : φ ((e p : ClosedCell 3) : EuclideanSpace ℝ (Fin 3)) = φ y := by
      rw [hφ, Diffeomorph.symm_apply_apply, hp]
    rw [← φ.toPartialEquiv.injOn hxs hy heq]
    exact (e p).2
  · intro h
    exact ⟨e.symm ⟨y, h⟩, (hφ ⟨y, h⟩).symm⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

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
