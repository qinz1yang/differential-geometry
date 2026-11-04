module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecCellChart
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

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

theorem exists_ballChart_of_closedCell_interior_bijective (c : ClosedCell 3 → M)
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
