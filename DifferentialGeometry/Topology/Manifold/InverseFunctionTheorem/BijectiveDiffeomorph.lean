module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem

variable {n : WithTop ℕ∞}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J n N]
  {f : M → N}

theorem isLocalDiffeomorph_of_bijective_mfderiv (hn : 1 ≤ n) (hn' : n ≠ ∞)
    (hf : ContMDiff I J n f) (hbij : ∀ x, Bijective (mfderiv I J f x)) :
    IsLocalDiffeomorph I J n f := by
  intro x
  refine contMDiffAt_isLocalDiffeomorphAt_of_mfderiv hn hn' (hf x) ?_
  let L : E ≃ₗ[ℝ] F := LinearEquiv.ofBijective (mfderiv I J f x).toLinearMap (hbij x)
  exact ⟨L.toContinuousLinearEquiv, by
    ext v
    rfl⟩

theorem exists_diffeomorph_of_bijective_mfderiv (hn : 1 ≤ n) (hn' : n ≠ ∞)
    (hf : ContMDiff I J n f) (hf' : Bijective f) (hbij : ∀ x, Bijective (mfderiv I J f x)) :
    ∃ Φ : M ≃ₘ^n⟮I, J⟯ N, ⇑Φ = f :=
  ⟨(isLocalDiffeomorph_of_bijective_mfderiv hn hn' hf hbij).diffeomorphOfBijective hf', rfl⟩

end DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem
