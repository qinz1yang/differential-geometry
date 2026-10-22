import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace Manifold

theorem IsImmersionAtOfComplement.extend_writtenInCharts_self {E H M N F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H N]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : ModelWithCorners ℝ E H} {f : M → N} {x : M}
    (h : IsImmersionAtOfComplement F I I ∞ f x) {y : E}
    (hy : y ∈ (h.domChart.extend I).target) :
    I (h.codChart (f ((h.domChart.extend I).symm y))) = h.equiv (y, 0) := by
  exact h.writtenInCharts hy

theorem IsImmersionAtOfComplement.extend_apply_self {E H M N F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H N]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : ModelWithCorners ℝ E H} {f : M → N} {x : M}
    (h : IsImmersionAtOfComplement F I I ∞ f x) :
    I (h.codChart (f x)) = h.equiv (I (h.domChart x), 0) := by
  have hsrc : x ∈ (h.domChart.extend I).source := by
    rw [OpenPartialHomeomorph.extend_source]
    exact h.mem_domChart_source
  have hw := h.extend_writtenInCharts_self ((h.domChart.extend I).map_source hsrc)
  rw [(h.domChart.extend I).left_inv hsrc] at hw
  simpa only [OpenPartialHomeomorph.extend_coe, Function.comp_apply] using hw

end Manifold
