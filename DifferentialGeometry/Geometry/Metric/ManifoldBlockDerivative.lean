module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import DifferentialGeometry.Geometry.Metric.BlockMapDerivative
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Topology Manifold

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section BlockApply

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem blockDeriv_apply (r z : ℝ) (w : W) (dR dζ : E →L[ℝ] ℝ) (dη : E →L[ℝ] W) (v : E) :
    blockDeriv r z w dR dζ dη v =
      WithLp.toLp 2 ((r * z) • dη v + (r * dζ v + z * dR v) • w, r * dζ v + z * dR v) := by
  simp [blockDeriv, smul_eq_mul]

end BlockApply

section Assembly

variable {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]


end Assembly

end DifferentialGeometry.Geometry.Metric
