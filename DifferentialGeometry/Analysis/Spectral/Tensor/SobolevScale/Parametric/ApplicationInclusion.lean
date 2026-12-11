module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothInclusion
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion

public section

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem tensorHsInclusion_appHs
    (g : SmoothRiemannianMetric I M) (b c : ℕ) {n m : ℕ} (h : n ≤ m)
    (Φ : SmoothCcTensor g b c) (u : Tensor.SobolevScale.TensorHs g 0 b (m : ℝ)) :
    tensorHsInclusion (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ))
      (appHs g b c m Φ u) =
    appHs g b c n Φ
      (tensorHsInclusion (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ)) u) := by
  let Jb := tensorHsInclusion (g := g) (r := 0) (s := b)
    (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ))
  let Jc := tensorHsInclusion (g := g) (r := 0) (s := c)
    (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ))
  refine (ccToHsLin_dense g b (by positivity : (0 : ℝ) ≤ (m : ℝ))).induction_on u ?_ ?_
  · exact isClosed_eq (Jc.continuous.comp (appHs g b c m Φ).continuous)
      ((appHs g b c n Φ).continuous.comp Jb.continuous)
  intro S
  simp only [ccToHsLin_apply, appHs_apply_ccTensorToHs,
    tensorHsInclusion_ccTensorToHs]

end DifferentialGeometry.Analysis.Spectral
