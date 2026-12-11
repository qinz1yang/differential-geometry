module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense

import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

noncomputable def operatorFieldApplicationLin
    (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) :
    SmoothCcTensor g 0 b →ₗ[ℝ] SmoothCcTensor g 0 c where
  toFun := DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c Φ
  map_add' := DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_add_right (I := I) (M := M) g b c Φ
  map_smul' := fun m W => by
    simpa only [RingHom.id_apply] using
      DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_smul_right (I := I) (M := M) g b c m Φ W

noncomputable def appHs
    (g : SmoothRiemannianMetric I M) (b c n : ℕ)
    (Φ : SmoothCcTensor g b c) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 b (n : ℝ) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 c (n : ℝ) :=
  ((ccToHsLin (I := I) (M := M) g c (n : ℝ)).comp
      (operatorFieldApplicationLin g b c Φ)).extendOfNorm
    (ccToHsLin (I := I) (M := M) g b (n : ℝ))

end Spectral
end Analysis
end DifferentialGeometry

end
