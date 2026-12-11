module

public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Topology.Algebra.GroupCompletion
public import Mathlib.Analysis.Normed.Group.Completion
public import Mathlib.Analysis.Normed.Module.Completion
public import DifferentialGeometry.Analysis.Integration.L2.Hilbert.DenseSubset

@[expose] public section

noncomputable section

open Manifold MeasureTheory Set Filter Bundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Integration.L2

namespace Hilbert


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace SmoothCcTensor

section SimpLemmas

variable [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

theorem _root_.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.toL2_sub (S T : SmoothSections.SmoothCcTensor g r s) :
    (SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r) (s := s)) (S - T) =
      (SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r) (s := s)) S -
        (SmoothSections.SmoothCcTensor.toL2 (g := g) (r := r) (s := s)) T :=
  ContinuousLinearMap.map_sub _ _ _

end SimpLemmas

end SmoothCcTensor

end Hilbert

end DifferentialGeometry.Analysis.Integration.L2

end
