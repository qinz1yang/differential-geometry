module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar.PreH1
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp.H1
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Group.Completion
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Topology.Algebra.GroupCompletion
public import Mathlib.Topology.UniformSpace.Completion

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Elliptic.Regularity



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

abbrev H1Compl (g : SmoothRiemannianMetric I M) : Type _ :=
  UniformSpace.Completion (SmoothScalar g)

noncomputable def smoothToH1Compl (g : SmoothRiemannianMetric I M) :
    SmoothScalar g →L[ℝ] H1Compl g :=
  UniformSpace.Completion.toComplL

@[simp] lemma smoothToH1Compl_apply (g : SmoothRiemannianMetric I M)
    (f : SmoothScalar g) :
    smoothToH1Compl (I := I) (M := M) g f = (f : H1Compl g) :=
  rfl



end DifferentialGeometry.Analysis.Elliptic.Regularity

end

section SubmoduleSource

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold Topology ContDiff ENNReal NNReal Matrix

namespace DifferentialGeometry.Analysis.Elliptic.Regularity



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def H1Submodule [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) :
    Submodule ℝ (Lp ℝ 2 (riemannianVolumeMeasure I M g)) where
  carrier := { u | MemH1Lp (I := I) (M := M) g u }
  add_mem' hu hv := MemH1Lp.add (I := I) (M := M) g hu hv
  zero_mem' := MemH1Lp.zero (I := I) (M := M) g
  smul_mem' c _ hu := MemH1Lp.const_smul (I := I) (M := M) g c hu

@[simp]
lemma mem_H1Submodule_iff
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    u ∈ H1Submodule (I := I) (M := M) g ↔ MemH1Lp (I := I) (M := M) g u := Iff.rfl



end DifferentialGeometry.Analysis.Elliptic.Regularity

end

end SubmoduleSource
