module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Defs

@[expose] public section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

instance instSeparableSpace (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ) :
    TopologicalSpace.SeparableSpace (TensorHs g r s σ) := by
  let : Countable (Spectrum.TensorNonzeroResolventEigenvalue g r s) :=
    Spectrum.TensorNonzeroResolventEigenvalue.countable_ofCompact g r s
      (DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator g r s)
  let : Countable (EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g r s) := inferInstance
  let b : HilbertBasis (EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g r s) ℝ (TensorHs g r s σ) :=
    HilbertBasis.ofRepr (rescaleEquivL2 (g := g) (r := r) (s := s) (σ := σ))
  have hd : Dense (Submodule.span ℝ (Set.range b) : Set (TensorHs g r s σ)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, b.dense_span]
    rfl
  exact hd.isSeparable_iff.mp (Set.countable_range b).isSeparable.span

theorem separableSpace (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ) :
    TopologicalSpace.SeparableSpace (TensorHs g r s σ) := by
  let : Countable (Spectrum.TensorNonzeroResolventEigenvalue g r s) :=
    Spectrum.TensorNonzeroResolventEigenvalue.countable_ofCompact g r s
      (DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator g r s)
  let : Countable (EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g r s) := inferInstance
  let e : TensorHs g r s σ ≃ₗᵢ[ℝ]
      _root_.DifferentialGeometry.Analysis.WeightedL2
        (fun i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g r s =>
          SobolevScale.tensorSobolevWeight (I := I) (M := M) (g := g) i σ) :=
    TensorHs.weightedL2IsometryEquiv (g := g) (r := r) (s := s) (σ := σ)
  exact e.toContinuousLinearEquiv.isOpenMap.separableSpace_of_injective e.injective

end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs
