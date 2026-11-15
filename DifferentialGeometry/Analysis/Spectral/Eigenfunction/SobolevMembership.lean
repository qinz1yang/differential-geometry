module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Defs

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private theorem tensorL2_ext_of_tensorL2Coeff
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {S T : TensorL2 r s g}
    (h : ∀ i : Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s,
      tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) S i =
        tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) T i) :
    S = T := by
  classical
  let hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g r s
  let b :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorResolventHilbertEigenbasisSigma
      (I := I) (M := M) hc
  apply b.repr.injective
  ext i
  have hS : (b.repr S) i = tensorL2Coeff (I := I) (M := M) hc S i := rfl
  have hT : (b.repr T) i = tensorL2Coeff (I := I) (M := M) hc T i := rfl
  rw [hS, hT, h i]

theorem tensorL2_exists_tensorHs_of_weighted_summable
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (u : TensorL2 r s g)
    (h : ∀ sigma : ℝ, 0 ≤ sigma →
      Summable (fun i : Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) g r s =>
        tensorSobolevWeight (I := I) (M := M) i sigma *
          (tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) u i) ^ 2)) :
    ∀ sigma : ℝ, ∀ hsigma : 0 ≤ sigma,
      ∃ v : TensorHs (I := I) (M := M) g r s sigma,
        tensorHsToL2 (I := I) (M := M) (g := g) (r := r) (s := s)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) hsigma v = u := by
  intro sigma hsigma
  classical
  let hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g r s
  let v : TensorHs (I := I) (M := M) g r s sigma :=
    { coeff := fun i => tensorL2Coeff (I := I) (M := M) hc u i
      weighted_summable := h sigma hsigma }
  refine ⟨v, ?_⟩
  apply tensorL2_ext_of_tensorL2Coeff g
  intro i
  rw [tensorHsToL2_tensorL2Coeff]

end Spectral
end Analysis
end DifferentialGeometry

end
