module

public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Operator.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion

@[expose] public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a : ℝ} {T : ℝ}

abbrev MaximalRegularitySolutionSpace (a : ℝ) (T : ℝ) : Type _ :=
  timeH1 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T

def homModeCoeff {a : ℝ}
    {T : ℝ}
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) : timeL2 ℝ T :=
  TimeSobolev.ofContinuousOn (X := ℝ) (T := T)
    (f := fun t => Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
      u₀.coeff i)
    (Continuous.continuousOn (by fun_prop))

def homDerivModeCoeff {a : ℝ}
    {T : ℝ}
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) : timeL2 ℝ T :=
  TimeSobolev.ofContinuousOn (X := ℝ) (T := T)
    (f := fun t => -(TensorEigenIdx.lambda (I := I) (M := M) i) *
      (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) * u₀.coeff i))
    (Continuous.continuousOn (by fun_prop))

def maximalRegularityHomogeneousSolutionField (a : ℝ) (T : ℝ)
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) :
    timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) T :=
  timeL2OfModes (I := I) (M := M) (σ := a + 2)
    (fun i => homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i)

def maximalRegularityHomogeneousSolutionFieldTraceScale (a : ℝ) (T : ℝ)
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) :
    timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)) T :=
  timeL2OfModes (I := I) (M := M) (σ := a + 1)
    (fun i => homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i)

def maximalRegularityHomogeneousDerivField (a : ℝ) (T : ℝ)
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) :
    timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T :=
  timeL2OfModes (I := I) (M := M) (σ := a)
    (fun i => homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i)

def maximalRegularityHomogeneous (a : ℝ) (T : ℝ)
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) :
    MaximalRegularitySolutionSpace (I := I) (M := M) (g := g) (r := r) (s := s) a T :=
  TimeSobolev.timeH1.mk
    (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) u₀)
    (maximalRegularityHomogeneousDerivField (I := I) (M := M) a T u₀)

def maximalRegularityDuhamelSolutionField (a : ℝ) {T : ℝ} (hT : 0 < T)
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) :
    timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) T :=
  maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀ +
    maximalRegularitySolutionField (I := I) (M := M) a hT.le gforce

def maximalRegularityDuhamelSolutionFieldHa1 (a : ℝ) {T : ℝ} (hT : 0 < T)
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) :
    timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)) T :=
  maximalRegularityHomogeneousSolutionFieldTraceScale (I := I) (M := M) a T u₀ +
    maximalRegularitySolutionFieldHa1 (I := I) (M := M) a hT gforce

def maximalRegularityDuhamelMap (a : ℝ) {T : ℝ} (hT : 0 < T)
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) :
    MaximalRegularitySolutionSpace (I := I) (M := M) (g := g) (r := r) (s := s) a T :=
  maximalRegularityHomogeneous (I := I) (M := M) a T u₀ +
    maximalRegularityOp (I := I) (M := M) a hT gforce

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
