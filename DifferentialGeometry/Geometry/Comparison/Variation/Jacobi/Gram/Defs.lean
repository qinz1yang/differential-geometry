module

public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
public import Mathlib.Analysis.InnerProductSpace.NormDet

@[expose] public section


noncomputable section

open Matrix Set
open scoped Matrix Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram




open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

section Gram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def curveGram (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => g.inner (γ t) (V i t) (V j t)

def curveGramDeriv (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    g.inner (γ t) (covDerivAlong (I := I) g γ (V i) t) (V j t) +
      g.inner (γ t) (V i t) (covDerivAlong (I := I) g γ (V j) t)

def curveMixedGram (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    g.inner (γ t) (covDerivAlong (I := I) g γ (V i) t) (V j t)

def curveMixedDeriv (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    g.inner (γ t)
        (covDerivAlong (I := I) g γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t)
        (V j t) +
      g.inner (γ t) (covDerivAlong (I := I) g γ (V i) t)
        (covDerivAlong (I := I) g γ (V j) t)

def curveDensity (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ) : ℝ :=
  Real.sqrt (curveGram (I := I) g γ V t).det

end Gram





end DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram

end
