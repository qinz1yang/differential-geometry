module

public import DifferentialGeometry.Geometry.Connection.ChartFrame.RicciIdentitySmoothFrame

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle CovariantDerivative
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

section Raw

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]

def rawBundleConnLap
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (s : (x : M) → V x) (x : M) : V x :=
  ∑ i : Fin (Module.finrank ℝ E),
    (cov (covApply cov (smoothOrthoFrame (I := I) g x i) s) x
        (smoothOrthoFrame (I := I) g x i x) -
      cov s x
        ((leviCivitaConnection (I := I) g)
          (smoothOrthoFrame (I := I) g x i) x
          (smoothOrthoFrame (I := I) g x i x)))

end Raw

section Smoothness

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private noncomputable def rawBundleConnLapFixedFrame
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (s : (x : M) → V x) (x : M) : V x :=
  ∑ i : Fin (Module.finrank ℝ E),
    (cov (covApply cov (B i) s) x (B i x) -
      cov s x ((leviCivitaConnection (I := I) g) (B i) x (B i x)))

def rawBundleEndomorphismConnLap
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (A : (x : M) → V x →L[ℝ] V x) (x : M) : V x →L[ℝ] V x :=
  rawBundleConnLap (I := I) g
    (HomBundle.General.homBundleCovariantDerivativeGen
      I M F V F V cov cov) A x

end Smoothness

end DifferentialGeometry.Geometry.Connection
