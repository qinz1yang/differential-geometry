module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import DifferentialGeometry.Geometry.Connection.HomBundle.Trace
public import DifferentialGeometry.Analysis.InnerProductSpace.HilbertSchmidt
public import DifferentialGeometry.Geometry.Bundle.Hom

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Geometry.Connection.TensorNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section Identity

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

theorem homBundleCovariantDerivativeGen_id
    (cov : CovariantDerivative I F V) :
    HomBundle.General.homBundleCovariantDerivativeGen I M F V F V cov cov
      (fun y => ContinuousLinearMap.id ℝ (V y)) = 0 := by
  funext x
  ext v w
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := F) (V := V) (n := (⊤ : ℕ∞)) x w
  let Id : Cₛ^∞⟮I; F →L[ℝ] F, (fun y => V y →L[ℝ] V y)⟯ :=
    ⟨fun y => ContinuousLinearMap.id ℝ (V y), contMDiff_id.clm_bundle_id⟩
  have hh := HomBundle.General.homBundleCovariantDerivativeGen_apply I M F V F V cov cov Id Y x v
  change HomBundle.General.homBundleCovariantDerivativeGen I M F V F V cov cov
    (fun y => ContinuousLinearMap.id ℝ (V y)) x v (Y x) = cov Y x v - cov Y x v at hh
  simpa only [hY, sub_self, Pi.zero_apply, zero_apply] using hh

end Identity

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

omit [IsContMDiffRiemannianBundle I 1 F V] in
theorem mvfderiv_trace_of_isMetricCompatible
    (cov : CovariantDerivative I F V)
    {A : ∀ y, V y →L[ℝ] V y} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(ℝ, F →L[ℝ] F))
      (fun y => (⟨y, A y⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y => LinearMap.trace ℝ (V y) (A y).toLinearMap) x v =
      LinearMap.trace ℝ (V x)
        (HomBundle.General.homBundleCovariantDerivativeGen I M F V F V cov cov A x v).toLinearMap := by
  exact DifferentialGeometry.Geometry.Connection.mvfderiv_trace_eq_trace_covariantDerivative (I := I) cov hA v

end DifferentialGeometry.Geometry.Connection.TensorNabla
