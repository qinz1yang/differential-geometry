module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open Bundle Manifold Filter Set
open scoped Manifold ContDiff _root_.Topology Bundle BigOperators Matrix

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem mvfderiv_metricPairing_eq_zero_of_metricCompatible {n : ℕ} {x : M} {w : TangentSpace I x}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {g : SmoothRiemannianMetric I M}
    (hmc : IsMetricCompatible (I := I) cov g)
    (V : Fin n → (y : M) → TangentSpace I y)
    (hV : ∀ a, MDiffAt (fun y => (⟨y, V a y⟩ : Bundle.TotalSpace E (TangentSpace I : M → Type _))) x)
    (hpar : ∀ a, cov (V a) x w = 0) (a b : Fin n) :
    mvfderiv I (fun p => g.inner p (V a p) (V b p)) x w = 0 := by
  have h := IsMetricCompatible.mvfderiv_inner
    (I := I) hmc (x := x) w (hV a) (hV b)
  rw [hpar a, hpar b] at h
  simpa using h

end DifferentialGeometry.Geometry.Connection
