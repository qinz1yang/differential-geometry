module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Topology.Instances.Matrix
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.TimeCoefficientContinuity
public import DifferentialGeometry.Analysis.Calculus.Matrix.Inverse

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Filter Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff _root_.Topology Bundle BigOperators Matrix

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

section FrameInverseMetric

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem mvfderiv_metricPairing_eq_zero_of_metricCompatible {n : ℕ} {x : M} {w : TangentSpace I x}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {g : SmoothRiemannianMetric I M}
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (V : Fin n → (y : M) → TangentSpace I y)
    (hV : ∀ a, MDiffAt (fun y => (⟨y, V a y⟩ : TotalSpace E (TangentSpace I : M → Type _))) x)
    (hpar : ∀ a, cov (V a) x w = 0) (a b : Fin n) :
    mvfderiv I (fun p => g.inner p (V a p) (V b p)) x w = 0 := by
  have h := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
    (I := I) hmc (x := x) w (hV a) (hV b)
  rw [hpar a, hpar b] at h
  simpa using h

theorem mvfderiv_basisInvMetric_eq_zero_of_parallel_frame {n : ℕ} {x : M} {w : TangentSpace I x}
    (g : SmoothRiemannianMetric I M)
    (V : Fin n → (y : M) → TangentSpace I y)
    (basisOf : (p : M) → Module.Basis (Fin n) ℝ (TangentSpace I p))
    (hbasis : ∀ᶠ p in 𝓝 x, ∀ a, basisOf p a = V a p)
    (hV : ∀ a b, MDiffAt (fun p => g.inner p (V a p) (V b p)) x)
    (h0 : ∀ a b, mvfderiv I (fun p => g.inner p (V a p) (V b p)) x w = 0)
    (i j : Fin n) :
    mvfderiv I (fun p => basisInvMetric (I := I) g p (basisOf p) i j) x w = 0 := by
  classical
  let Gram : M → Matrix (Fin n) (Fin n) ℝ :=
    fun p => Matrix.of (fun a b => g.inner p (V a p) (V b p))
  have hGram : ∀ a b, MDiffAt (fun p => Gram p a b) x := fun a b => hV a b
  have hGram0 : ∀ a b, mvfderiv I (fun p => Gram p a b) x w = 0 := fun a b => h0 a b
  have hbx : ∀ a, basisOf x a = V a x := hbasis.self_of_nhds
  have hprod : Matrix.of (basisInvMetric (I := I) g x (basisOf x)) * Gram x = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [Gram, Matrix.of_apply, hbx] using
      (basisInvMetric_isInverse (I := I) g x (basisOf x) a b).1
  have hdet : (Gram x).det ≠ 0 := Matrix.det_ne_zero_of_left_inverse hprod
  have hmain := DifferentialGeometry.Analysis.mvfderiv_matrix_inv_eq_zero_of_entry_mvfderiv_eq_zero (I := I)
    (G := Gram) hGram hGram0 hdet i j
  have heq : (fun p => basisInvMetric (I := I) g p (basisOf p) i j)
      =ᶠ[𝓝 x] (fun p => (Gram p)⁻¹ i j) := by
    filter_upwards [hbasis] with p hp
    have hmat : Matrix.of (fun a b => g.inner p (basisOf p a) (basisOf p b)) = Gram p := by
      ext a b
      simp only [Gram, Matrix.of_apply]
      rw [hp a, hp b]
    rw [basisInvMetric_eq_matrix_inv (I := I) g (basisOf p), hmat]
  rw [DifferentialGeometry.Analysis.mvfderiv_congr_of_eventuallyEq heq]
  exact hmain

theorem mvfderiv_basisInvMetric_eq_zero_of_metricCompatible_parallel_frame {n : ℕ} {x : M}
    {w : TangentSpace I x}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {g : SmoothRiemannianMetric I M}
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (V : Fin n → (y : M) → TangentSpace I y)
    (basisOf : (p : M) → Module.Basis (Fin n) ℝ (TangentSpace I p))
    (hbasis : ∀ᶠ p in 𝓝 x, ∀ a, basisOf p a = V a p)
    (hV : ∀ a b, MDiffAt (fun p => g.inner p (V a p) (V b p)) x)
    (hVs : ∀ a, MDiffAt (fun y => (⟨y, V a y⟩ : TotalSpace E (TangentSpace I : M → Type _))) x)
    (hpar : ∀ a, cov (V a) x w = 0) (i j : Fin n) :
    mvfderiv I (fun p => basisInvMetric (I := I) g p (basisOf p) i j) x w = 0 :=
  mvfderiv_basisInvMetric_eq_zero_of_parallel_frame (I := I) g V basisOf hbasis hV
    (fun a b => by
      have h := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
        (I := I) hmc (x := x) w (hVs a) (hVs b)
      rw [hpar a, hpar b] at h
      simpa using h)
    i j

end FrameInverseMetric

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
