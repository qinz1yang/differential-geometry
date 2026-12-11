module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Scalar
public import DifferentialGeometry.Geometry.Metric.Scaling

public section


namespace DifferentialGeometry.Geometry.Connection

noncomputable section

open _root_.Bundle
open scoped _root_.Bundle Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] in
private theorem directionalDeriv_const_mul_ne
    (X : (p : M) -> TangentSpace I p) (f : M -> Real) (x : M)
    {c : Real} (hc : c ≠ 0) :
    mvfderiv (I := I) ((fun y : M => c * f y)) (x) ((X) (x)) =
      c * mvfderiv (I := I) (f) (x) ((X) (x)) := by
  change mvfderiv (I := I) ((c • f)) (x) ((X) (x)) =
    c * mvfderiv (I := I) (f) (x) ((X) (x))
  rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv I (c • f) x (X x),
    DifferentialGeometry.mvfderiv_real_eq_mfderiv I f x (X x)]
  have hcsm : mfderiv I 𝓘(ℝ, ℝ) (c • f) x = c • mfderiv I 𝓘(ℝ, ℝ) f x := by
    by_cases hf : MDifferentiableAt I 𝓘(Real, Real) f x
    · simpa using
        (const_smul_mfderiv (I := I) (f := f) (z := x) hf c)
    · have hcf : ¬ MDifferentiableAt I 𝓘(Real, Real) (c • f) x := by
        intro h
        have hinv : MDifferentiableAt I 𝓘(Real, Real) (c⁻¹ • (c • f)) x :=
          h.const_smul c⁻¹
        have heq : (c⁻¹ • (c • f) : M -> Real) = f := by
          funext y
          simp [Pi.smul_apply, smul_eq_mul, hc]
        exact hf (by simpa [heq] using hinv)
      rw [mfderiv_zero_of_not_mdifferentiableAt hf,
        mfderiv_zero_of_not_mdifferentiableAt hcf]
      rw [smul_zero]
      rfl
  rw [hcsm]
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem koszulScalar_scaleMetric
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (X Y Z : (p : M) -> TangentSpace I p) (x : M) :
    koszulScalar (I := I) (scaleMetric (I := I) c hc g) X Y Z x =
      c * koszulScalar (I := I) g X Y Z x := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have hYZ :
      mvfderiv (I := I) ((fun y : M => c * g.inner y (Y y) (Z y))) (x) ((X) (x)) =
        c * mvfderiv (I := I) ((fun y : M => g.inner y (Y y) (Z y))) (x) ((X) (x)) :=
    directionalDeriv_const_mul_ne (I := I) X
      (fun y : M => g.inner y (Y y) (Z y)) x hcne
  have hZX :
      mvfderiv (I := I) ((fun y : M => c * g.inner y (Z y) (X y))) (x) ((Y) (x)) =
        c * mvfderiv (I := I) ((fun y : M => g.inner y (Z y) (X y))) (x) ((Y) (x)) :=
    directionalDeriv_const_mul_ne (I := I) Y
      (fun y : M => g.inner y (Z y) (X y)) x hcne
  have hXY :
      mvfderiv (I := I) ((fun y : M => c * g.inner y (X y) (Y y))) (x) ((Z) (x)) =
        c * mvfderiv (I := I) ((fun y : M => g.inner y (X y) (Y y))) (x) ((Z) (x)) :=
    directionalDeriv_const_mul_ne (I := I) Z
      (fun y : M => g.inner y (X y) (Y y)) x hcne
  unfold koszulScalar
  simp only [scaleMetric_inner]
  rw [hYZ, hZX, hXY]
  ring

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem metricSharp_scaleMetric_smul
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (x : M)
    (alpha : Module.Dual Real (TangentSpace I x)) :
    DifferentialGeometry.Geometry.Metric.metricSharp (I := I) (scaleMetric (I := I) c hc g) x (c • alpha) =
      DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x alpha := by
  apply DifferentialGeometry.Geometry.Metric.metricFlatLinear_injective (I := I) g x
  ext w
  simp only [DifferentialGeometry.Geometry.Metric.metricFlatLinear_apply]
  have hraw := DifferentialGeometry.Geometry.Metric.inner_metricSharp (I := I)
    (scaleMetric (I := I) c hc g) x (c • alpha) w
  have hscaled :
      c * g.inner x
          (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) (scaleMetric (I := I) c hc g) x (c • alpha)) w =
        c * alpha w := by
    simpa [scaleMetric_inner, smul_eq_mul] using hraw
  have hcancel :
      g.inner x
          (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) (scaleMetric (I := I) c hc g) x (c • alpha)) w =
        alpha w :=
    mul_left_cancel₀ (ne_of_gt hc) hscaled
  calc
    g.inner x
        (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) (scaleMetric (I := I) c hc g) x (c • alpha)) w =
        alpha w := hcancel
    _ = g.inner x (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x alpha) w :=
        (DifferentialGeometry.Geometry.Metric.inner_metricSharp (I := I) g x alpha w).symm

omit [SigmaCompactSpace M] [T2Space M] in
omit [CompleteSpace E] in
theorem lcConn_scaleMetric_apply
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (Y : (p : M) → TangentSpace I p) (x : M)
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    leviCivitaConnection (scaleMetric c hc g) Y x v =
      leviCivitaConnection g Y x v := by
  apply DifferentialGeometry.Geometry.Metric.metricFlatLinear_injective g x
  ext w
  simp only [DifferentialGeometry.Geometry.Metric.metricFlatLinear_apply]
  let X := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x v)
  have hX := DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self (I := I) x v
  have hleft := leviCivitaConnection_inner_eq_koszulScalar_tangent
    (scaleMetric c hc g) X Y x hX hY w
  have hright := leviCivitaConnection_inner_eq_koszulScalar_tangent g X Y x hX hY w
  simp only [X, TensorNabla.tangentConstInChart_self_continuousLinearMapAt, scaleMetric_inner,
    koszulScalar_scaleMetric] at hleft hright
  apply mul_left_cancel₀ (ne_of_gt hc)
  rw [hleft, hright]
  ring

omit [SigmaCompactSpace M] [T2Space M] in
omit [CompleteSpace E] in
theorem lcConn_scaleMetric
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M) :
    leviCivitaConnection (I := I) (scaleMetric (I := I) c hc g) =
      leviCivitaConnection (I := I) g := by
  ext Y x v
  by_cases hY : MDiffAt (T% Y) x
  · exact lcConn_scaleMetric_apply c hc g Y x hY v
  · simp [leviCivitaConnection, CovariantDerivative.leviCivitaConnection,
      CovariantDerivative.leviCivitaAux, hY]

end

end DifferentialGeometry.Geometry.Connection
