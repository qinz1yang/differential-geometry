module

public import DifferentialGeometry.Geometry.Metric.InverseTimeDerivative
public import DifferentialGeometry.Analysis.Calculus.MatrixRiccati

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature (vec2)
open scoped Manifold ContDiff BigOperators

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem hasDerivWithinAt_metricTracePair0SAt
    {x : M} {t : ℝ} {J : Set ℝ}
    (g : ℝ → SmoothRiemannianMetric I M)
    (gdot : Tensor0SSpace (I := I) 2 x)
    (T : ℝ → Tensor0SSpace (I := I) 2 x)
    (Tdot : Tensor0SSpace (I := I) 2 x)
    (hg : ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun r => (g r).inner x v w) (gdot (vec2 (I := I) v w)) J t)
    (hT : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivWithinAt (fun r => T r v) (Tdot v) J t) :
    HasDerivWithinAt (fun r => metricTracePair0SAt (I := I) (g r) (T r))
      (-(DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (g t) x 2 gdot (T t)) +
        metricTracePair0SAt (I := I) (g t) Tdot) J t := by
  classical
  let basis := Module.finBasis ℝ (TangentSpace I x)
  let G : ℝ → Matrix (Fin (Module.finrank ℝ (TangentSpace I x)))
      (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ :=
    fun r => Matrix.of fun i j => (g r).inner x (basis i) (basis j)
  let B : ℝ → Matrix (Fin (Module.finrank ℝ (TangentSpace I x)))
      (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ :=
    fun r => Matrix.of fun i j => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) (g r) x basis i j
  let Tmat : ℝ → Matrix (Fin (Module.finrank ℝ (TangentSpace I x)))
      (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ :=
    fun r => Matrix.of fun i j =>
      T r (DifferentialGeometry.Geometry.Curvature.vec2 (basis j) (basis i))
  let Gdot : Matrix (Fin (Module.finrank ℝ (TangentSpace I x)))
      (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ :=
    Matrix.of fun i j => gdot (DifferentialGeometry.Geometry.Curvature.vec2 (basis i) (basis j))
  let TdotMat : Matrix (Fin (Module.finrank ℝ (TangentSpace I x)))
      (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ :=
    Matrix.of fun i j => Tdot (DifferentialGeometry.Geometry.Curvature.vec2 (basis j) (basis i))
  have hG : HasDerivWithinAt G Gdot J t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    apply hasDerivWithinAt_pi.mpr
    intro j
    simpa [G, Gdot] using hg (basis i) (basis j)
  have hB : HasDerivWithinAt B (-(B t * Gdot * B t)) J t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    apply hasDerivWithinAt_pi.mpr
    intro j
    have h := Metric.basisInvMetric_hasDerivWithinAt (I := I) g x basis
      (fun a b => gdot (DifferentialGeometry.Geometry.Curvature.vec2 (basis a) (basis b)))
      J t (fun a b => hg (basis a) (basis b)) i j
    have hderiv : (-(B t * Gdot * B t)) i j =
        -(∑ a, ∑ b, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) (g t) x basis i a *
          gdot (DifferentialGeometry.Geometry.Curvature.vec2 (basis a) (basis b)) *
            DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) (g t) x basis b j) := by
      simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [B, Gdot, Matrix.of_apply]
    simpa [B, hderiv] using h
  have hT : HasDerivWithinAt Tmat TdotMat J t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    apply hasDerivWithinAt_pi.mpr
    intro j
    simpa [Tmat, TdotMat] using
      hT (DifferentialGeometry.Geometry.Curvature.vec2 (basis j) (basis i))
  have hGsym : (G t).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    exact (g t).symm x (basis j) (basis i)
  have hBinv : B t = (G t)⁻¹ := by
    have hleft : B t * G t = 1 := by
      ext i j
      change (∑ k, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) (g t) x basis i k *
        (g t).inner x (basis k) (basis j)) = (if i = j then 1 else 0)
      exact (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) (g t) x basis i j).1
    exact (Matrix.inv_eq_left_inv hleft).symm
  have hfirst : (B t * TdotMat).trace =
      metricTracePair0SAt (I := I) (g t) Tdot := by
    rw [metricTracePair0SAt_eq_sum_basis (I := I) (g t) basis
      (fun i j => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) (g t) x basis i j)
      (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) (g t) x basis) Tdot]
    simp [Matrix.trace, Matrix.mul_apply, B, TdotMat]
  have hinner : ((B t * Gdot * B t) * Tmat t).trace =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (g t) x 2 gdot (T t) := by
    let Bmat : Matrix (Fin (Module.finrank ℝ (TangentSpace I x)))
        (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ :=
      Matrix.of fun i j => T t (DifferentialGeometry.Geometry.Curvature.vec2 (basis i) (basis j))
    have hTmat : Tmat t = Matrix.transpose Bmat := by
      ext i j
      simp [Tmat, Bmat]
    rw [hBinv, hTmat]
    rw [trace_inv_mul_eq_sum (G t) Gdot Bmat hGsym]
    rw [← hBinv]
    exact (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_two_eq_coord (I := I) (g t) x basis (B t)
      (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) (g t) x basis) gdot (T t)).symm
  have hfun : (fun r => (B r * Tmat r).trace) =
      fun r => metricTracePair0SAt (I := I) (g r) (T r) := by
    funext r
    rw [metricTracePair0SAt_eq_sum_basis (I := I) (g r) basis
      (fun i j => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) (g r) x basis i j)
      (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) (g r) x basis) (T r)]
    simp [Matrix.trace, Matrix.mul_apply, B, Tmat]
  have hderiv : (-(B t * Gdot * B t) * Tmat t + B t * TdotMat).trace =
      -DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (g t) x 2 gdot (T t) +
        metricTracePair0SAt (I := I) (g t) Tdot := by
    rw [Matrix.trace_add, Matrix.neg_mul, Matrix.trace_neg, hfirst, hinner]
  have hmain := hasDerivWithinAt_trace_mul B Tmat (-(B t * Gdot * B t)) TdotMat J t hB hT
  rw [hfun] at hmain
  simpa only [hderiv] using hmain


theorem hasDerivAt_metricTracePair0SAt
    {x : M} {t : ℝ}
    (g : ℝ → SmoothRiemannianMetric I M)
    (gdot : Tensor0SSpace (I := I) 2 x)
    (T : ℝ → Tensor0SSpace (I := I) 2 x)
    (Tdot : Tensor0SSpace (I := I) 2 x)
    (hg : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w) (gdot (vec2 (I := I) v w)) t)
    (hT : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivAt (fun r => T r v) (Tdot v) t) :
    HasDerivAt (fun r => metricTracePair0SAt (I := I) (g r) (T r))
      (-(DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (g t) x 2 gdot (T t)) +
        metricTracePair0SAt (I := I) (g t) Tdot) t :=
  (hasDerivWithinAt_metricTracePair0SAt (J := Set.univ) g gdot T Tdot
    (fun v w => (hg v w).hasDerivWithinAt) (fun v => (hT v).hasDerivWithinAt)).hasDerivAt
      (by simp)

theorem hasDerivWithinAt_metricTracePair0SAt_const
    {x : M} {t : ℝ} {J : Set ℝ}
    (g : ℝ → SmoothRiemannianMetric I M)
    (gdot T : Tensor0SSpace (I := I) 2 x)
    (hg : ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun r => (g r).inner x v w) (gdot (vec2 (I := I) v w)) J t) :
    HasDerivWithinAt (fun r => metricTracePair0SAt (I := I) (g r) T)
      (-(DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (g t) x 2 gdot T)) J t := by
  have h := hasDerivWithinAt_metricTracePair0SAt g gdot (fun _ => T) 0 hg
    (fun v => hasDerivWithinAt_const t J (T v))
  simpa only [metricTracePair0SAt, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_zero, add_zero] using h

theorem hasDerivAt_metricTracePair0SAt_const
    {x : M} {t : ℝ}
    (g : ℝ → SmoothRiemannianMetric I M)
    (gdot T : Tensor0SSpace (I := I) 2 x)
    (hg : ∀ v w : TangentSpace I x,
      HasDerivAt (fun r => (g r).inner x v w) (gdot (vec2 (I := I) v w)) t) :
    HasDerivAt (fun r => metricTracePair0SAt (I := I) (g r) T)
      (-(DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (g t) x 2 gdot T)) t :=
  (hasDerivWithinAt_metricTracePair0SAt_const (J := Set.univ) g gdot T
    (fun v w => (hg v w).hasDerivWithinAt)).hasDerivAt (by simp)

end DifferentialGeometry.Geometry.Operator

end
