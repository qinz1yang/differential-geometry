module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative

public section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry

namespace Geometry.Metric

theorem edistOf_le_of_differential_contracting
    {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [NormedAddCommGroup F] [NormedSpace Real F] [TopologicalSpace H]
    {I : ModelWithCorners Real E H} [TopologicalSpace G] {J : ModelWithCorners Real F G}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J N} {f : M → N}
    (hf : ContMDiff I J ∞ f)
    (hmetric : ∀ x (v : TangentSpace I x),
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ g.inner x v v)
    (x y : M) :
    riemannianEDistOf h (f x) (f y) ≤ riemannianEDistOf g x y := by
  rw [edistOf_iInf, edistOf_iInf]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  have hmap : ContMDiff (𝓡∂ 1) J 1 (γ.map hf.continuous) := by
    change ContMDiff (𝓡∂ 1) J 1 (f ∘ γ)
    exact (hf.of_le (by simp)).comp hγ
  refine iInf_le_of_le (γ.map hf.continuous) (iInf_le_of_le hmap ?_)
  apply lintegral_mono
  intro t
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have hd : mfderiv (𝓡∂ 1) J (γ.map hf.continuous) t 1 =
      mfderiv I J f (γ t) (mfderiv (𝓡∂ 1) I γ t 1) := by
    change mfderiv (𝓡∂ 1) J (f ∘ γ) t 1 = _
    exact mfderiv_comp_apply t (hf.mdifferentiable (by simp) (γ t))
      (hγ.mdifferentiable one_ne_zero t) 1
  change h.inner (f (γ t)) (mfderiv (𝓡∂ 1) J (γ.map hf.continuous) t 1)
    (mfderiv (𝓡∂ 1) J (γ.map hf.continuous) t 1) ≤ _
  rw [hd]
  exact hmetric (γ t) _

end Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem riemannianEDistOf_eq_riemannianEDist
    [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x y : M) :
    riemannianEDistOf (I := I) g x y = riemannianEDist I x y := by
  rw [edistOf_iInf (I := I) g x y]
  rw [Manifold.riemannianEDist_def]
  refine iInf_congr fun γ => ?_
  refine iInf_congr fun hγ => ?_
  refine lintegral_congr fun t => ?_
  rw [hEnorm]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem edistOf_mono
    (g h : SmoothRiemannianMetric I M)
    (hgh : ∀ x v, g.inner x v v ≤ h.inner x v v)
    (x y : M) :
    riemannianEDistOf (I := I) g x y ≤
      riemannianEDistOf (I := I) h x y := by
  rw [edistOf_iInf, edistOf_iInf]
  refine iInf_mono fun γ => ?_
  refine iInf_mono fun hγ => ?_
  refine lintegral_mono fun t => ?_
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hgh (γ t) _))

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem edistOf_scale
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (x y : M) :
    riemannianEDistOf (I := I) (scaleMetric (I := I) c hc g) x y =
      ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf (I := I) g x y := by
  rw [edistOf_iInf, edistOf_iInf]
  let a : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt c)
  have ha0 : a ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 hc))
  have hatop : a ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  change
    (⨅ (γ : Path x y) (_ : CMDiff 1 γ),
      ∫⁻ t, ENNReal.ofReal (Real.sqrt
        ((scaleMetric (I := I) c hc g).inner
          (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1))) =
      a * ⨅ (γ : Path x y) (_ : CMDiff 1 γ),
        ∫⁻ t, ENNReal.ofReal (Real.sqrt
          (g.inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1))))
  rw [ENNReal.mul_iInf_of_ne ha0 hatop]
  refine iInf_congr fun γ => ?_
  rw [ENNReal.mul_iInf_of_ne ha0 hatop]
  refine iInf_congr fun hγ => ?_
  rw [← lintegral_const_mul' a _ hatop]
  refine lintegral_congr fun t => ?_
  simp only [scaleMetric_inner]
  rw [Real.sqrt_mul hc.le]
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg c)]

theorem edistOf_le_of_quad
    (g h : SmoothRiemannianMetric I M) {c : Real} (hc : 0 < c)
    (hu : ∀ x v, h.inner x v v ≤ c * g.inner x v v)
    (x y : M) :
    riemannianEDistOf (I := I) h x y ≤
      ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf (I := I) g x y := by
  calc
    riemannianEDistOf (I := I) h x y ≤
        riemannianEDistOf (I := I) (scaleMetric (I := I) c hc g) x y :=
      edistOf_mono h (scaleMetric (I := I) c hc g)
        (by
          intro z v
          simpa only [scaleMetric_inner] using hu z v)
        x y
    _ = ENNReal.ofReal (Real.sqrt c) *
        riemannianEDistOf (I := I) g x y :=
      edistOf_scale c hc g x y

theorem le_edistOf_of_quad
    (g h : SmoothRiemannianMetric I M) {c : Real} (hc : 0 < c)
    (hl : ∀ x v, c * g.inner x v v ≤ h.inner x v v)
    (x y : M) :
    ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf (I := I) g x y ≤
      riemannianEDistOf (I := I) h x y := by
  calc
    ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf (I := I) g x y =
        riemannianEDistOf (I := I) (scaleMetric (I := I) c hc g) x y :=
      (edistOf_scale c hc g x y).symm
    _ ≤ riemannianEDistOf (I := I) h x y :=
      edistOf_mono (scaleMetric (I := I) c hc g) h
        (by
          intro z v
          simpa only [scaleMetric_inner] using hl z v)
        x y

theorem edistBall_scale
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (x : M) (r : Real) :
    {y : M | riemannianEDistOf (I := I)
        (scaleMetric (I := I) c hc g) x y <
          ENNReal.ofReal (Real.sqrt c * r)} =
      {y : M | riemannianEDistOf (I := I) g x y < ENNReal.ofReal r} := by
  ext y
  simp only [Set.mem_ofPred_eq]
  rw [edistOf_scale]
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  let a : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt c)
  have ha0 : a ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 hc))
  have hatop : a ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  exact ENNReal.mul_lt_mul_iff_right ha0 hatop

theorem edistComparison_scaleMetric
    (g : SmoothRiemannianMetric I M) {ell : ℝ} (hell : 1 ≤ ell) (y z : M) :
    riemannianEDistOf (scaleMetric (I := I) (ell ^ 2)
        (pow_pos (lt_of_lt_of_le zero_lt_one hell) 2) g) y z =
      ENNReal.ofReal ell * riemannianEDistOf g y z := by
  rw [DifferentialGeometry.edistOf_scale (ell ^ 2)
    (pow_pos (lt_of_lt_of_le zero_lt_one hell) 2) g y z, Real.sqrt_sq (zero_le_one.trans hell)]

theorem abs_mvfderiv_affineHeight_le (g : SmoothRiemannianMetric I M) {η : M → ℝ} {x : M}
    (hη : MDifferentiableAt I 𝓘(ℝ, ℝ) η x) (a : ℝ) {R C : ℝ} (hR : 0 < R)
    (hC : ∀ u : TangentSpace I x, |mvfderiv I η x u| ≤ C * Real.sqrt (g.inner x u u))
    (u : TangentSpace I x) :
    |mvfderiv I (fun y => (η y - a) / R) x u| ≤
      C * Real.sqrt ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).inner x u u) := by
  rw [DifferentialGeometry.Analysis.mvfderiv_affineHeight hη a R u, sqrt_scaleMetric_inner g hR x u, abs_mul,
    abs_of_pos (inv_pos.mpr hR)]
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  calc R⁻¹ * |mvfderiv I η x u| ≤ R⁻¹ * (C * Real.sqrt (g.inner x u u)) :=
        mul_le_mul_of_nonneg_left (hC u) hRi.le
    _ = C * (R⁻¹ * Real.sqrt (g.inner x u u)) := by ring

section SimultaneousMetricAlignment

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace Real E'] [FiniteDimensional ℝ E']
variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners Real E' H'}
variable {M' : Type*} [MetricSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [Bundle.RiemannianBundle (fun x : M' => TangentSpace I' x)]
  [IsRiemannianManifold I' M']
  [IsContinuousRiemannianBundle E' (fun x : M' => TangentSpace I' x)]

omit [FiniteDimensional ℝ E'] [IsContinuousRiemannianBundle E' (fun x : M' => TangentSpace I' x)] in
theorem simultaneousMetricAlignment
    (g : SmoothRiemannianMetric I' M')
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) :
    ∀ a b : M', riemannianEDistOf g a b = ENNReal.ofReal (dist a b) := by
  intro a b
  rw [riemannianEDistOf_eq_riemannianEDist g hEnorm,
    ← IsRiemannianManifold.out (I := I'), edist_dist]

end SimultaneousMetricAlignment

end DifferentialGeometry

end
