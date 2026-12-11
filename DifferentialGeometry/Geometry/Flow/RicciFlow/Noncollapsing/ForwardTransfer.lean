module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Noncollapsing.Defs
public import DifferentialGeometry.Geometry.Metric.ForwardTransfer
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Noncollapsing

end DifferentialGeometry.RicciFlow.Noncollapsing

namespace DifferentialGeometry.RicciFlow.Noncollapsing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem inner_le_exp_mul_inner_of_rmNormSq_le
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} (hS : IsSolutionOn (I := I) S D)
    {T t ρ : ℝ} (hρ : 0 < ρ) (hslab : Icc T t ⊆ D.carrier) (hreg : Ioo T t ⊆ D.regular)
    {y : M} (hcurv : ∀ u ∈ Icc T t, ρ ^ 4 * FlowMetricBall.rmNormSq S u y ≤ 1)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc T t) (hs₂ : s₂ ∈ Icc T t) (v : TangentSpace I y) :
    (S.metric s₁).inner y v v ≤
      Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * |s₁ - s₂|)) *
        (S.metric s₂).inner y v v := by
  have hsqrt : Real.sqrt (1 / ρ ^ 4) = 1 / ρ ^ 2 := by
    have hr : 0 < ρ ^ 2 := sq_pos_of_pos hρ
    rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring]
    rw [show 1 / (ρ ^ 2) ^ 2 = (1 / ρ ^ 2) ^ 2 by field_simp]
    rw [Real.sqrt_sq_eq_abs, abs_of_pos (one_div_pos.mpr hr)]
  have hexp := inner_le_exp_mul_inner_of_abs_deriv_le S.metric
    (K := 2 * ((Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2)) y v (fun q hq => by
      have hnorm : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric q) y 4
          (S.rm04 q y) ≤ 1 / ρ ^ 4 := by
        apply (le_div_iff₀ (pow_pos hρ 4)).2
        simpa only [mul_comm, FlowMetricBall.rmNormSq] using hcurv q hq
      have hr := DifferentialGeometry.Geometry.Metric.Family.ricci_quadratic_form_bound_of_solution_curvature_bound (I := I) S y v hnorm
      rw [hsqrt] at hr
      have hr' : |ricciTensor (I := I) (S.metric q) y v v| ≤
          (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * (S.metric q).inner y v v := by
        simpa only [div_eq_mul_inv, one_mul] using hr
      refine ⟨_, metricPDE_Icc S hS hslab hreg q hq y v v, ?_⟩
      rw [abs_mul]
      norm_num
      nlinarith [hr']) hs₁ hs₂
  simpa only [mul_assoc] using hexp

variable [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem volume_riemannianBallOf_le_exp_mul_of_rmNormSq_le
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} (hS : IsSolutionOn (I := I) S D)
    {T t ρ : ℝ} (hρ : 0 < ρ) (hTt : T ≤ t) (hslab : Icc T t ⊆ D.carrier)
    (hreg : Ioo T t ⊆ D.regular) (x : M)
    (hcurv : ∀ u ∈ Icc T t, ∀ y ∈ riemannianBallOf (S.metric T) x ρ,
      ρ ^ 4 * FlowMetricBall.rmNormSq S u y ≤ 1) :
    riemannianVolumeMeasure (I := I) (M := M) (S.metric T)
        (riemannianBallOf (S.metric T) x ρ) ≤
      ENNReal.ofReal (Real.exp ((Module.finrank ℝ E : ℝ) *
          ((Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * (t - T)))) *
        riemannianVolumeMeasure (I := I) (M := M) (S.metric t)
          (riemannianBallOf (S.metric t) x
            (Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * (t - T)) * ρ)) := by
  set A : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * (t - T) with hA
  have hT : T ∈ Icc T t := left_mem_Icc.mpr hTt
  have ht : t ∈ Icc T t := right_mem_Icc.mpr hTt
  have habs₁ : |t - T| = t - T := abs_of_nonneg (sub_nonneg.mpr hTt)
  have habs₂ : |T - t| = t - T := by rw [abs_sub_comm, habs₁]
  have hup : ∀ y ∈ riemannianBallOf (S.metric T) x ρ, ∀ v : TangentSpace I y,
      (S.metric t).inner y v v ≤ Real.exp (2 * A) * (S.metric T).inner y v v := by
    intro y hy v
    simpa only [habs₁] using
      inner_le_exp_mul_inner_of_rmNormSq_le hS hρ hslab hreg (hcurv · · y hy) ht hT v
  have hdown : ∀ y ∈ riemannianBallOf (S.metric T) x ρ, ∀ v : TangentSpace I y,
      (S.metric T).inner y v v ≤ Real.exp (2 * A) * (S.metric t).inner y v v := by
    intro y hy v
    simpa only [habs₂] using
      inner_le_exp_mul_inner_of_rmNormSq_le hS hρ hslab hreg (hcurv · · y hy) hT ht v
  have hsqrt : Real.sqrt (Real.exp (2 * A)) = Real.exp A := by
    rw [show 2 * A = A + A by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos A).le]
  have hsqrtPow : Real.sqrt (Real.exp (2 * A) ^ Module.finrank ℝ E) =
      Real.exp ((Module.finrank ℝ E : ℝ) * A) := by
    rw [← Real.exp_nat_mul, show (Module.finrank ℝ E : ℝ) * (2 * A) =
      (Module.finrank ℝ E : ℝ) * A + (Module.finrank ℝ E : ℝ) * A by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have hsub : riemannianBallOf (S.metric T) x ρ ⊆
      riemannianBallOf (S.metric t) x (Real.exp A * ρ) := by
    simpa only [hsqrt] using
      Geometry.Metric.riemannianBallOf_subset_of_inner_le_mul (S.metric T) (S.metric t) x
        (Real.exp_pos (2 * A)) hup
  have hmeas : MeasurableSet (riemannianBallOf (S.metric T) x ρ) :=
    (isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (S.metric T) x)
      continuous_const).measurableSet
  have hrestrict := DifferentialGeometry.Analysis.Integration.Measure.Riemannian.volumeMeasure_restrict_le
    (I := I) (M := M) (S.metric t) (S.metric T)
    (Q := Real.exp (2 * A)) (Real.exp_pos (2 * A)) hmeas hdown
  have hvol := Measure.le_iff.mp hrestrict
    (riemannianBallOf (S.metric T) x ρ) hmeas
  simp only [Measure.restrict_apply hmeas, smul_apply, smul_eq_mul,
    inter_self] at hvol
  rw [hsqrtPow] at hvol
  exact hvol.trans (mul_le_mul' le_rfl (measure_mono hsub))

theorem FlowMetricBall.isKappaNoncollapsed_of_earlier_ball_of_rmNormSq_le
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} (hS : IsSolutionOn (I := I) S D)
    {T t : Analysis.TimeInterval.RealTimeInterval.FlowTime D} (B₀ : FlowMetricBall S T) (B : FlowMetricBall S t)
    (hcenter : B.center = B₀.center) {θ L κ : ℝ} (hTt : (T : ℝ) ≤ t)
    (hθ : (t : ℝ) - T ≤ θ * B₀.radius ^ 2)
    (hL : Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * θ) ≤ L)
    (hradius : B.radius = L * B₀.radius)
    (hslab : Icc (T : ℝ) t ⊆ D.carrier) (hreg : Ioo (T : ℝ) t ⊆ D.regular)
    (hcurv : ∀ u ∈ Icc (T : ℝ) t, ∀ y ∈ B₀.set,
      B₀.radius ^ 4 * FlowMetricBall.rmNormSq S u y ≤ 1)
    (hB₀ : B₀.IsKappaNoncollapsed κ) :
    B.IsKappaNoncollapsed
      (κ / (L ^ Module.finrank ℝ E * Real.exp ((Module.finrank ℝ E : ℝ) ^ 3 * θ))) := by
  set n : ℕ := Module.finrank ℝ E with hn
  set ρ : ℝ := B₀.radius with hρdef
  have hρ : 0 < ρ := B₀.radius_pos
  have hLpos : 0 < L := (Real.exp_pos _).trans_le hL
  set A : ℝ := (n : ℝ) ^ 2 / ρ ^ 2 * ((t : ℝ) - T) with hA
  have hAθ : A ≤ (n : ℝ) ^ 2 * θ := by
    have hq : ((t : ℝ) - T) / ρ ^ 2 ≤ θ := (div_le_iff₀ (by positivity)).mpr hθ
    calc
      A = (n : ℝ) ^ 2 * (((t : ℝ) - T) / ρ ^ 2) := by rw [hA]; ring
      _ ≤ (n : ℝ) ^ 2 * θ := mul_le_mul_of_nonneg_left hq (by positivity)
  have hvol := volume_riemannianBallOf_le_exp_mul_of_rmNormSq_le hS hρ hTt hslab hreg
    B₀.center hcurv
  have hsub :
      riemannianBallOf (S.metric (t : ℝ)) B₀.center (Real.exp A * ρ) ⊆ B.set := by
    intro y hy
    change riemannianEDistOf (S.metric (t : ℝ)) B.center y < ENNReal.ofReal B.radius
    rw [hcenter, hradius]
    refine hy.trans_le (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hAθ).trans hL) hρ.le
  have hexp : Real.exp ((n : ℝ) * A) ≤ Real.exp ((n : ℝ) ^ 3 * θ) := by
    apply Real.exp_le_exp.mpr
    calc
      (n : ℝ) * A ≤ (n : ℝ) * ((n : ℝ) ^ 2 * θ) :=
        mul_le_mul_of_nonneg_left hAθ (Nat.cast_nonneg n)
      _ = (n : ℝ) ^ 3 * θ := by ring
  set e : ℝ := Real.exp ((n : ℝ) ^ 3 * θ) with he
  have hepos : 0 < e := Real.exp_pos _
  have hbound : ENNReal.ofReal κ * ENNReal.ofReal ρ ^ n ≤ ENNReal.ofReal e * B.volume := by
    calc
      ENNReal.ofReal κ * ENNReal.ofReal ρ ^ n ≤ B₀.volume := hB₀.2
      _ = riemannianVolumeMeasure (I := I) (M := M) (S.metric (T : ℝ))
          (riemannianBallOf (S.metric (T : ℝ)) B₀.center ρ) := rfl
      _ ≤ _ := hvol
      _ ≤ ENNReal.ofReal e * B.volume :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) (measure_mono hsub)
  refine ⟨div_pos hB₀.1 (mul_pos (pow_pos hLpos n) hepos), ?_⟩
  have hkey : ENNReal.ofReal e *
      (ENNReal.ofReal (κ / (L ^ n * e)) * ENNReal.ofReal B.radius ^ n) =
        ENNReal.ofReal κ * ENNReal.ofReal ρ ^ n := by
    rw [← ENNReal.ofReal_pow (B.radius_pos.le), ← ENNReal.ofReal_pow hρ.le,
      ← ENNReal.ofReal_mul (div_nonneg hB₀.1.le (mul_pos (pow_pos hLpos n) hepos).le),
      ← ENNReal.ofReal_mul hepos.le, ← ENNReal.ofReal_mul hB₀.1.le, hradius]
    congr 1
    field_simp
    ring
  rw [← hkey] at hbound
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hepos).ne' ENNReal.ofReal_ne_top).mp
    hbound

end DifferentialGeometry.RicciFlow.Noncollapsing
