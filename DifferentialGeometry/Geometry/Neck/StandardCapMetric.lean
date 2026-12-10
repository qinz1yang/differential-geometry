module

public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.SmoothExtension
public import DifferentialGeometry.Geometry.Measure.Volume.BallLowerBound
public import DifferentialGeometry.Geometry.Neck.CapProfile
public import DifferentialGeometry.Geometry.Metric.Euclidean.Construction
public import DifferentialGeometry.Geometry.Metric.RadialField
public import DifferentialGeometry.Geometry.Metric.RoundNormal

@[expose] public section

noncomputable section

open Bundle Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian MeasureTheory
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Geometry.Neck

abbrev StandardCapMetric.E3 := EuclideanSpace ℝ (Fin 3)
abbrev StandardCapMetric.E4 := EuclideanSpace ℝ (Fin 4)

def metricField : StandardCapMetric.E3 → StandardCapMetric.E3 →L[ℝ] StandardCapMetric.E3 →L[ℝ] ℝ := by
  classical
  let b : StandardCapMetric.E3 →L[ℝ] StandardCapMetric.E3 →L[ℝ] ℝ := innerSL ℝ
  exact Function.update (radialBilinearField warpingFunction) 0 b

@[simp] theorem metricField_zero (v w : StandardCapMetric.E3) : metricField 0 v w = ⟪v, w⟫_ℝ := by
  simp only [metricField, Function.update_self]
  rfl

theorem metricField_of_ne_zero {x : StandardCapMetric.E3} (hx : x ≠ 0) :
    metricField x = radialBilinearField warpingFunction x := by
  simp [metricField, hx]

theorem metricField_symm (x v w : StandardCapMetric.E3) : metricField x v w = metricField x w v := by
  by_cases hx : x = 0
  · subst x
    simp only [metricField_zero, real_inner_comm]
  · rw [metricField_of_ne_zero hx]
    exact radialBilinearField_symm _ _ _ _

theorem metricField_pos (x : StandardCapMetric.E3) {v : StandardCapMetric.E3} (hv : v ≠ 0) : 0 < metricField x v v := by
  by_cases hx : x = 0
  · subst x
    rw [metricField_zero]
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  · rw [metricField_of_ne_zero hx]
    exact radialBilinearField_pos hx (warpingFunction_pos (norm_pos_iff.mpr hx)).ne' hv

theorem metricField_eq_roundNormalMetric
    (p : Metric.sphere (0 : StandardCapMetric.E4) 1) {x : StandardCapMetric.E3}
    (hxr : ‖x‖ < roundNormalRadius p) (hxa : ‖x‖ ≤ DifferentialGeometry.Topology.ThreeManifold.EventData.standardCapShift) (v w : StandardCapMetric.E3) :
    metricField x v w = (roundNormalMetric p).inner x v w := by
  by_cases hx : x = 0
  · subst x
    rw [metricField_zero, roundNormalMetric_inner_zero]
  · rw [metricField_of_ne_zero hx, roundNormalMetric_inner_eq_radialBilinearForm p hx hxr]
    simp only [radialBilinearField, NormedSpace.normalize,
      warpingFunction_eq_sqrt_two_mul_sin hxa]

theorem contDiff_metricField : ContDiff ℝ ∞ metricField := by
  classical
  let p : Metric.sphere (0 : StandardCapMetric.E4) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let C : StandardCapMetric.E3 → StandardCapMetric.E3 →L[ℝ] StandardCapMetric.E3 →L[ℝ] ℝ := fun x => by exact (roundNormalMetric p).inner x
  have hC : ContDiff ℝ ∞ C := DifferentialGeometry.Geometry.Metric.Euclidean.contDiff_metric_inner (roundNormalMetric p)
  have hmatch : radialBilinearField warpingFunction =ᶠ[𝓝[≠] (0 : StandardCapMetric.E3)] C := by
    have hr : 0 < min (roundNormalRadius p) DifferentialGeometry.Topology.ThreeManifold.EventData.standardCapShift :=
      lt_min (div_pos (roundNormalChart p).radius_pos (by norm_num)) transitionStart_pos
    have hn : ∀ᶠ x : StandardCapMetric.E3 in 𝓝 0, ‖x‖ < min (roundNormalRadius p) DifferentialGeometry.Topology.ThreeManifold.EventData.standardCapShift :=
      continuous_norm.continuousAt.eventually_lt_const (by simpa using hr)
    filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with x hx hxr
    ext v w
    change radialBilinearField warpingFunction x v w = (roundNormalMetric p).inner x v w
    rw [← metricField_of_ne_zero hx]
    exact metricField_eq_roundNormalMetric p (hxr.trans_le (min_le_left _ _))
      (hxr.le.trans (min_le_right _ _)) v w
  have hs := DifferentialGeometry.Analysis.contDiff_update_of_eventuallyEq
    (radialBilinearField warpingFunction) C 0
    (fun _ hx => contDiffAt_radialBilinearField contDiff_warpingFunction.contDiffAt hx)
    hC.contDiffAt hmatch
  have hzero : C 0 = (show StandardCapMetric.E3 →L[ℝ] StandardCapMetric.E3 →L[ℝ] ℝ from innerSL ℝ) := by
    ext v w
    exact roundNormalMetric_inner_zero p v w
  simpa only [metricField, hzero] using hs

def metric : SmoothRiemannianMetric (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  DifferentialGeometry.Geometry.Metric.Euclidean.smoothMetricOfBilinearField metricField metricField_symm
    (fun x _ hv => metricField_pos x hv) contDiff_metricField

theorem metric_inner (x v w : StandardCapMetric.E3) : metric.inner x v w = metricField x v w :=
  DifferentialGeometry.Geometry.Metric.Euclidean.smoothMetricOfBilinearField_inner _ _ _ _ x v w

@[simp] theorem metric_inner_zero (v w : StandardCapMetric.E3) : metric.inner 0 v w = ⟪v, w⟫_ℝ := by
  rw [metric_inner, metricField_zero]

theorem metric_inner_of_ne_zero {x : StandardCapMetric.E3} (hx : x ≠ 0) (v w : StandardCapMetric.E3) :
    metric.inner x v w = radialBilinearField warpingFunction x v w := by
  rw [metric_inner, metricField_of_ne_zero hx]

theorem metric_inner_round (p : Metric.sphere (0 : StandardCapMetric.E4) 1) {x : StandardCapMetric.E3}
    (hxr : ‖x‖ < roundNormalRadius p) (hxa : ‖x‖ ≤ DifferentialGeometry.Topology.ThreeManifold.EventData.standardCapShift) (v w : StandardCapMetric.E3) :
    metric.inner x v w = (roundNormalMetric p).inner x v w := by
  rw [metric_inner]
  exact metricField_eq_roundNormalMetric p hxr hxa v w

theorem metric_inner_cylindrical {x : StandardCapMetric.E3} (hx : transitionEnd ≤ ‖x‖) (v w : StandardCapMetric.E3) :
    metric.inner x v w =
      radialBilinearForm (NormedSpace.normalize x) ((Real.sqrt 2 / ‖x‖) ^ 2) v w := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (transitionEnd_pos.trans_le hx)
  rw [metric_inner_of_ne_zero hx0, radialBilinearField, warpingFunction_eq_sqrt_two hx]

theorem metric_inner_linearIsometry (f : StandardCapMetric.E3 →ₗᵢ[ℝ] StandardCapMetric.E3) (x v w : StandardCapMetric.E3) :
    metric.inner (f x) (f v) (f w) = metric.inner x v w := by
  rw [metric_inner, metric_inner]
  by_cases hx : x = 0
  · subst x
    simp only [map_zero, metricField_zero, f.inner_map_map]
  · have hfx : f x ≠ 0 := by
      intro h
      exact hx (f.injective (h.trans f.map_zero.symm))
    rw [metricField_of_ne_zero hfx, metricField_of_ne_zero hx]
    exact radialBilinearField_linearIsometry f _ x v w

theorem metric_inner_radial (x v : StandardCapMetric.E3) : metric.inner x x v = ⟪x, v⟫_ℝ := by
  by_cases hx : x = 0
  · subst x
    exact metric_inner_zero 0 v
  · rw [metric_inner_of_ne_zero hx]
    exact radialBilinearField_radial _ x v

theorem metric_inner_unit_radial {x : StandardCapMetric.E3} (hx : x ≠ 0) :
    metric.inner x (NormedSpace.normalize (V := StandardCapMetric.E3) x)
      (NormedSpace.normalize (V := StandardCapMetric.E3) x) = 1 := by
  rw [metric_inner_of_ne_zero hx]
  exact radialBilinearField_unit_radial_self _ hx

theorem inner_sq_le_metric {x : StandardCapMetric.E3} (hx : x ≠ 0) (v : StandardCapMetric.E3) :
    ⟪NormedSpace.normalize x, v⟫_ℝ ^ 2 ≤ metric.inner x v v := by
  rw [metric_inner_of_ne_zero hx]
  exact inner_sq_le_radialBilinearField _ hx v

theorem metric_inner_le (x v : StandardCapMetric.E3) : metric.inner x v v ≤ ‖v‖ ^ 2 := by
  by_cases hx : x = 0
  · subst x
    rw [metric_inner_zero, real_inner_self_eq_norm_sq]
  · rw [metric_inner_of_ne_zero hx]
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have ha0 : 0 ≤ warpingFunction ‖x‖ / ‖x‖ :=
      (div_pos (warpingFunction_pos hr) hr).le
    have ha1 : warpingFunction ‖x‖ / ‖x‖ ≤ 1 :=
      (div_le_one hr).mpr (warpingFunction_le hr.le)
    have ha2 : (warpingFunction ‖x‖ / ‖x‖) ^ 2 ≤ 1 := by nlinarith
    simpa only [max_eq_right ha2, one_mul] using
      radialBilinearField_upper_bound warpingFunction hx v

theorem metric_inner_polar {e : StandardCapMetric.E3} (he : ‖e‖ = 1)
    {v w : StandardCapMetric.E3} (hv : ⟪e, v⟫_ℝ = 0) (hw : ⟪e, w⟫_ℝ = 0)
    {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    metric.inner (r • e) (s • e + r • v) (t • e + r • w) =
      s * t + warpingFunction r ^ 2 * ⟪v, w⟫_ℝ := by
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  rw [metric_inner_of_ne_zero (smul_ne_zero hr.ne' he0)]
  exact radialBilinearField_polar _ he hv hw hr s t

section LinearIsometryEquiv

open MeasureTheory
open scoped ENNReal

private theorem mfderiv_linearIsometryEquiv (f : StandardCapMetric.E3 ≃ₗᵢ[ℝ] StandardCapMetric.E3)
    (x : StandardCapMetric.E3) (v : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) (𝓡 3) (f : StandardCapMetric.E3 → StandardCapMetric.E3) x v =
      (show TangentSpace (𝓡 3) (f x) from f v) := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (f : StandardCapMetric.E3 → StandardCapMetric.E3) x v = f v
  exact congrArg (fun D : StandardCapMetric.E3 →L[ℝ] StandardCapMetric.E3 => D v)
    f.toContinuousLinearEquiv.hasFDerivAt.fderiv

theorem metric_pullback_linearIsometryEquiv (f : StandardCapMetric.E3 ≃ₗᵢ[ℝ] StandardCapMetric.E3) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric metric f.toContinuousLinearEquiv.toDiffeomorph = metric := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
  change metric.inner (f x)
    (mfderiv (𝓡 3) (𝓡 3) (f : StandardCapMetric.E3 → StandardCapMetric.E3) x v)
    (mfderiv (𝓡 3) (𝓡 3) (f : StandardCapMetric.E3 → StandardCapMetric.E3) x w) = metric.inner x v w
  rw [mfderiv_linearIsometryEquiv, mfderiv_linearIsometryEquiv]
  exact metric_inner_linearIsometry f.toLinearIsometry x v w

private theorem edist_linearIsometryEquiv_le (f : StandardCapMetric.E3 ≃ₗᵢ[ℝ] StandardCapMetric.E3)
    (x y : StandardCapMetric.E3) :
    riemannianEDistOf metric (f x) (f y) ≤ riemannianEDistOf metric x y := by
  have hf : ContMDiff (𝓡 3) (𝓡 3) 1 (f : StandardCapMetric.E3 → StandardCapMetric.E3) :=
    f.toContinuousLinearEquiv.contDiff.contMDiff
  rw [edistOf_iInf metric x y]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  let η : Path (f x) (f y) := γ.map f.continuous
  have hη : ContMDiff (𝓡∂ 1) (𝓡 3) 1 η := hf.comp hγ
  have hle : riemannianEDistOf metric (f x) (f y) ≤
      ∫⁻ t, ENNReal.ofReal (Real.sqrt
        (metric.inner (η t) (mfderiv (𝓡∂ 1) (𝓡 3) η t 1) (mfderiv (𝓡∂ 1) (𝓡 3) η t 1))) := by
    rw [edistOf_iInf]
    exact iInf_le_of_le η (iInf_le_of_le hη le_rfl)
  apply hle.trans_eq
  apply lintegral_congr
  intro t
  have hd : mfderiv (𝓡∂ 1) (𝓡 3) η t 1 = f (mfderiv (𝓡∂ 1) (𝓡 3) γ t 1) := by
    change mfderiv (𝓡∂ 1) (𝓡 3) ((f : StandardCapMetric.E3 → StandardCapMetric.E3) ∘ γ) t 1 = _
    rw [mfderiv_comp t (hf.mdifferentiable one_ne_zero (γ t))
      (hγ.mdifferentiable one_ne_zero t), ContinuousLinearMap.comp_apply,
      mfderiv_linearIsometryEquiv]
  rw [hd]
  exact congrArg (fun r : ℝ => ENNReal.ofReal (Real.sqrt r))
    (metric_inner_linearIsometry f.toLinearIsometry (γ t) _ _)

theorem edist_linearIsometryEquiv (f : StandardCapMetric.E3 ≃ₗᵢ[ℝ] StandardCapMetric.E3)
    (x y : StandardCapMetric.E3) :
    riemannianEDistOf metric (f x) (f y) = riemannianEDistOf metric x y := by
  apply le_antisymm (edist_linearIsometryEquiv_le f x y)
  simpa only [f.symm_apply_apply] using edist_linearIsometryEquiv_le f.symm (f x) (f y)

end LinearIsometryEquiv

theorem pi_div_four_le_transitionStart_div :
    Real.pi / 4 ≤ DifferentialGeometry.Topology.ThreeManifold.EventData.standardCapShift / Real.sqrt 2 := by
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : 1 ≤ Real.sqrt 2 := by nlinarith
  have hpi := Real.pi_gt_three
  have hpis : Real.pi * 1 ≤ Real.pi * Real.sqrt 2 := mul_le_mul_of_nonneg_left hs1 Real.pi_pos.le
  have hdiv : Real.pi / Real.sqrt 2 = Real.pi * Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff hs0.ne' (by norm_num)]
    linear_combination (-Real.pi) * hsq
  rw [le_div_iff₀ hs0, DifferentialGeometry.Topology.ThreeManifold.EventData.standardCapShift, hdiv]
  nlinarith

theorem transitionStart_div_le_pi_div_two :
    DifferentialGeometry.Topology.ThreeManifold.EventData.standardCapShift / Real.sqrt 2 ≤ Real.pi / 2 := by
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hdiv : Real.pi / Real.sqrt 2 = Real.pi * Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff hs0.ne' (by norm_num)]
    linear_combination (-Real.pi) * hsq
  rw [div_le_iff₀ hs0, DifferentialGeometry.Topology.ThreeManifold.EventData.standardCapShift, hdiv]
  nlinarith

theorem warpingFunction_ge_div {r K : ℝ} (hr : 0 < r) (hrK : r ≤ K)
    (hK : Real.pi / 2 ≤ K) : r / K ≤ warpingFunction r := by
  have hpi := Real.pi_pos
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rcases le_total r DifferentialGeometry.Topology.ThreeManifold.EventData.standardCapShift with hrs | hrs
  · rw [warpingFunction_eq_sqrt_two_mul_sin hrs]
    have hy0 : 0 ≤ r / Real.sqrt 2 := div_nonneg hr.le hs0.le
    have hy1 : r / Real.sqrt 2 ≤ Real.pi / 2 :=
      (div_le_div_of_nonneg_right hrs hs0.le).trans _root_.DifferentialGeometry.Geometry.Neck.transitionStart_div_le_pi_div_two
    have hj := Real.mul_le_sin hy0 hy1
    have h3 : Real.sqrt 2 * (2 / Real.pi * (r / Real.sqrt 2)) = 2 * r / Real.pi := by
      field_simp
    have h4 : r / K ≤ 2 * r / Real.pi := by
      rw [div_le_div_iff₀ hKpos hpi]
      nlinarith
    calc r / K ≤ 2 * r / Real.pi := h4
      _ = Real.sqrt 2 * (2 / Real.pi * (r / Real.sqrt 2)) := h3.symm
      _ ≤ Real.sqrt 2 * Real.sin (r / Real.sqrt 2) := mul_le_mul_of_nonneg_left hj hs0.le
  · have hang : Real.pi / 4 ≤ angle r :=
      _root_.DifferentialGeometry.Geometry.Neck.pi_div_four_le_transitionStart_div.trans
        ((angle_eq_div_sqrt_two le_rfl).symm.le.trans (monotone_angle hrs))
    have hsin : Real.sin (Real.pi / 4) ≤ Real.sin (angle r) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (angle_le_pi_div_two r) hang
    rw [Real.sin_pi_div_four] at hsin
    have hmul := mul_le_mul_of_nonneg_left hsin hs0.le
    have hw1 : 1 ≤ warpingFunction r := by
      change 1 ≤ Real.sqrt 2 * Real.sin (angle r)
      nlinarith
    calc r / K ≤ 1 := (div_le_one hKpos).mpr hrK
      _ ≤ _ := hw1

theorem norm_sq_le_metric {y v : ThreeSpace} {K : ℝ} (hyK : ‖y‖ ≤ K)
    (hK : Real.pi / 2 ≤ K) :
    ‖v‖ ^ 2 ≤ K ^ 2 * metric.inner y v v := by
  have h := DifferentialGeometry.Geometry.Metric.norm_sq_le_radial_metric
    (E := ThreeSpace) (g := metricField) (a := warpingFunction)
    hK (fun v w => metricField_zero v w)
    (fun x hx v w => by rw [metricField_of_ne_zero hx])
    (fun r hr hrK => _root_.DifferentialGeometry.Geometry.Neck.warpingFunction_ge_div hr hrK hK) (x := y) (v := v) hyK
  simpa only [metric_inner] using h

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_uniform_coordinate_ball_volume_lower (R : ℝ) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ p : ThreeSpace, ‖p‖ ≤ R →
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        ENNReal.ofReal ν * ENNReal.ofReal r ^ 3 ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ThreeSpace metric (Metric.closedBall p (r / 4)) := by
  obtain ⟨ν₀, hν₀, hν₀bound⟩ :=
    DifferentialGeometry.Geometry.Measure.exists_uniform_ball_volume_lower
      (n := 3) (g := metric) (K := Metric.closedBall (0 : ThreeSpace) R)
      (isCompact_closedBall 0 R) (r0 := 1 / 4) (by norm_num)
  refine ⟨ν₀ * (1 / 4 : ℝ) ^ 3, by positivity, ?_⟩
  intro p hp r hr hr1
  have hpK : p ∈ Metric.closedBall (0 : ThreeSpace) R := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hsmall := hν₀bound p hpK (r / 4) (by positivity) (by nlinarith)
  have hmono : riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ThreeSpace metric (Metric.ball p (r / 4)) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ThreeSpace metric (Metric.closedBall p (r / 4)) :=
    measure_mono Metric.ball_subset_closedBall
  have heq : ENNReal.ofReal (ν₀ * (1 / 4 : ℝ) ^ 3) * ENNReal.ofReal r ^ 3 =
      ENNReal.ofReal ν₀ * ENNReal.ofReal (r / 4) ^ 3 := by
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_pow (by positivity : 0 ≤ r / 4)]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ν₀ * (1 / 4 : ℝ) ^ 3)]
    rw [← ENNReal.ofReal_mul hν₀.le]
    congr 1
    ring
  exact heq.trans_le (hsmall.trans hmono)

end DifferentialGeometry.Geometry.Neck
