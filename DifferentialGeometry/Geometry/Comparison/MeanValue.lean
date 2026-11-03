module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Metric.Distance.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Bundle Manifold Metric
open scoped Manifold ENNReal ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison

theorem ofReal_abs_sub_le_mul_pathELength
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (h : SmoothRiemannianMetric I M) {f : M → ℝ}
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t)) {L : ℝ} (hL : 0 < L)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I (γ t),
      |mvfderiv I f (γ t) v| ≤ L * Real.sqrt (h.inner (γ t) v v)) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨h.toRiemannianMetric⟩
    ENNReal.ofReal |f (γ 1) - f (γ 0)| ≤ ENNReal.ofReal L * pathELength I γ 0 1 := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨h.toRiemannianMetric⟩
  have henorm : ∀ (z : M) (v : TangentSpace I z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (h.inner z v v)) := by
    intro z v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 2
  have hL0 : ENNReal.ofReal L ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hL
  rcases eq_or_ne (pathELength I γ 0 1) ⊤ with hLtop | hLtop
  · rw [hLtop, ENNReal.mul_top hL0]
    exact le_top
  have hLform : pathELength I γ 0 1 = ∫⁻ t in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ :=
    pathELength_eq_lintegral_mfderiv_Ioo
  have hucont : ContinuousOn (fun t : ℝ => f (γ t)) (Icc 0 1) := fun t ht =>
    ((hf t ht).continuousAt).comp_continuousWithinAt (hγ.continuousOn t ht)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (γ s))
      (mvfderiv I f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) t := by
    intro t ht
    have hmem : Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
      ((hγ.mdifferentiableOn one_ne_zero) t (Ioo_subset_Icc_self ht)).mdifferentiableAt hmem
    have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t) := hf t (Ioo_subset_Icc_self ht)
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => f (γ s)) t := hfd.comp t hγd
    have hdiff : DifferentiableAt ℝ (fun s : ℝ => f (γ s)) t :=
      mdifferentiableAt_iff_differentiableAt.mp hcomp
    have hval : deriv (fun s : ℝ => f (γ s)) t = mvfderiv I f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := by
      have h := mfderiv_comp t hfd hγd
      rw [mfderiv_eq_fderiv] at h
      have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (γ t))
        (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ)))) h
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] using! hv
    have := hdiff.hasDerivAt
    rwa [hval] at this
  have hderivval : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (fun s : ℝ => f (γ s)) t =
      mvfderiv I f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := fun t ht => (hderiv t ht).deriv
  have hbdd : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv (fun s : ℝ => f (γ s)) t| ≤
      ENNReal.ofReal L * pathELength I γ 0 1 := by
    rw [hLform, ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo ?_
    filter_upwards with t ht
    rw [hderivval t ht, henorm, ← ENNReal.ofReal_mul hL.le]
    exact ENNReal.ofReal_le_ofReal (hbound t ht _)
  have hfin : ENNReal.ofReal L * pathELength I γ 0 1 < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLtop.lt_top
  have hint : MeasureTheory.IntegrableOn (deriv fun s : ℝ => f (γ s)) (Ioo (0 : ℝ) 1) := by
    refine ⟨(measurable_deriv (fun s : ℝ => f (γ s))).aestronglyMeasurable.restrict, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_enorm]
    calc ∫⁻ t in Ioo (0 : ℝ) 1, ‖deriv (fun s : ℝ => f (γ s)) t‖ₑ
        = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv (fun s : ℝ => f (γ s)) t| := by
          refine MeasureTheory.lintegral_congr fun t => ?_
          rw [Real.enorm_eq_ofReal_abs]
      _ ≤ _ := hbdd
      _ < ⊤ := hfin
  have hIint : IntervalIntegrable (deriv fun s : ℝ => f (γ s)) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hint
  have hderivWithin : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => f (γ s))
      (deriv (fun s : ℝ => f (γ s)) t) (Ioi t) t := by
    intro t ht
    have h1 := (hderiv t ht).hasDerivWithinAt (s := Ioi t)
    rwa [← hderivval t ht] at h1
  have hftc : ∫ t in (0 : ℝ)..1, deriv (fun s : ℝ => f (γ s)) t = f (γ 1) - f (γ 0) :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hucont
      hderivWithin hIint
  have habs : |f (γ 1) - f (γ 0)| ≤ ∫ t in (0 : ℝ)..1, |deriv (fun s : ℝ => f (γ s)) t| := by
    rw [← hftc]
    exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have hconv : ENNReal.ofReal (∫ t in (0 : ℝ)..1, |deriv (fun s : ℝ => f (γ s)) t|) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv (fun s : ℝ => f (γ s)) t| := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint.abs
      (Filter.Eventually.of_forall fun t => abs_nonneg _)
  calc ENNReal.ofReal |f (γ 1) - f (γ 0)|
      ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, |deriv (fun s : ℝ => f (γ s)) t|) :=
        ENNReal.ofReal_le_ofReal habs
    _ = _ := hconv
    _ ≤ _ := hbdd

theorem abs_sub_le_of_mvfderiv_le_ball
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    {f : M → ℝ} {p : M} {r M0 : ℝ} (hM : 0 < M0)
    (hf : ∀ z ∈ ball p r, MDifferentiableAt I 𝓘(ℝ, ℝ) f z)
    (hb : ∀ z ∈ ball p r, ∀ v : TangentSpace I z,
      |mvfderiv I f z v| ≤ M0 * Real.sqrt (g.inner z v v))
    {x : M} (hx : x ∈ ball p r) :
    |f x - f p| ≤ M0 * dist p x := by
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have hriem : ∀ a b : M, Manifold.riemannianEDist I a b = ENNReal.ofReal (dist a b) :=
    hmetric
  have hxr : dist p x < r := by rw [dist_comm]; exact mem_ball.mp hx
  refine le_of_forall_pos_lt_add fun τ hτ => ?_
  set τ' : ℝ := min (τ / (2 * M0)) (r - dist p x) with hτ'
  have hτ'0 : 0 < τ' := lt_min (div_pos hτ (mul_pos two_pos hM)) (sub_pos.mpr hxr)
  have hτ'2 : τ' ≤ r - dist p x := min_le_right _ _
  have hlt : Manifold.riemannianEDist I p x < ENNReal.ofReal (dist p x + τ') := by
    rw [hriem]
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos dist_nonneg hτ'0)).mpr
      (lt_add_of_pos_right _ hτ'0)
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt (I := I) hlt
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball p r := by
    intro t ht
    have h1 := Manifold.riemannianEDist_le_pathELength (I := I)
      (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hγ0 rfl ht.1
    have h2 : Manifold.pathELength I γ 0 t ≤ Manifold.pathELength I γ 0 1 :=
      Manifold.pathELength_mono (I := I) le_rfl ht.2
    have h3 : Manifold.riemannianEDist I p (γ t) < ENNReal.ofReal r :=
      (h1.trans h2).trans_lt
        (hlen.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hτ'2])))
    rw [hriem] at h3
    rw [mem_ball, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp h3
  have hcurve := ofReal_abs_sub_le_mul_pathELength (I := I) g hγ (f := f)
    (fun t ht => hf _ (hin t ht)) hM
    (fun t ht v => hb _ (hin t (Ioo_subset_Icc_self ht)) v)
  have hfin := hcurve.trans (mul_le_mul' le_rfl hlen.le)
  rw [← ENNReal.ofReal_mul hM.le] at hfin
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hM.le (add_nonneg dist_nonneg hτ'0.le))).mp hfin
  rw [hγ0, hγ1] at hreal
  rw [mul_add] at hreal
  have hτ2 : M0 * τ' ≤ τ / 2 := by
    have h1 : τ' ≤ τ / (2 * M0) := min_le_left _ _
    calc M0 * τ' ≤ M0 * (τ / (2 * M0)) := mul_le_mul_of_nonneg_left h1 hM.le
      _ = τ / 2 := by field_simp
  have hfin2 : |f x - f p| ≤ M0 * dist p x + τ / 2 :=
    hreal.trans (add_le_add_right hτ2 (M0 * dist p x))
  linarith only [hfin2, hτ]

end DifferentialGeometry.Geometry.Comparison
