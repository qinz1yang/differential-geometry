module

public import DifferentialGeometry.Analysis.Integration.Entropy.EntropyLp
public import DifferentialGeometry.Analysis.Integration.Entropy.EntropyUniform
public import DifferentialGeometry.Analysis.Integration.L2.Basic
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.SmoothSobolevBound
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.WeakChartSobolev
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.WeakSmoothDensity
public import DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Subcritical
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Intrinsic

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [T2Space M] [I.Boundaryless]

theorem Lp.HasWeakRiemannianGradLp.exists_smooth_entropy_integrals_approx
    {g : SmoothRiemannianMetric I M} (hdim : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    {R : M → ℝ} (hR : Continuous R) :
    ∃ f : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ) ∞ (f n)) ∧
      Tendsto (fun n => ∫ x, f n x ^ 2 ∂riemannianVolumeMeasure I M g) atTop
        (𝓝 (∫ x, u x ^ 2 ∂riemannianVolumeMeasure I M g)) ∧
      Tendsto (fun n => ∫ x, g.inner x (gradFun g (f n) x) (gradFun g (f n) x)
        ∂riemannianVolumeMeasure I M g) atTop
        (𝓝 (∫ x, g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g)) ∧
      Tendsto (fun n => ∫ x, R x * f n x ^ 2 ∂riemannianVolumeMeasure I M g) atTop
        (𝓝 (∫ x, R x * u x ^ 2 ∂riemannianVolumeMeasure I M g)) ∧
      Tendsto (fun n => ∫ x, f n x ^ 2 * Real.log (f n x ^ 2)
        ∂riemannianVolumeMeasure I M g) atTop
        (𝓝 (∫ x, u x ^ 2 * Real.log (u x ^ 2) ∂riemannianVolumeMeasure I M g)) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨f, hf, hscalar, _, hmetric⟩ := hG.exists_smooth_metricL2_approx hu hGn
  have hfn (n : ℕ) : MemLp (f n) 2 μ := (MemW1pIntrinsicLp_of_contMDiff g 2 (hf n)).1
  have hgrad (n : ℕ) : MemLp (fun x => Real.sqrt
      (g.inner x (gradFun g (f n) x) (gradFun g (f n) x))) 2 μ :=
    Equivalence.memLp_g_norm_gradFun_smooth g 2 (hf n)
  obtain ⟨Cv, hCv, hvbound⟩ := Integration.exists_eLpNorm_bound_of_tendsto_two hfn hu hscalar
  have hnorm := tendsto_eLpNorm_metric_norm_sub_of_metricL2_tendsto g
    (fun n => (hgrad n).aestronglyMeasurable) hmetric
  obtain ⟨Cg, hCg, hgbound⟩ := Integration.exists_eLpNorm_bound_of_tendsto_two hgrad hGn hnorm
  obtain ⟨q, hq, C, hC, hSobolev⟩ := exists_eLpNorm_gt_two_bound_smooth g hdim
  let B : ℝ≥0∞ := C * (Cv + Cg)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr ⟨hCv, hCg⟩)
  have hqbound (n : ℕ) : eLpNorm (f n) (ENNReal.ofReal q) μ ≤ B :=
    (hSobolev (hf n)).trans (mul_le_mul_right (add_le_add (hvbound n) (hgbound n)) C)
  have hInMeasure : TendstoInMeasure μ f atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (f := f) (g := u) (p := (2 : ℝ≥0∞))
      (by norm_num) hscalar
  obtain ⟨s, hs, hpoint⟩ := hInMeasure.exists_seq_tendsto_ae
  have huq : MemLp u (ENNReal.ofReal q) μ := by
    exact (Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n => hqbound (s n))
      (fun n => (hf (s n)).continuous.aestronglyMeasurable) hu.aestronglyMeasurable hpoint).trans_lt hB.lt_top
  have hentropy := Integration.tendsto_integral_sq_mul_log_sq_of_eLpNorm_bdd hq
    (fun n => (hf (s n)).continuous.aestronglyMeasurable) huq hB
    (fun n => hqbound (s n)) hpoint
  have hmass := Integration.tendsto_integral_sq_of_eLpNorm_two hfn hu hscalar
  have hRtop : MemLp R ⊤ μ := hR.memLp_top_of_hasCompactSupport (isClosed_tsupport _).isCompact μ
  have hweighted := Integration.tendsto_integral_weighted_sq_of_eLpNorm_two hfn hu hRtop hscalar
  let V (n : ℕ) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG g ⟨f n, hf n⟩
  have hV (n : ℕ) (x : M) : V n x = gradFun g (f n) x := grad_g_apply g ⟨f n, hf n⟩ x
  have hmetricV : Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (V n x - G x) (V n x - G x))) 2 μ) atTop (𝓝 0) := by
    simpa only [hV] using hmetric
  have henergy : Tendsto (fun n => ∫ x, g.inner x (gradFun g (f n) x) (gradFun g (f n) x) ∂μ)
      atTop (𝓝 (∫ x, g.inner x (G x) (G x) ∂μ)) := by
    simpa only [hV] using tendsto_integral_metric_energy_of_smooth_limit g V hmetricV
  exact ⟨fun n => f (s n), fun n => hf (s n), hmass.comp hs.tendsto_atTop,
    henergy.comp hs.tendsto_atTop, hweighted.comp hs.tendsto_atTop, hentropy⟩

end DifferentialGeometry.Analysis.Sobolev.Intrinsic
end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Intrinsic

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [T2Space M] [I.Boundaryless]

theorem Lp.MemW1pIntrinsicLp.memLp_subcritical [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric I M} {p : ℝ} (hp : 1 ≤ p)
    (hpdim : p < (Module.finrank ℝ E : ℝ)) {u : M → ℝ}
    (hu : MemW1pIntrinsicLp g (ENNReal.ofReal p) u) :
    MemLp u (ENNReal.ofReal
      ((Module.finrank ℝ E : ℝ) * p / ((Module.finrank ℝ E : ℝ) - p)))
      (riemannianVolumeMeasure I M g) := by
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨hu, G, hG, hGn⟩ := hu
  let v : M → ℝ := hu.aestronglyMeasurable.mk u
  have huv : u =ᵐ[riemannianVolumeMeasure I M g] v := hu.aestronglyMeasurable.ae_eq_mk
  have hvmeas : Measurable v := hu.aestronglyMeasurable.measurable_mk
  have hv : MemW1pIntrinsicLp g (ENNReal.ofReal p) v :=
    ⟨hu.ae_eq huv, G, hG.congr_fun_ae huv, hGn⟩
  have hchart := hv.memWkpChart hpE
  obtain ⟨C, _hC, hbound⟩ := Sobolev.Manifold.Embedding.sobolev_closed g hp hpdim
  have hvLp : MemLp v (ENNReal.ofReal
      ((Module.finrank ℝ E : ℝ) * p / ((Module.finrank ℝ E : ℝ) - p)))
      (riemannianVolumeMeasure I M g) := by
    exact (hbound hvmeas hchart).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Chart.wkpNormChart_lt_top_of_memWkpChart hpE hchart))
  exact hvLp.ae_eq huv.symm

theorem Lp.MemW1pIntrinsicLp.exists_memLp_gt_two
    {g : SmoothRiemannianMetric I M} (hdim : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} (hu : MemW1pIntrinsicLp g 2 u) :
    ∃ q : ℝ, 2 < q ∧ MemLp u (ENNReal.ofReal q) (riemannianVolumeMeasure I M g) := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 2 ≤ n := by
    change (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ)
    exact_mod_cast hdim
  let p : ℝ := 2 * n / (n + 1)
  have hden : 0 < n + 1 := by linarith
  have hp : 1 ≤ p := (le_div_iff₀ hden).2 (by nlinarith)
  have hp2 : p ≤ 2 := (div_le_iff₀ hden).2 (by nlinarith)
  have hpdim : p < n := (div_lt_iff₀ hden).2 (by nlinarith)
  have hnd : 0 < n - p := sub_pos.mpr hpdim
  have hq : 2 < n * p / (n - p) := by
    apply (lt_div_iff₀ hnd).2
    have hpgt : 2 * n / (n + 2) < p := by
      dsimp only [p]
      apply (div_lt_div_iff₀ (by linarith) hden).2
      nlinarith
    have := (div_lt_iff₀ (by linarith : 0 < n + 2)).1 hpgt
    nlinarith
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hpE : ENNReal.ofReal p ≤ (2 : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp2
  obtain ⟨hu, G, hG, hGn⟩ := hu
  have hup : MemW1pIntrinsicLp g (ENNReal.ofReal p) u :=
    ⟨hu.mono_exponent hpE, G, hG, hGn.mono_exponent hpE⟩
  exact ⟨_, hq, hup.memLp_subcritical hp hpdim⟩

theorem Lp.MemW1pIntrinsicLp.integrable_sq_mul_log_sq
    {g : SmoothRiemannianMetric I M} (hdim : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} (hu : MemW1pIntrinsicLp g 2 u) :
    Integrable (fun x => u x ^ 2 * Real.log (u x ^ 2)) (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  obtain ⟨q, hq, huq⟩ := hu.exists_memLp_gt_two hdim
  exact Integration.integrable_sq_mul_log_sq_of_memLp hq huq

end DifferentialGeometry.Analysis.Sobolev.Intrinsic
end
end

open DifferentialGeometry.SmoothRiemannianMetric
  (metric_inner_smul_self)

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Intrinsic

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integrable_metric_energy_of_memLp [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {G : ∀ x : M, TangentSpace I x}
    (hG : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => g.inner x (G x) (G x)) (riemannianVolumeMeasure I M g) := by
  exact hG.integrable_sq.congr (Eventually.of_forall fun x =>
    Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g x (G x)))

private lemma sq_mul_log_sq_const_mul (c x : ℝ) :
    (c * x) ^ 2 * Real.log ((c * x) ^ 2) =
      c ^ 2 * (x ^ 2 * Real.log (x ^ 2)) + c ^ 2 * Real.log (c ^ 2) * x ^ 2 := by
  have h := Real.negMulLog_mul (c ^ 2) (x ^ 2)
  simp only [Real.negMulLog] at h
  rw [mul_pow]
  nlinarith only [h]

private lemma integral_wform_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u e R : α → ℝ} (he : Integrable e μ)
    (hR : Integrable (fun x => R x * u x ^ 2) μ)
    (hH : Integrable (fun x => u x ^ 2 * Real.log (u x ^ 2)) μ) (tau : ℝ) :
    (∫ x, 4 * tau * e x + tau * R x * u x ^ 2 - u x ^ 2 * Real.log (u x ^ 2) ∂μ) =
      4 * tau * (∫ x, e x ∂μ) + tau * (∫ x, R x * u x ^ 2 ∂μ) -
        (∫ x, u x ^ 2 * Real.log (u x ^ 2) ∂μ) := by
  simp_rw [mul_assoc tau]
  have hsum : Integrable (fun x => 4 * tau * e x + tau * (R x * u x ^ 2)) μ :=
    (he.const_mul (4 * tau)).add (hR.const_mul tau)
  rw [integral_sub hsum hH,
    integral_add (he.const_mul (4 * tau)) (hR.const_mul tau),
    integral_const_mul, integral_const_mul]

variable [CompactSpace M] [T2Space M] [I.Boundaryless]

private lemma integrable_smooth_wform (g : SmoothRiemannianMetric I M)
    {f R : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hR : Continuous R) (tau : ℝ) :
    Integrable (fun x => 4 * tau * g.inner x (gradFun g f x) (gradFun g f x) +
      tau * R x * f x ^ 2 - f x ^ 2 * Real.log (f x ^ 2)) (riemannianVolumeMeasure I M g) := by
  have he := integrable_metric_energy_of_memLp g
    (Equivalence.memLp_g_norm_gradFun_smooth g 2 hf)
  have hRs : Integrable (fun x => R x * f x ^ 2) (riemannianVolumeMeasure I M g) :=
    integrable_of_continuous_compactSpace g (hR.mul (hf.continuous.pow 2))
  have hH : Integrable (fun x => f x ^ 2 * Real.log (f x ^ 2))
      (riemannianVolumeMeasure I M g) :=
    integrable_of_continuous_compactSpace g (Real.continuous_mul_log.comp (hf.continuous.pow 2))
  have hInt : Integrable (fun x => 4 * tau * g.inner x (gradFun g f x) (gradFun g f x) +
      tau * (R x * f x ^ 2) - f x ^ 2 * Real.log (f x ^ 2)) (riemannianVolumeMeasure I M g) :=
    ((he.const_mul (4 * tau)).add (hRs.const_mul tau)).sub hH
  simpa only [mul_assoc tau] using hInt

theorem integral_wform_const_smul (g : SmoothRiemannianMetric I M)
    {f R : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hR : Continuous R) (tau c : ℝ) :
    (∫ x, 4 * tau * g.inner x (gradFun g (c • f) x) (gradFun g (c • f) x) +
      tau * R x * (c * f x) ^ 2 - (c * f x) ^ 2 * Real.log ((c * f x) ^ 2)
      ∂riemannianVolumeMeasure I M g) =
    c ^ 2 * (∫ x, 4 * tau * g.inner x (gradFun g f x) (gradFun g f x) +
      tau * R x * f x ^ 2 - f x ^ 2 * Real.log (f x ^ 2) ∂riemannianVolumeMeasure I M g) -
        c ^ 2 * Real.log (c ^ 2) * (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  have hmass : Integrable (fun x => f x ^ 2) μ :=
    (Intrinsic.Lp.MemW1pIntrinsicLp_of_contMDiff g 2 hf).1.integrable_sq
  calc
    _ = ∫ x, c ^ 2 * (4 * tau * g.inner x (gradFun g f x) (gradFun g f x) +
        tau * R x * f x ^ 2 - f x ^ 2 * Real.log (f x ^ 2)) -
          (c ^ 2 * Real.log (c ^ 2)) * f x ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Geometry.Operator.gradFun_const_smul g c (hf.mdifferentiableAt (by norm_num)),
        metric_inner_smul_self, sq_mul_log_sq_const_mul, mul_pow]
      ring
    _ = _ := by
      rw [integral_sub ((integrable_smooth_wform g hf hR tau).const_mul (c ^ 2))
          (hmass.const_mul (c ^ 2 * Real.log (c ^ 2))),
        integral_const_mul, integral_const_mul]

theorem Lp.HasWeakRiemannianGradLp.exists_smooth_normalized_wform_le
    {g : SmoothRiemannianMetric I M} (hdim : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hmass : (∫ x, u x ^ 2 ∂riemannianVolumeMeasure I M g) = 1)
    {R : M → ℝ} (hR : Continuous R) (tau : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ v ∧
      (∫ x, v x ^ 2 ∂riemannianVolumeMeasure I M g) = 1 ∧
      (∫ x, 4 * tau * g.inner x (gradFun g v x) (gradFun g v x) +
        tau * R x * v x ^ 2 - v x ^ 2 * Real.log (v x ^ 2)
        ∂riemannianVolumeMeasure I M g) ≤
      (∫ x, 4 * tau * g.inner x (G x) (G x) +
        tau * R x * u x ^ 2 - u x ^ 2 * Real.log (u x ^ 2)
        ∂riemannianVolumeMeasure I M g) + ε := by
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨f, hf, hmasslim, henergy, hweighted, hentropy⟩ :=
    hG.exists_smooth_entropy_integrals_approx hdim hu hGn hR
  let m : ℕ → ℝ := fun n => ∫ x, f n x ^ 2 ∂μ
  have hm : Tendsto m atTop (𝓝 1) := by simpa only [hmass] using hmasslim
  let c : ℕ → ℝ := fun n => (Real.sqrt (m n))⁻¹
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa only [c, Function.comp_apply, Real.sqrt_one, inv_one] using ((Real.continuous_sqrt.tendsto 1).comp hm).inv₀
      (by norm_num : Real.sqrt (1 : ℝ) ≠ 0)
  let v : ℕ → M → ℝ := fun n => c n • f n
  have hv (n : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (v n) := contMDiff_const.mul (hf n)
  let W : ℝ := ∫ x, 4 * tau * g.inner x (G x) (G x) +
    tau * R x * u x ^ 2 - u x ^ 2 * Real.log (u x ^ 2) ∂μ
  let F : ℕ → ℝ := fun n => ∫ x, 4 * tau * g.inner x (gradFun g (f n) x) (gradFun g (f n) x) +
    tau * R x * f n x ^ 2 - f n x ^ 2 * Real.log (f n x ^ 2) ∂μ
  have hRtop : MemLp R ⊤ μ := hR.memLp_top_of_hasCompactSupport (isClosed_tsupport _).isCompact μ
  have hRu : Integrable (fun x => R x * u x ^ 2) μ := by
    have hRu₂ : MemLp (fun x => R x * u x) 2 μ := hRtop.fun_mul hu
    convert hRu₂.integrable_mul hu using 1
    funext x
    simp only [Pi.mul_apply, pow_two, mul_assoc]
  have hHu := (show MemW1pIntrinsicLp g 2 u from ⟨hu, G, hG, hGn⟩).integrable_sq_mul_log_sq hdim
  have hW : W = 4 * tau * (∫ x, g.inner x (G x) (G x) ∂μ) +
      tau * (∫ x, R x * u x ^ 2 ∂μ) - (∫ x, u x ^ 2 * Real.log (u x ^ 2) ∂μ) :=
    integral_wform_eq (integrable_metric_energy_of_memLp g hGn) hRu hHu tau
  have hF (n : ℕ) : F n =
      4 * tau * (∫ x, g.inner x (gradFun g (f n) x) (gradFun g (f n) x) ∂μ) +
        tau * (∫ x, R x * f n x ^ 2 ∂μ) - (∫ x, f n x ^ 2 * Real.log (f n x ^ 2) ∂μ) :=
    integral_wform_eq (integrable_metric_energy_of_memLp g
      (Equivalence.memLp_g_norm_gradFun_smooth g 2 (hf n)))
      (integrable_of_continuous_compactSpace g (hR.mul ((hf n).continuous.pow 2)))
      (integrable_of_continuous_compactSpace g
        (Real.continuous_mul_log.comp ((hf n).continuous.pow 2))) tau
  have hFlim : Tendsto F atTop (𝓝 W) := by
    rw [hW]
    exact (((henergy.const_mul (4 * tau)).add (hweighted.const_mul tau)).sub hentropy).congr'
      (Eventually.of_forall fun n => (hF n).symm)
  have hclog : Tendsto (fun n => c n ^ 2 * Real.log (c n ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_pow, Real.log_one, mul_zero] using
      Real.continuous_mul_log.continuousAt.tendsto.comp (hc.pow 2)
  have hlim : Tendsto (fun n => c n ^ 2 * F n - (c n ^ 2 * Real.log (c n ^ 2)) * m n)
      atTop (𝓝 W) := by
    simpa only [one_pow, one_mul, zero_mul, sub_zero] using
      ((hc.pow 2).mul hFlim).sub (hclog.mul hm)
  obtain ⟨n, hn, hnW⟩ := ((hm.eventually (Ioi_mem_nhds zero_lt_one)).and
    (hlim.eventually (Iio_mem_nhds (show W < W + ε by linarith)))).exists
  have hnormalized : (∫ x, v n x ^ 2 ∂μ) = 1 := by
    have hc2 : c n ^ 2 = (m n)⁻¹ := by
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt hn.le]
    calc
      _ = c n ^ 2 * (∫ x, f n x ^ 2 ∂μ) := by
        simp only [v, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
      _ = 1 := by rw [hc2]; exact inv_mul_cancel₀ hn.ne'
  refine ⟨v n, hv n, hnormalized, ?_⟩
  change (∫ x, 4 * tau * g.inner x (gradFun g (c n • f n) x) (gradFun g (c n • f n) x) +
    tau * R x * (c n * f n x) ^ 2 - (c n * f n x) ^ 2 * Real.log ((c n * f n x) ^ 2) ∂μ) ≤ W + ε
  rw [integral_wform_const_smul g (hf n) hR tau (c n)]
  exact hnW.le

end DifferentialGeometry.Analysis.Sobolev.Intrinsic
