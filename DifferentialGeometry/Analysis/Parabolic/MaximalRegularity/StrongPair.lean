module

public import DifferentialGeometry.Analysis.ODE.LinearIntegralEquation
public import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.SemigroupLaw
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

theorem strongSolution_eq_abstractSpectralSemigroup
    (b : HilbertBasis ι ℝ X) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {T : ℝ} (u : timeH1 X T)
    (hspec : ∀ᵐ s ∂timeMeasure T, ∀ i,
      b.repr (u.deriv s) i = -lam i * b.repr (u.toFun s) i)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    u.toFun t = abstractSpectralSemigroup b hlam t u.initial := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hcont (i : ι) : ContinuousOn (fun s => b.repr (u.toFun s) i) (Icc (0 : ℝ) T) := by
    have hinner : Continuous fun x : X => (inner ℝ (b i) x : ℝ) :=
      continuous_const.inner continuous_id
    refine (hinner.comp_continuousOn u.continuousOn_toFun).congr ?_
    intro s hs
    change b.repr (u.toFun s) i = (inner ℝ (b i) (u.toFun s) : ℝ)
    rw [b.repr_apply_apply]
  have hintEq (i : ι) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      b.repr (u.toFun s) i = b.repr (u.toFun 0) i +
        ∫ q in (0 : ℝ)..s, (-lam i) * b.repr (u.toFun q) i := by
    let L : X →L[ℝ] ℝ := innerSL ℝ (b i)
    have hL : ∀ x : X, L x = b.repr x i := by
      intro x
      rw [b.repr_apply_apply]
      rfl
    have hmap : L (u.toFun s) = L (u.toFun 0) +
        ∫ q in (0 : ℝ)..s, L (u.deriv q) := by
      have h := congrArg L (u.toFun_sub_toFun (t₀ := 0) (t₁ := s) h0 hs)
      rw [map_sub, ← L.intervalIntegral_comp_comm
        (u.intervalIntegrable_deriv h0 hs)] at h
      linarith
    have hsub : Ioc (0 : ℝ) s ⊆ Icc (0 : ℝ) T := by
      intro q hq
      exact ⟨hq.1.le, hq.2.trans hs.2⟩
    have hspec' : ∀ᵐ q ∂volume.restrict (Ioc (0 : ℝ) s),
        L (u.deriv q) = (-lam i) * b.repr (u.toFun q) i := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hspec] with q hq
      rw [hL]
      exact hq i
    calc
      b.repr (u.toFun s) i = L (u.toFun s) := (hL _).symm
      _ = L (u.toFun 0) + ∫ q in (0 : ℝ)..s, L (u.deriv q) := hmap
      _ = b.repr (u.toFun 0) i +
          ∫ q in (0 : ℝ)..s, (-lam i) * b.repr (u.toFun q) i := by
        rw [hL]
        congr 1
        rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
        exact integral_congr_ae hspec'
  have hode (i : ι) : ∀ s ∈ Icc (0 : ℝ) T,
      b.repr (u.toFun s) i = Real.exp ((-lam i) * s) * b.repr u.initial i := by
    intro s hs
    have h := DifferentialGeometry.Analysis.ODE.eq_exp_mul_of_integral_eq hT
      (hcont i) (fun q hq => by simpa only [timeH1.toFun_zero] using hintEq i q hq) s hs
    simpa only [timeH1.toFun_zero] using h
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [abstractSpectralSemigroup_repr_apply b hlam ht.1 u.initial,
    hode i t ht, heatCoeff_def]

omit [CompleteSpace X] in
theorem intervalIntegral_norm_sq_toFun_eq_norm_sq_toFunL2
    {T : ℝ} (u : timeH1 X T) (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, ‖u.toFun s‖ ^ 2 = ‖u.toFunL2‖ ^ 2 := by
  rw [TimeSobolev.norm_sq_eq_integral u.toFunL2]
  rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  have hrep := ae_restrict_of_ae_restrict_of_subset
    (μ := volume) (s := Ioc (0 : ℝ) T) (t := Icc (0 : ℝ) T)
    Ioc_subset_Icc_self (TimeSobolev.coeFn_ofContinuousOn u.continuousOn_toFun)
  filter_upwards [hrep] with s hs
  simp only [timeH1.toFunL2] at hs ⊢
  rw [← hs]

theorem strongSolution_norm_sq_le_timeL2
    (b : HilbertBasis ι ℝ X) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {T : ℝ} (u : timeH1 X T) (U : timeL2 X T)
    (hrep : (U : ℝ → X) =ᵐ[timeMeasure T] u.toFun)
    (hspec : ∀ᵐ s ∂timeMeasure T, ∀ i,
      b.repr (u.deriv s) i = -lam i * b.repr (U s) i)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    ‖u.toFun t‖ ^ 2 ≤ (1 / t) * ∫ s in (0 : ℝ)..T, ‖u.toFun s‖ ^ 2 := by
  have hT : 0 ≤ T := ht.le.trans htT
  have hspec' : ∀ᵐ s ∂timeMeasure T, ∀ i,
      b.repr (u.deriv s) i = -lam i * b.repr (u.toFun s) i := by
    filter_upwards [hrep, hspec] with s hrep_s hspec_s
    rw [← hrep_s]
    exact hspec_s
  have hsol : ∀ s ∈ Icc (0 : ℝ) T,
      u.toFun s = abstractSpectralSemigroup b hlam s u.initial :=
    fun s hs => strongSolution_eq_abstractSpectralSemigroup b hlam u hspec' hs
  have hmono : ∀ s ∈ Icc (0 : ℝ) T, s ≤ t → ‖u.toFun t‖ ≤ ‖u.toFun s‖ := by
    intro s hs hst
    have hst_nn : 0 ≤ t - s := sub_nonneg.mpr hst
    have hst_eq : t - s + s = t := by ring
    calc
      ‖u.toFun t‖ = ‖abstractSpectralSemigroup b hlam t u.initial‖ := by
        rw [hsol t ⟨ht.le, htT⟩]
      _ = ‖abstractSpectralSemigroup b hlam (t - s + s) u.initial‖ := by
        rw [hst_eq]
      _ = ‖(abstractSpectralSemigroup b hlam (t - s)).comp
          (abstractSpectralSemigroup b hlam s) u.initial‖ := by
        rw [abstractSpectralSemigroup_apply_add b hlam hst_nn hs.1]
      _ = ‖abstractSpectralSemigroup b hlam (t - s)
          (abstractSpectralSemigroup b hlam s u.initial)‖ := rfl
      _ ≤ ‖abstractSpectralSemigroup b hlam (t - s)‖ *
          ‖abstractSpectralSemigroup b hlam s u.initial‖ :=
        (abstractSpectralSemigroup b hlam (t - s)).le_opNorm _
      _ ≤ 1 * ‖abstractSpectralSemigroup b hlam s u.initial‖ := by
        refine mul_le_mul_of_nonneg_right
          (abstractSpectralSemigroup_opNorm_le_one b hlam (t - s)) (norm_nonneg _)
      _ = ‖u.toFun s‖ := by
        rw [one_mul, ← hsol s hs]
  have hmeasure : timeMeasure t ≤ timeMeasure T :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl htT) le_rfl
  have hInt : Integrable (fun s => ‖u.toFun s‖ ^ 2) (timeMeasure T) :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable u.toFunL2)).mp (Lp.memLp u.toFunL2) |>.congr ?_
  · have hb : ∀ᵐ s ∂timeMeasure t, ‖u.toFun t‖ ^ 2 ≤ ‖u.toFun s‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact pow_le_pow_left₀ (norm_nonneg _) (hmono s ⟨hs.1, hs.2.trans htT⟩ hs.2) 2
    have hbound := integral_mono_ae (integrable_const (‖u.toFun t‖ ^ 2))
      (hInt.mono_measure hmeasure) hb
    rw [integral_const, timeMeasure_real_univ ht.le] at hbound
    have hnonneg : 0 ≤ᵐ[timeMeasure T] fun s => ‖u.toFun s‖ ^ 2 :=
      Filter.Eventually.of_forall fun s => sq_nonneg _
    have hle : (∫ s, ‖u.toFun s‖ ^ 2 ∂timeMeasure t) ≤
        ∫ s, ‖u.toFun s‖ ^ 2 ∂timeMeasure T :=
      integral_mono_measure hmeasure hnonneg hInt
    have htpos : 0 < t := ht
    have hnorm : (∫ s, ‖u.toFun s‖ ^ 2 ∂timeMeasure T) =
        ∫ s in (0 : ℝ)..T, ‖u.toFun s‖ ^ 2 := by
      simp only [timeMeasure]
      rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
    rw [hnorm] at hle
    have hbound' : ‖u.toFun t‖ ^ 2 * t ≤
        ∫ s in (0 : ℝ)..T, ‖u.toFun s‖ ^ 2 := by
      calc
        ‖u.toFun t‖ ^ 2 * t = ∫ s, ‖u.toFun t‖ ^ 2 ∂timeMeasure t := by
          rw [integral_const, timeMeasure_real_univ ht.le]
          ring
        _ = t * ‖u.toFun t‖ ^ 2 := by
          rw [integral_const, timeMeasure_real_univ ht.le]
          ring
        _ ≤ ∫ s, ‖u.toFun s‖ ^ 2 ∂timeMeasure t := hbound
        _ ≤ ∫ s in (0 : ℝ)..T, ‖u.toFun s‖ ^ 2 := hle
    rw [show (1 / t) * ∫ s in (0 : ℝ)..T, ‖u.toFun s‖ ^ 2 =
        (∫ s in (0 : ℝ)..T, ‖u.toFun s‖ ^ 2) / t by ring]
    exact (le_div_iff₀ htpos).mpr hbound'
  · filter_upwards [TimeSobolev.coeFn_ofContinuousOn u.continuousOn_toFun,
      ae_restrict_mem measurableSet_Icc] with s hs hmem
    simpa only [timeH1.toFunL2] using congrArg (fun x : X => ‖x‖ ^ 2) hs

end DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
