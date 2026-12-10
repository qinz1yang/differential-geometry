module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.CrossScaleParabolicTraceEnergy
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.LocallyLipschitzTruncation
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.FieldIdentification

open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale
open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter intervalIntegral
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a : ℝ} {T : ℝ}

def recentredCarrier (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    timeH1 (TensorHs (I := I) (M := M) g r s a) T :=
  TimeSobolev.timeH1.mk (0 : TensorHs (I := I) (M := M) g r s a)
    (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).deriv

def recentredHiL2 (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 2)) T :=
  maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce -
    TimeSobolev.const T u₀

omit [NeZero (Module.finrank ℝ E)] in
theorem recentredCarrier_toFun_coeff (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (i : Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ((recentredCarrier (I := I) (M := M) hT u₀ gforce).toFun t).coeff i =
      ∫ s in (0 : ℝ)..t,
        ((maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).deriv s).coeff i := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  set lo := recentredCarrier (I := I) (M := M) hT u₀ gforce with hlo_def
  have hderiv : lo.deriv = (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).deriv := by
    rw [hlo_def, recentredCarrier, TimeSobolev.timeH1.deriv_mk]
  rw [← hderiv]
  have hcomm : ∫ s in (0 : ℝ)..t, (lo.deriv s).coeff i =
      (coeffCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := a) i)
        (∫ s in (0 : ℝ)..t, lo.deriv s) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm
      (coeffCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := a) i)
      (lo.intervalIntegrable_deriv h0 ht)]
    rfl
  have hval : (lo.toFun t).coeff i =
      (coeffCLM (I := I) (M := M) (g := g) (r := r) (s := s) (σ := a) i) (lo.toFun t) := rfl
  rw [hval, TimeSobolev.timeH1.toFun_apply, map_add, hcomm]
  have hinit : lo.initial = (0 : TensorHs (I := I) (M := M) g r s a) := by
    rw [hlo_def, recentredCarrier, TimeSobolev.timeH1.initial_mk]
  rw [hinit, map_zero, zero_add]

omit [NeZero (Module.finrank ℝ E)] in
theorem recentred_link (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ∀ᵐ t ∂(timeMeasure T),
      tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 2 by linarith)
          (recentredHiL2 (I := I) (M := M) hT u₀ gforce t) =
        (recentredCarrier (I := I) (M := M) hT u₀ gforce).toFun t := by
  have : Countable (Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :=
    MaximalRegularity.countable_tensorEigenIdx (I := I) (M := M)
      (g := g) (r := r) (s := s) h_compact
  have hper : ∀ i : Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      ∀ᵐ t ∂(timeMeasure T),
        (recentredHiL2 (I := I) (M := M) hT u₀ gforce t).coeff i =
          ((recentredCarrier (I := I) (M := M) hT u₀ gforce).toFun t).coeff i := by
    intro i
    have hsub := Lp.coeFn_sub
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce)
      (TimeSobolev.const T u₀)
    have hconst := TimeSobolev.coeFn_const (X := TensorHs (I := I) (M := M) g r s (a + 2))
      (T := T) u₀
    have hstruct := maximalRegularityDuhamelSolutionField_coeff_ae (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT u₀ gforce i
    filter_upwards [hsub, hconst, hstruct,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t htsub htconst htstruct htmem
    have hlhs : (recentredHiL2 (I := I) (M := M) hT u₀ gforce t).coeff i =
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce t).coeff i -
          u₀.coeff i := by
      rw [recentredHiL2, htsub, Pi.sub_apply, htconst]
      simp only [sub_eq_add_neg, TensorHs.add_coeff, TensorHs.neg_coeff]
    rw [hlhs, htstruct,
      recentredCarrier_toFun_coeff (I := I) (M := M) hT u₀ gforce i htmem]
    ring
  rw [← MeasureTheory.ae_all_iff] at hper
  filter_upwards [hper] with t ht
  refine TensorHs.ext ?_
  funext i
  rw [Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply]
  exact ht i

def maximalRegularityRecentredCrossScaleField (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    CrossScaleField (I := I) (M := M) g r s a T where
  highRegularity := recentredHiL2 (I := I) (M := M) hT u₀ gforce
  lowRegularity := recentredCarrier (I := I) (M := M) hT u₀ gforce
  link := recentred_link (I := I) (M := M) (h_compact := h_compact) hT u₀ gforce

omit [NeZero (Module.finrank ℝ E)] in
theorem recentred_repr_zero (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    (maximalRegularityRecentredCrossScaleField (I := I) (M := M)
        (h_compact := h_compact) hT u₀ gforce).repr 0 =
      (0 : TensorHs (I := I) (M := M) g r s (a + 1)) := by
  set u := maximalRegularityRecentredCrossScaleField (I := I) (M := M)
    (h_compact := h_compact) hT u₀ gforce with hu_def
  refine TensorHs.ext ?_
  funext i
  rw [u.repr_coeff hT ⟨le_rfl, hT.le⟩ i, TensorHs.zero_coeff]
  change (u.lowRegularity.toFun 0).coeff i = 0
  rw [TimeSobolev.timeH1.toFun_zero]
  change (recentredCarrier (I := I) (M := M) hT u₀ gforce).initial.coeff i = 0
  rw [recentredCarrier, TimeSobolev.timeH1.initial_mk, TensorHs.zero_coeff]

omit [NeZero (Module.finrank ℝ E)] in
theorem recentred_repr_eq_field_sub (hT : 0 < T) (hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ∀ᵐ t ∂(timeMeasure T),
      (maximalRegularityRecentredCrossScaleField (I := I) (M := M)
          (h_compact := h_compact) hT u₀ gforce).repr t =
        maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce t -
          tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show (a + 1) ≤ a + 2 by linarith) u₀ := by
  have : Countable (Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :=
    MaximalRegularity.countable_tensorEigenIdx (I := I) (M := M)
      (g := g) (r := r) (s := s) h_compact
  set u := maximalRegularityRecentredCrossScaleField (I := I) (M := M)
    (h_compact := h_compact) hT u₀ gforce with hu_def
  have hper : ∀ i : Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      ∀ᵐ t ∂(timeMeasure T),
        (u.repr t).coeff i =
          (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce t).coeff i -
            u₀.coeff i := by
    intro i
    have hHa1 := timeModeCoeff_coeFn (I := I) (M := M)
      (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce) i
    have hHa1mode : timeModeCoeff (I := I) (M := M)
        (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce) i =
          homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i +
            solutionModeCoeff (I := I) (M := M) (a := a) hT.le gforce i := by
      rw [maximalRegularityDuhamelSolutionFieldHa1, timeModeCoeff_add (I := I) (M := M),
        maximalRegularityHomogeneousSolutionFieldHa1_timeModeCoeff (I := I) (M := M) (a := a)
          (T := T) hT.le u₀ i,
        maximalRegularitySolutionFieldHa1_timeModeCoeff (I := I) (M := M)
          (h_compact := h_compact) (a := a) hT hT1 gforce i]
    have haddcoe := Lp.coeFn_add
      (homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i)
      (solutionModeCoeff (I := I) (M := M) (a := a) hT.le gforce i)
    have hA := homModeCoeff_eq_initial_add_integral (I := I) (M := M) (a := a) (T := T) u₀ i
    have hB := solutionModeCoeff_eq_integral (I := I) (M := M) (a := a) hT.le gforce i
    filter_upwards [hHa1, haddcoe, hA, hB,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t htHa1 htadd htA htB htmem
    have hfield : (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce t).coeff i =
        u₀.coeff i + (∫ s in (0 : ℝ)..t,
            (homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i) s) +
          ∫ s in (0 : ℝ)..t, (derivModeCoeff (I := I) (M := M) (a := a) hT.le gforce i) s := by
      rw [← htHa1, hHa1mode, htadd, Pi.add_apply, htA, htB]
    have hrepr : (u.repr t).coeff i =
        ∫ s in (0 : ℝ)..t,
          ((maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).deriv s).coeff i := by
      rw [u.repr_coeff hT htmem i]
      exact recentredCarrier_toFun_coeff (I := I) (M := M) hT u₀ gforce i htmem
    have hsplit_int : (∫ s in (0 : ℝ)..t,
          ((maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).deriv s).coeff i) =
        (∫ s in (0 : ℝ)..t,
            (homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i) s) +
          ∫ s in (0 : ℝ)..t, (derivModeCoeff (I := I) (M := M) (a := a) hT.le gforce i) s := by
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, le_trans htmem.1 htmem.2⟩
      have hint_hom : IntervalIntegrable
          (fun s => (homDerivModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i) s)
          volume 0 t :=
        ((TimeSobolev.integrableOn _).mono_set (uIcc_subset_Icc h0 htmem)).intervalIntegrable
      have hint_duhamel : IntervalIntegrable
          (fun s => (derivModeCoeff (I := I) (M := M) (a := a) hT.le gforce i) s)
          volume 0 t :=
        ((TimeSobolev.integrableOn _).mono_set (uIcc_subset_Icc h0 htmem)).intervalIntegrable
      rw [← intervalIntegral.integral_add hint_hom hint_duhamel]
      refine intervalIntegral.integral_congr_ae ?_
      have hderiv_coe := maximalRegularityDuhamelMap_deriv_coeff_ae (I := I) (M := M)
        (h_compact := h_compact) (a := a) hT u₀ gforce i
      have hsub : Set.uIoc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
        (Set.uIoc_subset_uIcc).trans (uIcc_subset_Icc h0 htmem)
      have hae := ae_restrict_of_ae_restrict_of_subset (μ := volume) hsub hderiv_coe
      rw [ae_restrict_iff' measurableSet_uIoc] at hae
      filter_upwards [hae] with s hs hsmem
      rw [hs hsmem]
    rw [hrepr, hsplit_int, hfield]
    ring
  rw [← MeasureTheory.ae_all_iff] at hper
  filter_upwards [hper] with t ht
  refine TensorHs.ext ?_
  funext i
  have hti := ht i
  simp only [sub_eq_add_neg, TensorHs.add_coeff, TensorHs.neg_coeff,
    Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply]
  rw [← sub_eq_add_neg]
  exact hti

omit [NeZero (Module.finrank ℝ E)] in
theorem timeModeCoeff_const_top
    (c : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M) (TimeSobolev.const T c) i =
      TimeSobolev.const T (c.coeff i) := by
  refine Lp.ext ?_
  have hlhs := timeModeCoeff_coeFn (I := I) (M := M) (TimeSobolev.const T c) i
  have hconst := TimeSobolev.coeFn_const (X := TensorHs (I := I) (M := M) g r s (a + 2))
    (T := T) c
  have hrhs := TimeSobolev.coeFn_const (X := ℝ) (T := T) (c.coeff i)
  filter_upwards [hlhs, hconst, hrhs] with t htlhs htconst htrhs
  rw [htlhs, htconst, htrhs]

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_timeModeCoeff_const_top_sq
    (c : TensorHs (I := I) (M := M) g r s (a + 2))
    (i : Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (hT : 0 ≤ T) :
    ‖timeModeCoeff (I := I) (M := M) (TimeSobolev.const T c) i‖ ^ 2 =
      T * (c.coeff i) ^ 2 := by
  rw [timeModeCoeff_const_top, TimeSobolev.norm_const, mul_pow, Real.sq_sqrt hT,
    Real.norm_eq_abs, sq_abs]

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityHomogeneousSolutionField_norm_le
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) (hT : 0 ≤ T) :
    ‖maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀‖ ≤
      Real.sqrt T * ‖u₀‖ := by
  rw [show Real.sqrt T * ‖u₀‖ = 1 * ‖TimeSobolev.const T u₀‖ by
    rw [TimeSobolev.norm_const, one_mul]]
  refine norm_le_of_weighted_perMode_le (I := I) (M := M)
    (a := a + 2) (b := a + 2) (h_compact := h_compact) (C := 1) (by norm_num) _ _ (fun i => ?_)
  rw [maximalRegularityHomogeneousSolutionField_timeModeCoeff (I := I) (M := M) (a := a) (T := T) hT u₀ i,
    norm_timeModeCoeff_const_top_sq (I := I) (M := M) (a := a) u₀ i hT, one_pow, one_mul,
    mul_left_comm]
  exact weighted_homModeCoeff_le (I := I) (M := M) (a := a) (T := T) hT u₀ i

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityHomogeneousDerivField_norm_le
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2)) (hT : 0 ≤ T) :
    ‖maximalRegularityHomogeneousDerivField (I := I) (M := M) a T u₀‖ ≤
      Real.sqrt T * ‖u₀‖ := by
  rw [show Real.sqrt T * ‖u₀‖ = 1 * ‖TimeSobolev.const T u₀‖ by
    rw [TimeSobolev.norm_const, one_mul]]
  refine norm_le_of_weighted_perMode_le (I := I) (M := M)
    (a := a + 2) (b := a) (h_compact := h_compact) (C := 1) (by norm_num) _ _ (fun i => ?_)
  rw [maximalRegularityHomogeneousDerivField_timeModeCoeff (I := I) (M := M) (a := a) (T := T) hT u₀ i,
    norm_timeModeCoeff_const_top_sq (I := I) (M := M) (a := a) u₀ i hT, one_pow, one_mul,
    mul_left_comm]
  exact weighted_homDerivModeCoeff_le (I := I) (M := M) (a := a) (T := T) hT u₀ i

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularitySolutionField_norm_le
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (hT : 0 ≤ T) (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularitySolutionField (I := I) (M := M) a hT f‖ ≤ (1 + T) * ‖f‖ := by
  refine norm_le_of_weighted_perMode_le (I := I) (M := M)
    (a := a) (b := a + 2) (h_compact := h_compact) (C := 1 + T)
    (by linarith) _ f (fun i => ?_)
  rw [maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT f i]
  exact weighted_solutionModeCoeff_le (I := I) (M := M) (a := a) hT f i

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDerivField_norm_le
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (hT : 0 ≤ T) (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖maximalRegularityDerivField (I := I) (M := M) a hT f‖ ≤ 2 * ‖f‖ := by
  refine norm_le_of_weighted_perMode_le (I := I) (M := M)
    (a := a) (b := a) (h_compact := h_compact) (C := 2) (by norm_num) _ f (fun i => ?_)
  rw [maximalRegularityDerivField_timeModeCoeff (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT f i]
  exact weighted_derivModeCoeff_le (I := I) (M := M) (a := a) hT f i

theorem timeL2_norm_le_of_ae_bound
    {X : Type*} [NormedAddCommGroup X]
    (f : timeL2 X T) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ s ∂(timeMeasure T), ‖f s‖ ≤ C) :
    ‖f‖ ≤ Real.sqrt T * C := by
  have h := Lp.norm_le_of_ae_bound (μ := timeMeasure T) hC hbound
  have hcoe : ((measureUnivNNReal (timeMeasure T) : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) =
      Real.sqrt T := by
    rcases le_or_gt 0 T with hT | hT
    · have hm : ((measureUnivNNReal (timeMeasure T) : ℝ≥0) : ℝ) = T := by
        change (timeMeasure T Set.univ).toReal = T
        rw [TimeSobolev.timeMeasure_univ]
        exact ENNReal.toReal_ofReal hT
      rw [hm, Real.sqrt_eq_rpow]
    · have hm : ((measureUnivNNReal (timeMeasure T) : ℝ≥0) : ℝ) = 0 := by
        change (timeMeasure T Set.univ).toReal = 0
        rw [TimeSobolev.timeMeasure_univ, ENNReal.ofReal_eq_zero.2 hT.le,
          ENNReal.toReal_zero]
      rw [hm, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
        Real.sqrt_eq_zero'.2 hT.le]
  rw [show ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) by norm_num, hcoe] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
theorem truncatedNonlin_norm_le {L_R : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    {N : TensorHs (I := I) (M := M) g r s (a + 1) →
      TensorHs (I := I) (M := M) g r s a}
    {u₀' : TensorHs (I := I) (M := M) g r s (a + 1)}
    (hN : LipschitzOnWith L_R N (Metric.closedBall u₀' R))
    (v : TensorHs (I := I) (M := M) g r s (a + 1)) :
    ‖truncatedNonlin (I := I) (M := M) N u₀' R v‖ ≤ ‖N u₀'‖ + (L_R : ℝ) * R := by
  have hρmem : recenteredBallRetraction u₀' R v ∈ Metric.closedBall u₀' R :=
    recenteredBallRetraction_mapsTo (X := _) hR u₀' (Set.mem_univ v)
  have hcentre : u₀' ∈ Metric.closedBall u₀' R := Metric.mem_closedBall_self hR
  have hdist : dist (recenteredBallRetraction u₀' R v) u₀' ≤ R := by
    rw [← Metric.mem_closedBall]; exact hρmem
  have hlip : ‖N (recenteredBallRetraction u₀' R v) - N u₀'‖ ≤ (L_R : ℝ) * R := by
    rw [← dist_eq_norm]
    refine le_trans (hN.dist_le_mul _ hρmem _ hcentre) ?_
    exact mul_le_mul_of_nonneg_left hdist L_R.coe_nonneg
  calc ‖truncatedNonlin (I := I) (M := M) N u₀' R v‖
      = ‖N (recenteredBallRetraction u₀' R v)‖ := rfl
    _ = ‖(N (recenteredBallRetraction u₀' R v) - N u₀') + N u₀'‖ := by rw [sub_add_cancel]
    _ ≤ ‖N (recenteredBallRetraction u₀' R v) - N u₀'‖ + ‖N u₀'‖ := norm_add_le _ _
    _ ≤ (L_R : ℝ) * R + ‖N u₀'‖ := by linarith [hlip]
    _ = ‖N u₀'‖ + (L_R : ℝ) * R := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem nemytskiiHa1_truncated_norm_le {L_R : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    {N : TensorHs (I := I) (M := M) g r s (a + 1) →
      TensorHs (I := I) (M := M) g r s a}
    {u₀' : TensorHs (I := I) (M := M) g r s (a + 1)}
    (hN : LipschitzOnWith L_R N (Metric.closedBall u₀' R))
    (field : timeL2 (TensorHs (I := I) (M := M) g r s (a + 1)) T) :
    ‖nemytskiiHa1 (I := I) (M := M)
        (truncatedNonlin_lipschitzWith (I := I) (M := M) hR hN) field‖ ≤
      Real.sqrt T * (‖N u₀'‖ + (L_R : ℝ) * R) := by
  have hCnn : 0 ≤ ‖N u₀'‖ + (L_R : ℝ) * R := by positivity
  refine timeL2_norm_le_of_ae_bound _ hCnn ?_
  have hcoe := nemytskiiHa1_coeFn (I := I) (M := M)
    (truncatedNonlin_lipschitzWith (I := I) (M := M) hR hN) field
  filter_upwards [hcoe] with t ht
  rw [ht]
  exact truncatedNonlin_norm_le (I := I) (M := M) hR hN (field t)

omit [NeZero (Module.finrank ℝ E)] in
theorem recentred_repr_normSq_le (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖(maximalRegularityRecentredCrossScaleField (I := I) (M := M)
        (h_compact := h_compact) hT u₀ gforce).repr t‖ ^ 2 ≤
      Real.sqrt T *
          ‖recentredHiL2 (I := I) (M := M) hT u₀ gforce‖ ^ 2 +
        (Real.sqrt T)⁻¹ *
          ‖(maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).deriv‖ ^ 2 := by
  set u := maximalRegularityRecentredCrossScaleField (I := I) (M := M)
    (h_compact := h_compact) hT u₀ gforce with hu_def
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have henergy := u.normSq_repr_le_initial_add_integral hT ht
  rw [recentred_repr_zero (I := I) (M := M) (h_compact := h_compact) hT u₀ gforce,
    norm_zero] at henergy
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at henergy
  refine le_trans henergy ?_
  have hhi_sq : IntegrableOn (fun s => ‖u.highRegularity s‖ ^ 2) (Set.Icc (0 : ℝ) T) volume := by
    have hLp : MemLp (fun s => u.highRegularity s) 2 (timeMeasure T) := Lp.memLp u.highRegularity
    have hint := hLp.integrable_norm_rpow (by norm_num) (by norm_num)
    have hpow : (fun x => ‖u.highRegularity x‖ ^ (2 : ℝ≥0∞).toReal) = (fun x => ‖u.highRegularity x‖ ^ 2) := by
      funext x; rw [show ((2 : ℝ≥0∞).toReal) = (2 : ℝ) by norm_num, Real.rpow_two]
    rw [hpow] at hint; exact hint
  have hlo_sq : IntegrableOn (fun s => ‖u.lowRegularity.deriv s‖ ^ 2) (Set.Icc (0 : ℝ) T) volume := by
    have hLp : MemLp (fun s => u.lowRegularity.deriv s) 2 (timeMeasure T) := Lp.memLp u.lowRegularity.deriv
    have hint := hLp.integrable_norm_rpow (by norm_num) (by norm_num)
    have hpow : (fun x => ‖u.lowRegularity.deriv x‖ ^ (2 : ℝ≥0∞).toReal) = (fun x => ‖u.lowRegularity.deriv x‖ ^ 2) := by
      funext x; rw [show ((2 : ℝ≥0∞).toReal) = (2 : ℝ) by norm_num, Real.rpow_two]
    rw [hpow] at hint; exact hint
  have hstep1 : (∫ s in (0 : ℝ)..t, 2 * (‖u.highRegularity s‖ * ‖u.lowRegularity.deriv s‖)) ≤
      ∫ s in Set.Icc (0 : ℝ) T, 2 * (‖u.highRegularity s‖ * ‖u.lowRegularity.deriv s‖) := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_mono_set (u.integrableOn_energyBound)
      (ae_of_all _ (fun s => by positivity)) ?_
    exact LE.le.eventuallySubset
      (fun x (hx : x ∈ Set.Ioc (0 : ℝ) t) => ⟨le_of_lt hx.1, le_trans hx.2 ht.2⟩)
  refine le_trans hstep1 ?_
  have hyoung : ∀ s, 2 * (‖u.highRegularity s‖ * ‖u.lowRegularity.deriv s‖) ≤
      Real.sqrt T * ‖u.highRegularity s‖ ^ 2 + (Real.sqrt T)⁻¹ * ‖u.lowRegularity.deriv s‖ ^ 2 := by
    intro s
    have hkey : 0 ≤ (Real.sqrt (Real.sqrt T) * ‖u.highRegularity s‖ -
        (Real.sqrt (Real.sqrt T))⁻¹ * ‖u.lowRegularity.deriv s‖) ^ 2 := sq_nonneg _
    have hssT_pos : 0 < Real.sqrt (Real.sqrt T) := Real.sqrt_pos.mpr hsqrtT_pos
    have hssT_sq : Real.sqrt (Real.sqrt T) ^ 2 = Real.sqrt T := Real.sq_sqrt hsqrtT_pos.le
    have hinv_sq : (Real.sqrt (Real.sqrt T))⁻¹ ^ 2 = (Real.sqrt T)⁻¹ := by
      rw [inv_pow, hssT_sq]
    have hmid : Real.sqrt (Real.sqrt T) * (Real.sqrt (Real.sqrt T))⁻¹ = 1 :=
      mul_inv_cancel₀ (ne_of_gt hssT_pos)
    nlinarith only [hkey, hssT_sq, hinv_sq, hmid,
      mul_nonneg (norm_nonneg (u.highRegularity s)) (norm_nonneg (u.lowRegularity.deriv s))]
  have hbound_int : IntegrableOn
      (fun s => Real.sqrt T * ‖u.highRegularity s‖ ^ 2 + (Real.sqrt T)⁻¹ * ‖u.lowRegularity.deriv s‖ ^ 2)
      (Set.Icc (0 : ℝ) T) volume :=
    (hhi_sq.const_mul (Real.sqrt T)).add (hlo_sq.const_mul (Real.sqrt T)⁻¹)
  refine le_trans (setIntegral_mono (u.integrableOn_energyBound) hbound_int
    (fun s => hyoung s)) ?_
  rw [MeasureTheory.integral_add (hhi_sq.const_mul (Real.sqrt T))
      (hlo_sq.const_mul (Real.sqrt T)⁻¹),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hhi_norm : ‖recentredHiL2 (I := I) (M := M) hT u₀ gforce‖ ^ 2 =
      ∫ s in Set.Icc (0 : ℝ) T, ‖u.highRegularity s‖ ^ 2 :=
    TimeSobolev.norm_sq_eq_integral _
  have hlo_norm : ‖(maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).deriv‖ ^ 2 =
      ∫ s in Set.Icc (0 : ℝ) T, ‖u.lowRegularity.deriv s‖ ^ 2 :=
    TimeSobolev.norm_sq_eq_integral _
  rw [hhi_norm, hlo_norm]

omit [NeZero (Module.finrank ℝ E)] in
theorem recentredHi_norm_le (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖recentredHiL2 (I := I) (M := M) hT u₀ gforce‖ ≤
      2 * Real.sqrt T * ‖u₀‖ + (1 + T) * ‖gforce‖ := by
  rw [recentredHiL2, maximalRegularityDuhamelSolutionField]
  refine le_trans (norm_sub_le _ _) ?_
  refine le_trans (add_le_add (norm_add_le _ _) (le_refl _)) ?_
  have hhom := maximalRegularityHomogeneousSolutionField_norm_le (I := I) (M := M)
    (h_compact := h_compact) u₀ hT.le
  have hduh := maximalRegularitySolutionField_norm_le (I := I) (M := M)
    (h_compact := h_compact) hT.le gforce
  have hconst : ‖TimeSobolev.const T u₀‖ = Real.sqrt T * ‖u₀‖ := TimeSobolev.norm_const T u₀
  rw [hconst]
  have : Real.sqrt T * ‖u₀‖ + (1 + T) * ‖gforce‖ + Real.sqrt T * ‖u₀‖ =
      2 * Real.sqrt T * ‖u₀‖ + (1 + T) * ‖gforce‖ := by ring
  linarith [hhom, hduh]

omit [NeZero (Module.finrank ℝ E)] in
theorem recentredCarrier_deriv_norm_le (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    ‖(maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).deriv‖ ≤
      Real.sqrt T * ‖u₀‖ + 2 * ‖gforce‖ := by
  rw [maximalRegularityDuhamelMap_deriv (I := I) (M := M) (a := a) (T := T) hT u₀ gforce]
  refine le_trans (norm_add_le _ _) ?_
  have hhom := maximalRegularityHomogeneousDerivField_norm_le (I := I) (M := M)
    (h_compact := h_compact) u₀ hT.le
  have hduh := maximalRegularityDerivField_norm_le (I := I) (M := M)
    (h_compact := h_compact) hT.le gforce
  linarith [hhom, hduh]

omit [NeZero (Module.finrank ℝ E)] in
theorem recentred_repr_normSq_le_of_smallForcing (hT : 0 < T) (hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    {C : ℝ} (hC : 0 ≤ C) (hgforce : ‖gforce‖ ≤ Real.sqrt T * C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖(maximalRegularityRecentredCrossScaleField (I := I) (M := M)
        (h_compact := h_compact) hT u₀ gforce).repr t‖ ^ 2 ≤
      Real.sqrt T * (4 * (‖u₀‖ + C) ^ 2 + (‖u₀‖ + 2 * C) ^ 2) := by
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hsqrtT_le_one : Real.sqrt T ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
    exact Real.sqrt_le_sqrt hT1
  have henergy := recentred_repr_normSq_le (I := I) (M := M)
    (h_compact := h_compact) hT u₀ gforce ht
  have hhi := recentredHi_norm_le (I := I) (M := M)
    (h_compact := h_compact) hT u₀ gforce
  have hderiv := recentredCarrier_deriv_norm_le (I := I) (M := M)
    (h_compact := h_compact) hT u₀ gforce
  have hhi' : ‖recentredHiL2 (I := I) (M := M) hT u₀ gforce‖ ≤
      2 * Real.sqrt T * (‖u₀‖ + C) := by
    refine le_trans hhi ?_
    have h1 : (1 + T) * ‖gforce‖ ≤ 2 * (Real.sqrt T * C) := by
      have : (1 + T) ≤ 2 := by linarith
      have hgn : 0 ≤ ‖gforce‖ := norm_nonneg _
      nlinarith only [hgforce, hgn, mul_nonneg (Real.sqrt_nonneg T) hC, this]
    nlinarith only [h1, Real.sqrt_nonneg T, norm_nonneg u₀, hC]
  have hderiv' : ‖(maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).deriv‖ ≤
      Real.sqrt T * (‖u₀‖ + 2 * C) := by
    refine le_trans hderiv ?_
    nlinarith only [hgforce, Real.sqrt_nonneg T, norm_nonneg u₀, hC]
  have hhi_sq : ‖recentredHiL2 (I := I) (M := M) hT u₀ gforce‖ ^ 2 ≤
      (2 * Real.sqrt T * (‖u₀‖ + C)) ^ 2 := by
    have hnn : 0 ≤ 2 * Real.sqrt T * (‖u₀‖ + C) := by positivity
    nlinarith only [hhi', norm_nonneg (recentredHiL2 (I := I) (M := M) hT u₀ gforce), hnn]
  have hderiv_sq : ‖(maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).deriv‖ ^ 2 ≤
      (Real.sqrt T * (‖u₀‖ + 2 * C)) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt T * (‖u₀‖ + 2 * C) := by positivity
    nlinarith only [hderiv', norm_nonneg ((maximalRegularityDuhamelMap (I := I) (M := M)
      a hT u₀ gforce).deriv), hnn]
  refine le_trans henergy ?_
  have hssq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have hbound1 : Real.sqrt T *
        ‖recentredHiL2 (I := I) (M := M) hT u₀ gforce‖ ^ 2 ≤
      Real.sqrt T * (4 * T * (‖u₀‖ + C) ^ 2) := by
    refine mul_le_mul_of_nonneg_left (le_trans hhi_sq (le_of_eq ?_)) hsqrtT_pos.le
    rw [mul_pow, mul_pow, hssq]; ring
  have hbound2 : (Real.sqrt T)⁻¹ *
        ‖(maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).deriv‖ ^ 2 ≤
      Real.sqrt T * (‖u₀‖ + 2 * C) ^ 2 := by
    have hstep : (Real.sqrt T)⁻¹ *
          ‖(maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce).deriv‖ ^ 2 ≤
        (Real.sqrt T)⁻¹ * (T * (‖u₀‖ + 2 * C) ^ 2) := by
      refine mul_le_mul_of_nonneg_left (le_trans hderiv_sq (le_of_eq ?_)) (by positivity)
      rw [mul_pow, hssq]
    refine le_trans hstep (le_of_eq ?_)
    have heq : (Real.sqrt T)⁻¹ * T = Real.sqrt T := by
      rw [mul_comm, ← div_eq_mul_inv, Real.div_sqrt]
    rw [← mul_assoc, heq]
  have hTle : Real.sqrt T * (4 * T * (‖u₀‖ + C) ^ 2) ≤
      Real.sqrt T * (4 * (‖u₀‖ + C) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hsqrtT_pos.le
    nlinarith only [hT1, hT.le, sq_nonneg (‖u₀‖ + C)]
  nlinarith only [hbound1, hbound2, hTle, hsqrtT_pos.le, sq_nonneg (‖u₀‖ + C),
    sq_nonneg (‖u₀‖ + 2 * C)]

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityDuhamelSolutionFieldHa1_stay (hT : 0 < T) (hT1 : T ≤ 1)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hgforce : ‖gforce‖ ≤ Real.sqrt T * C)
    (hhoriz : Real.sqrt T * (4 * (‖u₀‖ + C) ^ 2 + (‖u₀‖ + 2 * C) ^ 2) ≤ R ^ 2) :
    ∀ᵐ t ∂(timeMeasure T),
      maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce t ∈
        Metric.closedBall
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show (a + 1) ≤ a + 2 by linarith) u₀) R := by
  have hReq := recentred_repr_eq_field_sub (I := I) (M := M)
    (h_compact := h_compact) hT hT1 u₀ gforce
  filter_upwards [hReq, ae_restrict_mem (μ := volume) measurableSet_Icc] with t hteq htmem
  have hsup := recentred_repr_normSq_le_of_smallForcing (I := I) (M := M)
    (h_compact := h_compact) hT hT1 u₀ gforce hC hgforce (t := t) htmem
  rw [Metric.mem_closedBall, dist_eq_norm, ← hteq]
  have hsq : ‖(maximalRegularityRecentredCrossScaleField (I := I) (M := M)
      (h_compact := h_compact) hT u₀ gforce).repr t‖ ^ 2 ≤ R ^ 2 :=
    le_trans hsup hhoriz
  nlinarith only [hsq, norm_nonneg ((maximalRegularityRecentredCrossScaleField (I := I) (M := M)
    (h_compact := h_compact) hT u₀ gforce).repr t), hR]

omit [NeZero (Module.finrank ℝ E)] in
theorem quasilinear_strong_existence_locallyLipschitz_smallTime_stayDischarged_ofCompact
    {N : TensorHs (I := I) (M := M) g r s (a + 1) →
      TensorHs (I := I) (M := M) g r s a}
    {L_R : ℝ≥0} {R : ℝ} (hR : 0 < R)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (hN : LipschitzOnWith L_R N (Metric.closedBall
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show (a + 1) ≤ a + 2 by linarith) u₀) R)) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ {T : ℝ} (hT : 0 < T) (_hTT₀ : T ≤ T₀),
      ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M) a T)
        (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T),
        u = maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce ∧
          gforce =ᵐ[timeMeasure T]
            (fun t => N (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
              a hT u₀ gforce t)) ∧
          TimeSobolev.timeH1.trace0 _ T u =
              tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
                (show a ≤ a + 2 by linarith) u₀ ∧
          TimeSobolev.timeH1.timeDeriv _ T u =
            timeScaleLaplacian (I := I) (M := M) a
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce) +
              nemytskiiHa1 (I := I) (M := M)
                (truncatedNonlin_lipschitzWith (I := I) (M := M) hR.le hN)
                (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce) ∧
          ∀ᵐ t ∂(timeMeasure T),
            maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce t ∈
              Metric.closedBall
                (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
                  (show (a + 1) ≤ a + 2 by linarith) u₀) R := by
  set u₀' := tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
    (show (a + 1) ≤ a + 2 by linarith) u₀ with hu₀'
  set C : ℝ := ‖N u₀'‖ + (L_R : ℝ) * R with hC_def
  have hC_nn : 0 ≤ C := by positivity
  set K2 : ℝ := 4 * (‖u₀‖ + C) ^ 2 + (‖u₀‖ + 2 * C) ^ 2 with hK2_def
  have hK2_nn : 0 ≤ K2 := by positivity
  have hden_pos : 0 < K2 + 1 := by positivity
  obtain ⟨T_R, hT_R_pos, htrunc⟩ :=
    quasilinear_strong_existence_truncated_smallTime_ofCompact (I := I) (M := M)
      (h_compact := h_compact) (R := R) hR.le u₀ hN
  refine ⟨min T_R (min 1 ((R ^ 2 / (K2 + 1)) ^ 2)),
    lt_min hT_R_pos (lt_min one_pos (by positivity)), ?_⟩
  intro T hT hTT₀
  have hT1 : T ≤ 1 :=
    le_trans hTT₀ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hTTR : T ≤ T_R := le_trans hTT₀ (min_le_left _ _)
  have hThoriz : T ≤ (R ^ 2 / (K2 + 1)) ^ 2 :=
    le_trans hTT₀ (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨u, gforce, hu, hfix, htrace, hderiv⟩ := htrunc (T := T) hT hTTR
  have hgforce_small : ‖gforce‖ ≤ Real.sqrt T * C := by
    rw [hfix]
    exact nemytskiiHa1_truncated_norm_le (I := I) (M := M) hR.le hN
      (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce)
  have hhoriz : Real.sqrt T * K2 ≤ R ^ 2 := by
    have hsqrtT_le : Real.sqrt T ≤ R ^ 2 / (K2 + 1) := by
      rw [show R ^ 2 / (K2 + 1) = Real.sqrt ((R ^ 2 / (K2 + 1)) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt hThoriz
    calc Real.sqrt T * K2
        ≤ (R ^ 2 / (K2 + 1)) * K2 :=
          mul_le_mul_of_nonneg_right hsqrtT_le hK2_nn
      _ = R ^ 2 * (K2 / (K2 + 1)) := by rw [div_mul_eq_mul_div, mul_div_assoc]
      _ ≤ R ^ 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one hden_pos]; linarith
      _ = R ^ 2 := mul_one _
  have hstay := maximalRegularityDuhamelSolutionFieldHa1_stay (I := I) (M := M)
    (h_compact := h_compact) hT hT1 u₀ gforce hC_nn hR.le hgforce_small hhoriz
  refine ⟨u, gforce, hu, ?_, htrace, hderiv, hstay⟩
  · conv_lhs => rw [hfix]
    exact nemytskiiHa1_truncated_eqOn_ball (I := I) (M := M) hR.le hN
      (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce) hstay

omit [NeZero (Module.finrank ℝ E)] in
theorem quasilinear_strong_existence_of_lipschitz_on_closed_ball
    [Nontrivial E]
    {N : TensorHs (I := I) (M := M) g r s (a + 1) →
      TensorHs (I := I) (M := M) g r s a}
    {L_R : ℝ≥0} {R : ℝ} (hR : 0 < R)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (hN : LipschitzOnWith L_R N (Metric.closedBall
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show (a + 1) ≤ a + 2 by linarith) u₀) R)) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ {T : ℝ} (hT : 0 < T) (_hTT₀ : T ≤ T₀),
      ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M) a T)
        (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T),
        u = maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce ∧
          gforce =ᵐ[timeMeasure T]
            (fun t => N (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
              a hT u₀ gforce t)) ∧
          TimeSobolev.timeH1.trace0 _ T u =
              tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
                (show a ≤ a + 2 by linarith) u₀ ∧
          TimeSobolev.timeH1.timeDeriv _ T u =
            timeScaleLaplacian (I := I) (M := M) a
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce) +
              gforce ∧
          ∀ᵐ t ∂(timeMeasure T),
            maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce t ∈
              Metric.closedBall
                (tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
                  (show (a + 1) ≤ a + 2 by linarith) u₀) R := by
  let : NeZero (Module.finrank ℝ E) :=
    ⟨(Module.finrank_pos (R := ℝ) (M := E)).ne'⟩
  obtain ⟨T₀, hT₀, hsol⟩ :=
    quasilinear_strong_existence_locallyLipschitz_smallTime_stayDischarged_ofCompact
      (I := I) (M := M) hR
      (DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator
        (I := I) (M := M) g r s) u₀ hN
  refine ⟨T₀, hT₀, ?_⟩
  intro T hT hTT₀
  obtain ⟨u, gforce, hu, hforce, htrace, hderiv, hstay⟩ :=
    hsol hT hTT₀
  refine ⟨u, gforce, hu, hforce, htrace, ?_, hstay⟩
  have htrunc := nemytskiiHa1_truncated_eqOn_ball (I := I) (M := M) hR.le hN
    (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce) hstay
  have hfix : gforce = nemytskiiHa1 (I := I) (M := M)
      (truncatedNonlin_lipschitzWith (I := I) (M := M) hR.le hN)
      (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce) := by
    refine Lp.ext ?_
    exact hforce.trans htrunc.symm
  calc
    TimeSobolev.timeH1.timeDeriv _ T u =
        timeScaleLaplacian (I := I) (M := M) a
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce) +
          nemytskiiHa1 (I := I) (M := M)
            (truncatedNonlin_lipschitzWith (I := I) (M := M) hR.le hN)
            (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u₀ gforce) := hderiv
    _ = timeScaleLaplacian (I := I) (M := M) a
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce) +
        gforce := congrArg
          (fun z => timeScaleLaplacian (I := I) (M := M) a
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce) + z)
          hfix.symm

omit [NeZero (Module.finrank ℝ E)] in
theorem quasilinear_strong_existence_locally_lipschitz
    [Nontrivial E]
    {N : TensorHs (I := I) (M := M) g r s (a + 1) →
      TensorHs (I := I) (M := M) g r s a}
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (hN : LocallyLipschitz N) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ {T : ℝ} (hT : 0 < T) (_hTT₀ : T ≤ T₀),
      ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M) a T)
        (gforce : timeL2 (TensorHs (I := I) (M := M) g r s a) T),
        u = maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ gforce ∧
          gforce =ᵐ[timeMeasure T]
            (fun t => N (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
              a hT u₀ gforce t)) ∧
          TimeSobolev.timeH1.trace0 _ T u =
              tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
                (show a ≤ a + 2 by linarith) u₀ ∧
          TimeSobolev.timeH1.timeDeriv _ T u =
            timeScaleLaplacian (I := I) (M := M) a
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ gforce) +
              gforce := by
  let u₀' := tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
    (show (a + 1) ≤ a + 2 by linarith) u₀
  obtain ⟨L, U, hU, hNU⟩ := hN u₀'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let R := ε / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hclosed : Metric.closedBall u₀' R ⊆ U := by
    refine (Metric.closedBall_subset_ball ?_).trans hball
    dsimp [R]
    linarith
  have hNL : LipschitzOnWith L N (Metric.closedBall u₀' R) :=
    hNU.mono hclosed
  obtain ⟨T₀, hT₀, hsol⟩ :=
    quasilinear_strong_existence_of_lipschitz_on_closed_ball
      (I := I) (M := M) hR u₀ hNL
  refine ⟨T₀, hT₀, ?_⟩
  intro T hT hTT₀
  obtain ⟨u, gforce, hu, hforce, htrace, hderiv, _hstay⟩ :=
    hsol hT hTT₀
  exact ⟨u, gforce, hu, hforce, htrace, hderiv⟩

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
