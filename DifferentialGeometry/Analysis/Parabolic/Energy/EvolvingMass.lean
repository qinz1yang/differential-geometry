module

public import DifferentialGeometry.Analysis.Integration.Measure.Family.Basic
public import DifferentialGeometry.Analysis.Integration.Measure.Family.Continuity
public import DifferentialGeometry.Analysis.Integration.Measure.MovingLevelSet
public import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Basic

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.Energy

open DifferentialGeometry.Analysis.Integration.Measure.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

def evolvingLocalizedIntegral
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) (t : ℝ) : ℝ :=
  ∫ x, cutoff x ^ 2 * u t x
    ∂(riemannianMeasureFamily (I := I) (M := M) g t)

def evolvingLocalizedL2Mass
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) (t : ℝ) : ℝ :=
  ∫ x, cutoff x ^ 2 * u t x ^ 2
    ∂(riemannianMeasureFamily (I := I) (M := M) g t)

def evolvingLocalizedVolumeDistortion
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) (t : ℝ) : ℝ :=
  ∫ x, cutoff x ^ 2 *
      ((1 / 2) * traceTimeDerivMetric (I := I) g t x * u t x ^ 2)
    ∂(riemannianMeasureFamily (I := I) (M := M) g t)

private def strictSuperlevelRamp (n : ℕ) (r : ℝ) : ℝ :=
  min 1 ((n : ℝ) * max r 0)

private theorem continuous_strictSuperlevelRamp (n : ℕ) :
    Continuous (strictSuperlevelRamp n) := by
  exact continuous_const.min
    (continuous_const.mul (continuous_id.max continuous_const))

private theorem strictSuperlevelRamp_nonneg (n : ℕ) (r : ℝ) :
    0 ≤ strictSuperlevelRamp n r := by
  exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))

private theorem tendsto_strictSuperlevelRamp (r : ℝ) :
    Tendsto (fun n => strictSuperlevelRamp n r) atTop
      (𝓝 ({x : ℝ | 0 < x}.indicator (fun _ => (1 : ℝ)) r)) := by
  by_cases hr : 0 < r
  · have htop : Tendsto (fun n : ℕ => (n : ℝ) * r) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hr
    have hevent : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * r :=
      htop.eventually (eventually_ge_atTop 1)
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent] with n hn
    simp [Set.indicator, hr, strictSuperlevelRamp, hr.le, hn]
  · have hr' : r ≤ 0 := le_of_not_gt hr
    simp [Set.indicator, hr, strictSuperlevelRamp, hr']

omit [CompactSpace M] in
theorem evolvingLocalizedL2Mass_nonneg
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) (t : ℝ) :
    0 ≤ evolvingLocalizedL2Mass (I := I) (M := M) g cutoff u t := by
  exact integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem evolvingLocalizedIntegral_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) {K : Set ℝ} (hK : IsCompact K)
    (hg : MetricFamilyRegularAt (I := I) g)
    (hcutoff : Continuous cutoff)
    (hu : Continuous (fun p : ℝ × M => u p.1 p.2)) :
    ContinuousOn
      (evolvingLocalizedIntegral (I := I) (M := M) g cutoff u) K := by
  apply integral_family_cont (I := I) (M := M) hK
  · intro x₀ i j
    exact (hg.continuousOn_chartGramMatrix x₀ i j).mono
      (Set.prod_mono (Set.subset_univ K) Set.Subset.rfl)
  · exact ((hcutoff.comp continuous_snd).pow 2).mul hu |>.continuousOn

theorem evolvingLocalizedIntegral_continuous
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ)
    (hg : MetricFamilyRegularAt (I := I) g)
    (hcutoff : Continuous cutoff)
    (hu : Continuous (fun p : ℝ × M => u p.1 p.2)) :
    Continuous (evolvingLocalizedIntegral (I := I) (M := M) g cutoff u) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hlocal := evolvingLocalizedIntegral_continuousOn
    (I := I) (M := M) g cutoff u
      (K := Icc (t - 1) (t + 1)) isCompact_Icc hg hcutoff hu
  exact hlocal.continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

theorem measurable_evolvingLocalizedSuperlevelIntegral
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) (level : ℝ → ℝ)
    (hg : MetricFamilyRegularAt (I := I) g)
    (hcutoff : Continuous cutoff)
    (hu : Continuous (fun p : ℝ × M => u p.1 p.2))
    (hlevel : Continuous level) :
    Measurable (fun t => ∫ x in {x : M | level t < u t x}, cutoff x ^ 2
      ∂(riemannianMeasureFamily (I := I) (M := M) g t)) := by
  let q : SmoothRiemannianMetric I M := g 0
  let : IsFiniteMeasure (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) q) :=
    Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) q
  have hgram : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun p : ℝ × M =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) α p.2 i j)
        (Set.univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
    intro α i j
    exact hg.continuousOn_chartGramMatrix α i j
  have hrho : Continuous (fun p : ℝ × M =>
      Integration.Measure.riemannianVolumeDensity q (g p.1) p.2) :=
    continuousOn_univ.mp (by
      simpa only [Set.univ_prod_univ] using
        Integration.Measure.riemannianVolumeDensity_family_continuousOn q g hgram)
  have hmain := DifferentialGeometry.Analysis.measurable_integral_superlevel
    (X := M) (nu := Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) q)
    (rho := fun t x => Integration.Measure.riemannianVolumeDensity q (g t) x)
    hrho (fun t x => (Integration.Measure.riemannianVolumeDensity_pos q (g t) x).le)
    (w := fun x => cutoff x ^ 2) (by
      show Continuous (fun x => cutoff x ^ 2)
      exact hcutoff.pow 2)
    (u := u) hu hlevel
  have hmeasure (t : ℝ) :
      riemannianMeasureFamily (I := I) (M := M) g t =
        (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) q).withDensity
          (fun x => ENNReal.ofReal (Integration.Measure.riemannianVolumeDensity q (g t) x)) := by
    rw [riemannianMeasureFamily_def, Integration.Measure.riemannianVolumeMeasure_eq_withDensity]
  convert hmain using 1
  ext t
  rw [hmeasure t]

theorem measurable_evolvingLocalizedSublevelIntegral
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) (level : ℝ → ℝ)
    (hg : MetricFamilyRegularAt (I := I) g)
    (hcutoff : Continuous cutoff)
    (hu : Continuous (fun p : ℝ × M => u p.1 p.2))
    (hlevel : Continuous level) :
    Measurable (fun t => ∫ x in {x : M | u t x < level t}, cutoff x ^ 2
      ∂(riemannianMeasureFamily (I := I) (M := M) g t)) := by
  simpa only [neg_lt_neg_iff] using
    measurable_evolvingLocalizedSuperlevelIntegral
      (I := I) (M := M) g cutoff (fun t x => -u t x) (fun t => -level t)
        hg hcutoff hu.neg hlevel.neg

theorem intervalIntegrable_evolvingLocalizedSuperlevelIntegral
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) (level : ℝ → ℝ)
    (hg : MetricFamilyRegularAt (I := I) g)
    (hcutoff : Continuous cutoff)
    (hu : Continuous (fun p : ℝ × M => u p.1 p.2))
    (hlevel : Continuous level) (a b : ℝ) :
    IntervalIntegrable
      (fun t => ∫ x in {x : M | level t < u t x}, cutoff x ^ 2
        ∂(riemannianMeasureFamily (I := I) (M := M) g t)) volume a b := by
  let mass : ℝ → ℝ := fun t =>
    ∫ x in {x : M | level t < u t x}, cutoff x ^ 2
      ∂(riemannianMeasureFamily (I := I) (M := M) g t)
  let total := evolvingLocalizedIntegral
    (I := I) (M := M) g cutoff (fun _ _ => (1 : ℝ))
  have hmass_meas : Measurable mass := by
    exact measurable_evolvingLocalizedSuperlevelIntegral
      (I := I) (M := M) g cutoff u level hg hcutoff hu hlevel
  have htotal_cont : Continuous total := by
    exact evolvingLocalizedIntegral_continuous
      (I := I) (M := M) g cutoff (fun _ _ => (1 : ℝ))
        hg hcutoff continuous_const
  apply (htotal_cont.intervalIntegrable a b).mono_fun'
    hmass_meas.aestronglyMeasurable.restrict
  filter_upwards with t
  have hnonneg : 0 ≤ mass t := integral_nonneg fun x => sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  let μ := riemannianMeasureFamily (I := I) (M := M) g t
  let : IsFiniteMeasure μ := by
    dsimp only [μ, riemannianMeasureFamily_def]
    exact Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) (g t)
  have hweight_int : Integrable (fun x : M => cutoff x ^ 2) μ :=
    (hcutoff.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle := setIntegral_le_integral hweight_int
    (ae_of_all μ fun x => sq_nonneg (cutoff x))
      (s := {x : M | level t < u t x})
  simpa only [mass, total, evolvingLocalizedIntegral, mul_one, μ] using hle

theorem intervalIntegrable_evolvingLocalizedSublevelIntegral
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) (level : ℝ → ℝ)
    (hg : MetricFamilyRegularAt (I := I) g)
    (hcutoff : Continuous cutoff)
    (hu : Continuous (fun p : ℝ × M => u p.1 p.2))
    (hlevel : Continuous level) (a b : ℝ) :
    IntervalIntegrable
      (fun t => ∫ x in {x : M | u t x < level t}, cutoff x ^ 2
        ∂(riemannianMeasureFamily (I := I) (M := M) g t)) volume a b := by
  simpa only [neg_lt_neg_iff] using
    intervalIntegrable_evolvingLocalizedSuperlevelIntegral
      (I := I) (M := M) g cutoff (fun t x => -u t x) (fun t => -level t)
        hg hcutoff hu.neg hlevel.neg a b

theorem evolvingLocalizedL2Mass_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) {K : Set ℝ} (hK : IsCompact K)
    (hg : MetricFamilyRegularAt (I := I) g)
    (hcutoff : Continuous cutoff)
    (hu : Continuous (fun p : ℝ × M => u p.1 p.2)) :
    ContinuousOn
      (evolvingLocalizedL2Mass (I := I) (M := M) g cutoff u) K := by
  apply integral_family_cont (I := I) (M := M) hK
  · intro x₀ i j
    exact (hg.continuousOn_chartGramMatrix x₀ i j).mono
      (Set.prod_mono (Set.subset_univ K) Set.Subset.rfl)
  · exact (((hcutoff.comp continuous_snd).pow 2).mul (hu.pow 2)).continuousOn

theorem evolvingLocalizedVolumeDistortion_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) {K : Set ℝ} (hK : IsCompact K)
    (hg : MetricFamilyRegularAt (I := I) g)
    (hcutoff : Continuous cutoff)
    (hu : Continuous (fun p : ℝ × M => u p.1 p.2)) :
    ContinuousOn
      (evolvingLocalizedVolumeDistortion (I := I) (M := M) g cutoff u) K := by
  apply integral_family_cont (I := I) (M := M) hK
  · intro x₀ i j
    exact (hg.continuousOn_chartGramMatrix x₀ i j).mono
      (Set.prod_mono (Set.subset_univ K) Set.Subset.rfl)
  · exact
      (((hcutoff.comp continuous_snd).pow 2).mul
        ((continuous_const.mul
          (traceTimeDerivMetric_joint_continuous (I := I) (M := M) hg)).mul
            (hu.pow 2))).continuousOn

theorem hasDerivAt_evolvingLocalizedIntegral
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) (t : ℝ)
    (hg : MetricFamilyRegularAt (I := I) g)
    (hcutoff : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ cutoff)
    (hu : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2)) :
    HasDerivAt
      (evolvingLocalizedIntegral (I := I) (M := M) g cutoff u)
      (∫ x, cutoff x ^ 2 *
          (deriv (fun s => u s x) t +
            (1 / 2) * traceTimeDerivMetric (I := I) g t x * u t x)
        ∂(riemannianMeasureFamily (I := I) (M := M) g t)) t := by
  have hintegrand : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => cutoff p.2 ^ 2 * u p.1 p.2) :=
    ((hcutoff.comp contMDiff_snd).pow 2).mul hu
  have hraw := first_variation_of_volume (I := I) (M := M) (t₀ := t) hg
    (FunctionRegularAt.of_contMDiff
      (fun s x => cutoff x ^ 2 * u s x) hintegrand)
  have hderiv : ∀ x : M,
      deriv (fun s => cutoff x ^ 2 * u s x) t =
        cutoff x ^ 2 * deriv (fun s => u s x) t := by
    intro x
    have hfiber : ContDiff ℝ ∞ (fun s : ℝ => u s x) :=
      contMDiff_iff_contDiff.mp
        (hu.comp (contMDiff_id.prodMk contMDiff_const))
    have hu_at : HasDerivAt (fun s : ℝ => u s x)
        (deriv (fun s : ℝ => u s x) t) t :=
      (hfiber.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hproduct : HasDerivAt (fun s => cutoff x ^ 2 * u s x)
        (cutoff x ^ 2 * deriv (fun s => u s x) t) t :=
      (((hasDerivAt_const t (cutoff x ^ 2)).mul hu_at).congr_deriv (by ring))
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    exact hproduct.deriv
  change HasDerivAt
    (fun s => ∫ x, cutoff x ^ 2 * u s x
      ∂(riemannianMeasureFamily (I := I) (M := M) g s)) _ t
  apply hraw.congr_deriv
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hderiv x]
  ring

theorem hasDerivAt_evolvingLocalizedL2Mass
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) (t : ℝ)
    (hg : MetricFamilyRegularAt (I := I) g)
    (hcutoff : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ cutoff)
    (hu : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2)) :
    HasDerivAt
      (evolvingLocalizedL2Mass (I := I) (M := M) g cutoff u)
      (∫ x, cutoff x ^ 2 *
          (2 * u t x * deriv (fun s => u s x) t +
            (1 / 2) * traceTimeDerivMetric (I := I) g t x * u t x ^ 2)
        ∂(riemannianMeasureFamily (I := I) (M := M) g t)) t := by
  let _ := (inferInstance : CompactSpace M)
  have hu_sq : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2 ^ 2) := hu.pow 2
  have hraw := hasDerivAt_evolvingLocalizedIntegral
    (I := I) (M := M) g cutoff (fun s x => u s x ^ 2) t hg hcutoff hu_sq
  have hderiv : ∀ x : M,
      deriv (fun s => u s x ^ 2) t =
        2 * u t x * deriv (fun s => u s x) t := by
    intro x
    have hfiber : ContDiff ℝ ∞ (fun s : ℝ => u s x) :=
      contMDiff_iff_contDiff.mp
        (hu.comp (contMDiff_id.prodMk contMDiff_const))
    have hu_at : HasDerivAt (fun s : ℝ => u s x)
        (deriv (fun s : ℝ => u s x) t) t :=
      (hfiber.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hsquare : HasDerivAt (fun s => u s x ^ 2)
        (2 * u t x * deriv (fun s => u s x) t) t :=
      ((hu_at.pow 2).congr_deriv (by norm_num)) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    exact hsquare.deriv
  change HasDerivAt
    (evolvingLocalizedIntegral (I := I) (M := M) g cutoff
      (fun s x => u s x ^ 2)) _ t
  apply hraw.congr_deriv
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hderiv x]

theorem deriv_evolvingLocalizedL2Mass_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) {K : Set ℝ} (hK : IsCompact K)
    (hg : MetricFamilyRegularAt (I := I) g)
    (hcutoff : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ cutoff)
    (hu : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2)) :
    ContinuousOn
      (fun s => deriv
        (evolvingLocalizedL2Mass (I := I) (M := M) g cutoff u) s) K := by
  let F : C^∞⟮(modelWithCornersSelf ℝ ℝ).prod I, ℝ × M; ℝ⟯ :=
    ⟨fun p => u p.1 p.2, hu⟩
  have htime : Continuous
      (fun p : ℝ × M => deriv (fun s => u s p.2) p.1) := by
    exact (DifferentialGeometry.contMDiff_partial_deriv_fst I F).continuous.congr
      (fun _ => rfl)
  have hintegral : ContinuousOn
      (fun s => ∫ x, cutoff x ^ 2 *
          (2 * u s x * deriv (fun r => u r x) s +
            (1 / 2) * traceTimeDerivMetric (I := I) g s x * u s x ^ 2)
        ∂(riemannianMeasureFamily (I := I) (M := M) g s)) K := by
    apply integral_family_cont (I := I) (M := M) hK
    · intro x₀ i j
      exact (hg.continuousOn_chartGramMatrix x₀ i j).mono
        (Set.prod_mono (Set.subset_univ K) Set.Subset.rfl)
    · exact
        (((hcutoff.continuous.comp continuous_snd).pow 2).mul
          (((continuous_const.mul hu.continuous).mul htime).add
            ((continuous_const.mul
              (traceTimeDerivMetric_joint_continuous
                (I := I) (M := M) hg)).mul (hu.continuous.pow 2)))) |>.continuousOn
  refine hintegral.congr ?_
  intro s _
  exact (hasDerivAt_evolvingLocalizedL2Mass
    (I := I) (M := M) g cutoff u s hg hcutoff hu).deriv

theorem evolvingLocalizedVolumeDistortion_le
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) (t B : ℝ)
    (hg : MetricFamilyRegularAt (I := I) g)
    (hcutoff : Continuous cutoff) (hu : Continuous (u t))
    (htrace : ∀ x : M, traceTimeDerivMetric (I := I) g t x ≤ B) :
    evolvingLocalizedVolumeDistortion (I := I) (M := M) g cutoff u t ≤
      (1 / 2) * B * evolvingLocalizedL2Mass (I := I) (M := M) g cutoff u t := by
  let μ := riemannianMeasureFamily (I := I) (M := M) g t
  let : IsFiniteMeasure μ := by
    dsimp only [μ, riemannianMeasureFamily]
    exact Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) (g t)
  have htrace_cont : Continuous
      (fun x : M => traceTimeDerivMetric (I := I) g t x) :=
    traceTimeDerivMetric_continuous (I := I) (M := M) hg
  have hleft_int : Integrable (fun x : M => cutoff x ^ 2 *
      ((1 / 2) * traceTimeDerivMetric (I := I) g t x * u t x ^ 2)) μ :=
    ((hcutoff.pow 2).mul
      ((continuous_const.mul htrace_cont).mul (hu.pow 2)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hright_int : Integrable (fun x : M =>
      ((1 / 2) * B) * (cutoff x ^ 2 * u t x ^ 2)) μ :=
    (continuous_const.mul ((hcutoff.pow 2).mul (hu.pow 2)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, cutoff x ^ 2 *
      ((1 / 2) * traceTimeDerivMetric (I := I) g t x * u t x ^ 2) ∂μ) ≤
    (1 / 2) * B * ∫ x, cutoff x ^ 2 * u t x ^ 2 ∂μ
  rw [← integral_const_mul]
  apply integral_mono hleft_int hright_int
  intro x
  have ht := mul_le_mul_of_nonneg_right (htrace x) (sq_nonneg (u t x))
  have hh := mul_le_mul_of_nonneg_left ht (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hc := mul_le_mul_of_nonneg_left hh (sq_nonneg (cutoff x))
  nlinarith

theorem neg_evolvingLocalizedVolumeDistortion_le
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) (t B : ℝ)
    (hg : MetricFamilyRegularAt (I := I) g)
    (hcutoff : Continuous cutoff) (hu : Continuous (u t))
    (htrace : ∀ x : M, -traceTimeDerivMetric (I := I) g t x ≤ B) :
    -evolvingLocalizedVolumeDistortion
        (I := I) (M := M) g cutoff u t ≤
      (1 / 2) * B * evolvingLocalizedL2Mass
        (I := I) (M := M) g cutoff u t := by
  let μ := riemannianMeasureFamily (I := I) (M := M) g t
  let : IsFiniteMeasure μ := by
    dsimp only [μ, riemannianMeasureFamily]
    exact Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) (g t)
  have htrace_cont : Continuous
      (fun x : M => traceTimeDerivMetric (I := I) g t x) :=
    traceTimeDerivMetric_continuous (I := I) (M := M) hg
  have hleft_int : Integrable (fun x : M =>
      -(cutoff x ^ 2 *
        ((1 / 2) * traceTimeDerivMetric (I := I) g t x * u t x ^ 2))) μ :=
    ((hcutoff.pow 2).mul
      ((continuous_const.mul htrace_cont).mul (hu.pow 2))).neg
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hright_int : Integrable (fun x : M =>
      ((1 / 2) * B) * (cutoff x ^ 2 * u t x ^ 2)) μ :=
    (continuous_const.mul ((hcutoff.pow 2).mul (hu.pow 2)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change -(∫ x, cutoff x ^ 2 *
      ((1 / 2) * traceTimeDerivMetric (I := I) g t x * u t x ^ 2) ∂μ) ≤
    (1 / 2) * B * ∫ x, cutoff x ^ 2 * u t x ^ 2 ∂μ
  rw [← integral_neg, ← integral_const_mul]
  apply integral_mono hleft_int hright_int
  intro x
  have ht := mul_le_mul_of_nonneg_right (htrace x) (sq_nonneg (u t x))
  have hh := mul_le_mul_of_nonneg_left ht (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hc := mul_le_mul_of_nonneg_left hh (sq_nonneg (cutoff x))
  nlinarith

theorem deriv_evolvingLocalizedL2Mass_le_of_trace_le
    (g : ℝ → SmoothRiemannianMetric I M) (cutoff : M → ℝ)
    (u : ℝ → M → ℝ) (t B : ℝ)
    (hg : MetricFamilyRegularAt (I := I) g)
    (hcutoff : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ cutoff)
    (hu : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2))
    (htrace : ∀ x : M, traceTimeDerivMetric (I := I) g t x ≤ B) :
    deriv (evolvingLocalizedL2Mass (I := I) (M := M) g cutoff u) t ≤
      ∫ x, cutoff x ^ 2 *
          (2 * u t x * deriv (fun s => u s x) t +
            (1 / 2) * B * u t x ^ 2)
        ∂(riemannianMeasureFamily (I := I) (M := M) g t) := by
  rw [(hasDerivAt_evolvingLocalizedL2Mass
    (I := I) (M := M) g cutoff u t hg hcutoff hu).deriv]
  let μ := riemannianMeasureFamily (I := I) (M := M) g t
  let : IsFiniteMeasure μ := by
    dsimp only [μ, riemannianMeasureFamily]
    exact Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) (g t)
  have hu_t : Continuous (u t) :=
    (hu.comp (contMDiff_const.prodMk contMDiff_id)).continuous
  let F : C^∞⟮(modelWithCornersSelf ℝ ℝ).prod I, ℝ × M; ℝ⟯ :=
    ⟨fun p => u p.1 p.2, hu⟩
  have htime : Continuous (fun x : M => deriv (fun s => u s x) t) := by
    exact ((DifferentialGeometry.contMDiff_partial_deriv_fst I F).comp
      (contMDiff_const.prodMk contMDiff_id)).continuous
  have htrace_cont : Continuous
      (fun x : M => traceTimeDerivMetric (I := I) g t x) :=
    traceTimeDerivMetric_continuous (I := I) (M := M) hg
  have hleft_cont : Continuous (fun x : M => cutoff x ^ 2 *
      (2 * u t x * deriv (fun s => u s x) t +
        (1 / 2) * traceTimeDerivMetric (I := I) g t x * u t x ^ 2)) :=
    (hcutoff.continuous.pow 2).mul
      (((continuous_const.mul hu_t).mul htime).add
        ((continuous_const.mul htrace_cont).mul (hu_t.pow 2)))
  have hright_cont : Continuous (fun x : M => cutoff x ^ 2 *
      (2 * u t x * deriv (fun s => u s x) t +
        (1 / 2) * B * u t x ^ 2)) :=
    (hcutoff.continuous.pow 2).mul
      (((continuous_const.mul hu_t).mul htime).add
        ((continuous_const.mul continuous_const).mul (hu_t.pow 2)))
  have hleft_int : Integrable (fun x : M => cutoff x ^ 2 *
      (2 * u t x * deriv (fun s => u s x) t +
        (1 / 2) * traceTimeDerivMetric (I := I) g t x * u t x ^ 2)) μ :=
    hleft_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hright_int : Integrable (fun x : M => cutoff x ^ 2 *
      (2 * u t x * deriv (fun s => u s x) t +
        (1 / 2) * B * u t x ^ 2)) μ :=
    hright_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply integral_mono hleft_int hright_int
  intro x
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (cutoff x))
  have hmul := mul_le_mul_of_nonneg_right (htrace x) (sq_nonneg (u t x))
  nlinarith

end DifferentialGeometry.Analysis.Parabolic.Energy
