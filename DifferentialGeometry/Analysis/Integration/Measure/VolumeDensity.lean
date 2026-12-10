module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Integration.Measure



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [SigmaCompactSpace M] in
lemma chartDensity_div_eq
    (q h : SmoothRiemannianMetric I M) (x₀ x₁ : M) {x : M}
    (hx₀ : x ∈ (chartAt H x₀).source) (hx₁ : x ∈ (chartAt H x₁).source) :
    Chart.chartDensity h x₀ x / Chart.chartDensity q x₀ x =
      Chart.chartDensity h x₁ x / Chart.chartDensity q x₁ x := by
  have hh := Riemannian.chartDensity_pullback_eq_abs_det_jacobian (I := I) h x₀ x₁
    (show x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet from hx₀)
    (show x ∈ (trivializationAt E (TangentSpace I) x₁).baseSet from hx₁)
  have hq := Riemannian.chartDensity_pullback_eq_abs_det_jacobian (I := I) q x₀ x₁
    (show x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet from hx₀)
    (show x ∈ (trivializationAt E (TangentSpace I) x₁).baseSet from hx₁)
  have hJ : |(tangentCoordChange I x₁ x₀ x : E →L[ℝ] E).det| ≠ 0 := by
    intro hzero
    have hhpos : 0 < Chart.chartDensity h x₁ x := Chart.chartDensity_pos (I := I) h x₁ hx₁
    rw [hh, hzero, zero_mul] at hhpos
    exact lt_irrefl 0 hhpos
  rw [hh, hq]
  field_simp

def riemannianVolumeDensity
    (q h : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  ∑ᶠ α : M, (Riemannian.chartAtlasPOU I M α : M → ℝ) x •
    (Chart.chartDensity h α x / Chart.chartDensity q α x)

lemma riemannianVolumeDensity_apply_of_mem_chart_source
    (q h : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    riemannianVolumeDensity q h x =
      Chart.chartDensity h α x / Chart.chartDensity q α x := by
  unfold riemannianVolumeDensity
  calc
    ∑ᶠ β : M, (Riemannian.chartAtlasPOU I M β : M → ℝ) x •
        (Chart.chartDensity h β x / Chart.chartDensity q β x) =
      ∑ᶠ β : M, (Riemannian.chartAtlasPOU I M β : M → ℝ) x •
        (Chart.chartDensity h α x / Chart.chartDensity q α x) := by
          refine finsum_congr fun β => ?_
          by_cases hβ : (Riemannian.chartAtlasPOU I M β : M → ℝ) x = 0
          · simp [hβ]
          · have hxβ : x ∈ (chartAt H β).source :=
              (Riemannian.chartAtlasPOU_isSubordinate I M) β (subset_tsupport _ hβ)
            rw [chartDensity_div_eq (I := I) q h α β hx hxβ]
    _ = (∑ᶠ β : M, (Riemannian.chartAtlasPOU I M β : M → ℝ) x) •
        (Chart.chartDensity h α x / Chart.chartDensity q α x) := by
          rw [finsum_smul]
    _ = Chart.chartDensity h α x / Chart.chartDensity q α x := by
          rw [(Riemannian.chartAtlasPOU I M).sum_eq_one (mem_univ x), one_smul]

theorem riemannianVolumeDensity_contMDiff
    (q h : SmoothRiemannianMetric I M) :
    ContMDiff I 𝓘(ℝ) ∞ (riemannianVolumeDensity q h) := by
  apply (Riemannian.chartAtlasPOU_isSubordinate I M).contMDiff_finsum_smul
  · exact fun α => (chartAt H α).open_source
  · intro α
    exact (Chart.chartDensity_contMDiffOn (I := I) h α).div₀
      (Chart.chartDensity_contMDiffOn (I := I) q α)
      (fun x hx => ne_of_gt (Chart.chartDensity_pos (I := I) q α hx))

def riemannianVolumeDensitySmoothMap
    (q h : SmoothRiemannianMetric I M) : C^∞⟮I, M; ℝ⟯ :=
  ⟨riemannianVolumeDensity q h, riemannianVolumeDensity_contMDiff q h⟩

theorem riemannianVolumeDensity_pos
    (q h : SmoothRiemannianMetric I M) (x : M) :
    0 < riemannianVolumeDensity q h x := by
  rw [riemannianVolumeDensity_apply_of_mem_chart_source
    (I := I) q h x (mem_chart_source H x)]
  exact div_pos (Chart.chartDensity_pos (I := I) h x (mem_chart_source H x))
    (Chart.chartDensity_pos (I := I) q x (mem_chart_source H x))

@[simp]
theorem riemannianVolumeDensity_self
    (q : SmoothRiemannianMetric I M) (x : M) :
    riemannianVolumeDensity q q x = 1 := by
  rw [riemannianVolumeDensity_apply_of_mem_chart_source
    (I := I) q q x (mem_chart_source H x)]
  exact div_self (ne_of_gt (Chart.chartDensity_pos (I := I) q x (mem_chart_source H x)))

theorem riemannianVolumeDensity_mul
    (q h k : SmoothRiemannianMetric I M) (x : M) :
    riemannianVolumeDensity q h x * riemannianVolumeDensity h k x =
      riemannianVolumeDensity q k x := by
  rw [riemannianVolumeDensity_apply_of_mem_chart_source
      (I := I) q h x (mem_chart_source H x),
    riemannianVolumeDensity_apply_of_mem_chart_source
      (I := I) h k x (mem_chart_source H x),
    riemannianVolumeDensity_apply_of_mem_chart_source
      (I := I) q k x (mem_chart_source H x)]
  have hq : Chart.chartDensity q x x ≠ 0 :=
    ne_of_gt (Chart.chartDensity_pos (I := I) q x (mem_chart_source H x))
  have hh : Chart.chartDensity h x x ≠ 0 :=
    ne_of_gt (Chart.chartDensity_pos (I := I) h x (mem_chart_source H x))
  field_simp

@[simp]
theorem riemannianVolumeDensity_mul_swap
    (q h : SmoothRiemannianMetric I M) (x : M) :
    riemannianVolumeDensity q h x * riemannianVolumeDensity h q x = 1 := by
  rw [riemannianVolumeDensity_mul, riemannianVolumeDensity_self]

private lemma chartLocalMeasure_lintegral_eq_withDensity
    (q h : SmoothRiemannianMetric I M) (α : M)
    {F : M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(Chart.chartLocalMeasure (I := I) h α) =
      ∫⁻ x, ENNReal.ofReal (riemannianVolumeDensity q h x) * F x
        ∂(Chart.chartLocalMeasure (I := I) q α) := by
  rw [Riemannian.chartLocalMeasure_lintegral (I := I) h α hF]
  have hprod : Measurable
      (fun x => ENNReal.ofReal (riemannianVolumeDensity q h x) * F x) :=
    (ENNReal.measurable_ofReal.comp
      (riemannianVolumeDensity_contMDiff (I := I) q h).continuous.measurable).mul hF
  conv_rhs =>
    rw [Riemannian.chartLocalMeasure_lintegral (I := I) q α hprod]
  apply MeasureTheory.lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := Chart.modelHaar (E := E))
    (s := (extChartAt I α).target)
    (Riemannian.measurableSet_extChartAt_target (I := I) α)] with y hy
  have hx : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    rw [← DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact (extChartAt I α).map_target hy
  have hqpos : 0 < Chart.chartDensity q α ((extChartAt I α).symm y) :=
    Chart.chartDensity_pos (I := I) q α hx
  have hqtop : ENNReal.ofReal (Chart.chartDensity q α ((extChartAt I α).symm y)) ≠
      (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hqzero : ENNReal.ofReal (Chart.chartDensity q α ((extChartAt I α).symm y)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hqpos
  rw [riemannianVolumeDensity_apply_of_mem_chart_source (I := I) q h α hx]
  rw [ENNReal.ofReal_div_of_pos hqpos]
  rw [← mul_assoc]
  rw [mul_comm (ENNReal.ofReal (Chart.chartDensity q α ((extChartAt I α).symm y)))
    (ENNReal.ofReal (Chart.chartDensity h α ((extChartAt I α).symm y)) /
      ENNReal.ofReal (Chart.chartDensity q α ((extChartAt I α).symm y)))]
  rw [ENNReal.div_mul_cancel hqzero hqtop]

theorem chartLocalMeasure_eq_withDensity
    (q h : SmoothRiemannianMetric I M) (α : M) :
    Chart.chartLocalMeasure (I := I) h α =
      (Chart.chartLocalMeasure (I := I) q α).withDensity
        (fun x => ENNReal.ofReal (riemannianVolumeDensity q h x)) := by
  apply Measure.ext_of_lintegral
  intro F hF
  conv_rhs =>
    rw [lintegral_withDensity_eq_lintegral_mul
      (μ := Chart.chartLocalMeasure (I := I) q α)
      (f := fun x => ENNReal.ofReal (riemannianVolumeDensity q h x))
      (ENNReal.measurable_ofReal.comp
        (riemannianVolumeDensity_contMDiff (I := I) q h).continuous.measurable)
      (g := F) hF]
  exact chartLocalMeasure_lintegral_eq_withDensity (I := I) q h α hF

theorem riemannianVolumeMeasure_eq_withDensity
    (q h : SmoothRiemannianMetric I M) :
    Riemannian.riemannianVolumeMeasure (I := I) (M := M) h =
      (Riemannian.riemannianVolumeMeasure (I := I) (M := M) q).withDensity
        (fun x => ENNReal.ofReal (riemannianVolumeDensity q h x)) := by
  have hd : Measurable (fun x => ENNReal.ofReal (riemannianVolumeDensity q h x)) :=
    ENNReal.measurable_ofReal.comp
      (riemannianVolumeDensity_contMDiff (I := I) q h).continuous.measurable
  rw [Riemannian.riemannianVolumeMeasure_def, Riemannian.riemannianVolumeMeasure_def,
    Riemannian.riemannianMeasure_def, Riemannian.riemannianMeasure_def, withDensity_sum]
  congr 1
  funext α
  have hρ : Measurable (fun x : M => ENNReal.ofReal ((Riemannian.chartAtlasPOU I M) α x)) :=
    Riemannian.measurable_ofReal_pou_weight (Riemannian.chartAtlasPOU I M) α
  rw [chartLocalMeasure_eq_withDensity (I := I) q h α]
  rw [← withDensity_mul _ hd hρ, ← withDensity_mul _ hρ hd]
  congr 1
  funext x
  change ENNReal.ofReal (riemannianVolumeDensity q h x) *
      ENNReal.ofReal ((Riemannian.chartAtlasPOU I M) α x) =
    ENNReal.ofReal ((Riemannian.chartAtlasPOU I M) α x) *
      ENNReal.ofReal (riemannianVolumeDensity q h x)
  exact mul_comm _ _

theorem integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q h : SmoothRiemannianMetric I M) (f : M → F) :
    (∫ x, f x ∂(Riemannian.riemannianVolumeMeasure (I := I) (M := M) h)) =
      ∫ x, riemannianVolumeDensity q h x • f x
        ∂(Riemannian.riemannianVolumeMeasure (I := I) (M := M) q) := by
  rw [riemannianVolumeMeasure_eq_withDensity (I := I) q h]
  have hρ : AEMeasurable
      (fun x : M => ENNReal.ofReal (riemannianVolumeDensity q h x))
      (Riemannian.riemannianVolumeMeasure (I := I) (M := M) q) :=
    (ENNReal.measurable_ofReal.comp
      (riemannianVolumeDensity_contMDiff (I := I) q h).continuous.measurable).aemeasurable
  have hρtop : ∀ᵐ x ∂(Riemannian.riemannianVolumeMeasure (I := I) (M := M) q),
      ENNReal.ofReal (riemannianVolumeDensity q h x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => by simp
  rw [integral_withDensity_eq_integral_toReal_smul₀ hρ hρtop]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal
    (le_of_lt (riemannianVolumeDensity_pos (I := I) q h x))]

theorem riemannianVolumeDensity_le_of_inner_le
    (g h : SmoothRiemannianMetric I M) {Q : ℝ} (hQ : 0 < Q) (x : M)
    (hcomp : ∀ v : TangentSpace I x, h.inner x v v ≤ Q * g.inner x v v) :
    riemannianVolumeDensity g h x ≤ Real.sqrt (Q ^ Module.finrank ℝ E) := by
  rw [riemannianVolumeDensity_apply_of_mem_chart_source g h x (mem_chart_source H x)]
  apply (div_le_iff₀ (Chart.chartDensity_pos g x (mem_chart_source H x))).2
  exact Riemannian.chartDensity_le g h hQ x (mem_baseSet_trivializationAt E (TangentSpace I) x) hcomp



end DifferentialGeometry.Analysis.Integration.Measure

namespace DifferentialGeometry.Analysis.Integration.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

lemma riemannianVolumeDensity_mul_eq_inv_chartDensity
    (q h : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) {r : ℝ}
    (hr : Chart.chartDensity q α x * r = 1) :
    riemannianVolumeDensity h q x * r = (Chart.chartDensity h α x)⁻¹ := by
  have hmul : Chart.chartDensity h α x * riemannianVolumeDensity h q x = Chart.chartDensity q α x := by
    rw [riemannianVolumeDensity_apply_of_mem_chart_source h q α hx]
    exact mul_div_cancel₀ _ (ne_of_gt (Chart.chartDensity_pos h α hx))
  apply (mul_left_cancel₀ (ne_of_gt (Chart.chartDensity_pos h α hx)))
  rw [← mul_assoc, hmul, hr, mul_inv_cancel₀ (ne_of_gt (Chart.chartDensity_pos h α hx))]

end DifferentialGeometry.Analysis.Integration.Measure
