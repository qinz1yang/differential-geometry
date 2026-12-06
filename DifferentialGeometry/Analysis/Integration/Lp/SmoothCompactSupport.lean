module

public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Regular

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis

private theorem exists_contDiff_cutoff_of_isCompact_subset_open
    {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x ∈ K, χ x = 1) ∧ Set.range χ ⊆ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hδhalf : 0 < δ / 2 := by linarith
  have hδhalfδ : δ / 2 < δ := by linarith
  have hcth : Metric.cthickening (δ / 2) K ⊆ Metric.thickening δ K :=
    Metric.cthickening_subset_thickening' hδ hδhalfδ K
  obtain ⟨χ, hχ, hχrange, hχsupp, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (s := Metric.thickening δ K)
      (t := Metric.cthickening (δ / 2) K) Metric.isOpen_thickening
      Metric.isClosed_cthickening hcth
  have hχc : HasCompactSupport χ := by
    refine HasCompactSupport.intro' (K := Metric.cthickening δ K)
      (hK.cthickening (r := δ)) Metric.isClosed_cthickening ?_
    intro x hx
    exact image_eq_zero_of_notMem_tsupport fun hxt =>
      hx ((Metric.closure_thickening_subset_cthickening δ K)
        (by simpa only [tsupport, hχsupp] using hxt))
  refine ⟨χ, hχ, hχc, ?_, ?_, hχrange⟩
  · rw [tsupport, hχsupp]
    exact (Metric.closure_thickening_subset_cthickening δ K).trans hδU
  · intro x hx
    exact (hχone x).1
      (Metric.thickening_subset_cthickening (δ / 2) K
        (Metric.self_subset_thickening hδhalf K hx))

theorem exists_contDiff_hasCompactSupport_dist_lt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {U : Set ℝ}
    (hU : IsOpen U) (hμU : μ Uᶜ = 0) (f : Lp X 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℝ → X,
      ContDiff ℝ (⊤ : ℕ∞) q ∧ HasCompactSupport q ∧ tsupport q ⊆ U ∧
      ∃ d : Lp X 2 μ, d =ᵐ[μ] q ∧ dist d f < ε := by
  classical
  let η : ℝ := ε / 4
  have hη : 0 < η := by dsimp [η]; linarith
  have hηenn : 0 < ENNReal.ofReal η := ENNReal.ofReal_pos.2 hη
  obtain ⟨δ, hδ, hsmall⟩ :=
    (Lp.memLp f).eLpNorm_indicator_le (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hηenn
  obtain ⟨K, hKU, hK, hμK⟩ :=
    hU.measurableSet.exists_isCompact_lt_add (measure_ne_top μ U) hδ.ne'
  have hUKμ : μ (U \ K) < δ :=
    measure_sdiff_lt_of_lt_add hK.measurableSet.nullMeasurableSet hKU
      (measure_ne_top μ K) hμK
  have hUKmeas : MeasurableSet (U \ K) := hU.measurableSet.diff hK.measurableSet
  have hKsmall : eLpNorm ((U \ K).indicator f) 2 μ ≤ ENNReal.ofReal η :=
    hsmall (U \ K) hUKmeas.nullMeasurableSet hUKμ.le
  obtain ⟨χ, hχ, hχc, hχts, hχone, hχrange⟩ :=
    exists_contDiff_cutoff_of_isCompact_subset_open hK hU hKU
  have hKf_mem : MemLp (K.indicator f) 2 μ := (Lp.memLp f).indicator hK.measurableSet.nullMeasurableSet
  obtain ⟨g, hgc, hgs, hgdiff⟩ :=
    hKf_mem.exist_eLpNorm_sub_le (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hη
  let q : ℝ → X := fun x => χ x • g x
  have hq_cont : Continuous q := hχ.continuous.smul hgs.continuous
  have hq_c : HasCompactSupport q := hχc.smul_right
  have hq_mem : MemLp q 2 μ := hq_cont.memLp_of_hasCompactSupport hq_c
  let T1 : ℝ → X := fun x => χ x • g x - g x
  let T2 : ℝ → X := fun x => g x - K.indicator f x
  let T3 : ℝ → X := fun x => K.indicator f x - f x
  let T12 : ℝ → X := T1 + T2
  have hq_sub : (fun x => q x - f x) = T12 + T3 := by
    funext x
    simp only [q, T1, T2, T3, T12, Pi.add_apply]
    abel
  have hμUae : ∀ᵐ x ∂μ, x ∈ U := mem_ae_iff.mpr hμU
  have hT1_le : eLpNorm T1 2 μ ≤ eLpNorm ((U \ K).indicator g) 2 μ := by
    refine eLpNorm_mono_ae ?_ ?_
    · exact (hχ.continuous.aestronglyMeasurable.smul
        hgs.continuous.aestronglyMeasurable).sub hgs.continuous.aestronglyMeasurable
    · filter_upwards [hμUae] with x hx
      by_cases hxK : x ∈ K
      · change ‖χ x • g x - g x‖ ≤ ‖(U \ K).indicator g x‖
        rw [hχone x hxK]
        simp
      · have hxUK : x ∈ U \ K := ⟨hx, hxK⟩
        rw [Set.indicator_of_mem hxUK]
        have hχx := hχrange (Set.mem_range_self x)
        have hχ_abs : ‖χ x - 1‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hχx.1, hχx.2]
        calc
          ‖T1 x‖ = ‖(χ x - 1) • g x‖ := by
            simp only [T1, sub_smul, one_smul]
          _ = ‖χ x - 1‖ * ‖g x‖ := norm_smul _ _
          _ ≤ 1 * ‖g x‖ := mul_le_mul_of_nonneg_right hχ_abs (norm_nonneg _)
          _ = ‖g x‖ := one_mul _
  have hinc : (U \ K).indicator g =
      (U \ K).indicator (fun x => g x - K.indicator f x) := by
    funext x
    by_cases hx : x ∈ U \ K
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hxK : x ∉ K := hx.2
      rw [Set.indicator_of_notMem hxK, sub_zero]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hT1_bound : eLpNorm T1 2 μ ≤ ENNReal.ofReal η := by
    refine hT1_le.trans ?_
    rw [hinc]
    refine (eLpNorm_indicator_le (fun x => g x - K.indicator f x) hUKmeas.nullMeasurableSet).trans ?_
    exact (eLpNorm_sub_comm g (K.indicator f) 2 μ).le.trans hgdiff
  have hT2_bound : eLpNorm T2 2 μ ≤ ENNReal.ofReal η := by
    exact (eLpNorm_sub_comm (K.indicator f) g 2 μ).symm.le.trans hgdiff
  have hT3_norm : ∀ᵐ x ∂μ, ‖T3 x‖ = ‖((U \ K).indicator f) x‖ := by
    filter_upwards [hμUae] with x hx
    by_cases hxK : x ∈ K
    · have hxUK : x ∉ U \ K := by
        rw [Set.mem_sdiff]
        exact fun h => h.2 hxK
      simp only [T3]
      rw [Set.indicator_of_mem hxK, Set.indicator_of_notMem hxUK]
      simp
    · have hxUK : x ∈ U \ K := ⟨hx, hxK⟩
      simp only [T3]
      rw [Set.indicator_of_notMem hxK, Set.indicator_of_mem hxUK]
      simp
  have hT3_bound : eLpNorm T3 2 μ ≤ ENNReal.ofReal η := by
    rw [eLpNorm_congr_norm_ae (f := T3) (g := (U \ K).indicator (↑↑f))
      (hKf_mem.aestronglyMeasurable.sub (Lp.memLp f).aestronglyMeasurable)
      ((Lp.memLp f).aestronglyMeasurable.indicator hUKmeas) hT3_norm]
    exact hKsmall
  have htriangle : eLpNorm (fun x => q x - f x) 2 μ ≤ ENNReal.ofReal (3 * η) := by
    rw [hq_sub]
    have htri1 : eLpNorm (T12 + T3) 2 μ ≤ eLpNorm T12 2 μ + eLpNorm T3 2 μ :=
      eLpNorm_add_le (μ := μ) (p := (2 : ℝ≥0∞))
        (f := T12) (g := T3) (by norm_num)
    have htri2 : eLpNorm T12 2 μ ≤ eLpNorm T1 2 μ + eLpNorm T2 2 μ := by
      exact eLpNorm_add_le (μ := μ) (p := (2 : ℝ≥0∞))
        (f := T1) (g := T2) (by norm_num)
    calc
      eLpNorm (T12 + T3) 2 μ
          ≤ eLpNorm T12 2 μ + eLpNorm T3 2 μ := htri1
      _ ≤ (eLpNorm T1 2 μ + eLpNorm T2 2 μ) + eLpNorm T3 2 μ :=
            add_le_add htri2 le_rfl
      _ ≤ (ENNReal.ofReal η + ENNReal.ofReal η) + ENNReal.ofReal η :=
            add_le_add (add_le_add hT1_bound hT2_bound) hT3_bound
      _ = ENNReal.ofReal (3 * η) := by
            rw [← ENNReal.ofReal_add hη.le hη.le]
            rw [← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ η + η) hη.le]
            congr 1
            ring
  have hq_ts : tsupport q ⊆ U := by
    exact (tsupport_smul_subset_left (f := χ) (g := g)).trans hχts
  refine ⟨q, hχ.smul hgs, hq_c, hq_ts,
    hq_mem.toLp q, hq_mem.coeFn_toLp, ?_⟩
  rw [Lp.dist_def]
  change (eLpNorm (fun x => hq_mem.toLp q x - f x) 2 μ).toReal < ε
  have hdist : eLpNorm (fun x => hq_mem.toLp q x - f x) 2 μ =
      eLpNorm (fun x => q x - f x) 2 μ := by
    apply eLpNorm_congr_ae
    filter_upwards [hq_mem.coeFn_toLp] with x hx
    rw [hx]
  rw [hdist]
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htriangle
  rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 3 * η)] at htoReal
  have hthree : 3 * η < ε := by dsimp [η]; linarith
  linarith

end DifferentialGeometry.Analysis
