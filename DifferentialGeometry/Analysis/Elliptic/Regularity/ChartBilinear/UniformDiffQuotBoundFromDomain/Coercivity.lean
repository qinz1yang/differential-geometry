module

public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.SubstitutionIdentity.ChartBilinearVariationalIdentity
public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.SubstitutionIdentity.SubstitutionNonSmooth
public import DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.CrossTermBoundsNonSmooth.CrossBoundsNonSmooth
public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.TranslatedCutoffDiffQuot
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import DifferentialGeometry.Analysis.Integration.Convolution.Estimates
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK

@[expose] public section
section CutoffSource

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartBilinearH1Compl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeSmoothApprox
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischarge
open DifferentialGeometry.Analysis.Sobolev.SubstitutionNonSmoothChartBilinear
open DifferentialGeometry.Analysis.Sobolev.NirenbergSubstitutionNonSmooth
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
theorem exists_cutoff_eq_one_on_cthickening_tsupport
    [I.Boundaryless]
    {α : M} {η : EuclN → ℝ} (hη_support : HasCompactSupport η)
    (h_cthick_1_in_chart : Metric.cthickening 1 (tsupport η) ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    ∃ χ : EuclN → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      HasCompactSupport χ ∧
      (∀ x : EuclN, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ Metric.cthickening 1 (tsupport η), χ x = 1) ∧
      tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α := by
  classical
  have hη_tsupp_compact : IsCompact (tsupport η) := hη_support
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_cthick_1_compact : IsCompact (Metric.cthickening 1 (tsupport η)) :=
    hη_tsupp_compact.cthickening
  obtain ⟨δ, hδ_pos, hδ_in_chart⟩ :=
    h_cthick_1_compact.exists_cthickening_subset_open h_chart_open
      h_cthick_1_in_chart
  obtain ⟨χ, hχ_smooth, hχ_cs, hχ_one_nhds, hχ_tsupp, hχ_range⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact
      h_cthick_1_compact
      (Metric.isOpen_thickening (δ := δ)
        (E := Metric.cthickening 1 (tsupport η)))
      (Metric.self_subset_thickening hδ_pos _)
  have hχ_one : ∀ x ∈ Metric.cthickening 1 (tsupport η), χ x = 1 := fun _ hx =>
    hχ_one_nhds.self_of_nhdsSet hx
  have hχ_tsupp_in_chart : tsupport χ ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    intro x hx
    have h1 : x ∈ Metric.thickening δ (Metric.cthickening 1 (tsupport η)) :=
      hχ_tsupp hx
    have h2 : x ∈ Metric.cthickening δ (Metric.cthickening 1 (tsupport η)) :=
      Metric.thickening_subset_cthickening δ _ h1
    exact hδ_in_chart h2
  have hχ_nn : ∀ x : EuclN, 0 ≤ χ x ∧ χ x ≤ 1 := by
    intro x
    have hx_range : χ x ∈ Set.range χ := Set.mem_range_self x
    have hx_mem := hχ_range hx_range
    exact ⟨hx_mem.1, hx_mem.2⟩
  exact ⟨χ, hχ_smooth, hχ_cs, hχ_nn, hχ_one, hχ_tsupp_in_chart⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoff_mul_fChart_memLp_two
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp (fun x => χ x * D.fChart x) 2 (volume : Measure EuclN) := by
  classical
  have hχ_cont : Continuous χ := hχ_smooth.continuous
  obtain ⟨M_χ, hM_χ_nn, hM_χ_bd⟩ : ∃ M_χ : ℝ, 0 ≤ M_χ ∧ ∀ x, |χ x| ≤ M_χ := by
    by_cases hSupport_empty : (tsupport χ).Nonempty
    · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
        hχ_cs.exists_isMaxOn hSupport_empty hχ_cont.abs.continuousOn
      refine ⟨|χ xMax|, abs_nonneg _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport χ
      · exact hxMax_max hx
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hχx, abs_zero]
        exact abs_nonneg _
    · refine ⟨0, le_refl _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport χ
      · exact absurd ⟨x, hx⟩ hSupport_empty
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hχx, abs_zero]
  have h_support_compact : IsCompact (tsupport χ) := hχ_cs
  have h_support_meas : MeasurableSet (tsupport χ) :=
    (isClosed_tsupport χ).measurableSet
  have hf_l2_support : MemLp D.fChart 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
      D.f_chart_memLp_weighted h_support_compact h_support_meas hχ_support_in
  have h_prod_l2_support : MemLp (fun x => χ x * D.fChart x) 2
      ((volume : Measure EuclN).restrict (tsupport χ)) := by
    refine MemLp.of_le_mul (c := |M_χ|) hf_l2_support ?_ ?_
    · exact hχ_cont.aestronglyMeasurable.restrict.mul hf_l2_support.aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg hM_χ_nn]
      exact mul_le_mul_of_nonneg_right (hM_χ_bd x) (abs_nonneg _)
  have h_indicator_eq : (tsupport χ).indicator (fun x => χ x * D.fChart x) =
      (fun x => χ x * D.fChart x) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hχx, zero_mul]
  have h_indicator_lp :
      MemLp ((tsupport χ).indicator (fun x => χ x * D.fChart x)) 2
        (volume : Measure EuclN) :=
    (MeasureTheory.memLp_indicator_iff_restrict h_support_meas.nullMeasurableSet).mpr h_prod_l2_support
  rw [h_indicator_eq] at h_indicator_lp
  exact h_indicator_lp

end ChartBilinearH1Compl

end Laplacian
end Analysis
end DifferentialGeometry
end
end CutoffSource

section LowerOrderBoundsSource

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartBilinearH1Compl

open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "EuclN" => EuclideanSpace ℝ (Fin d)

theorem eLpNorm_mul_le_of_bound
    {μ : Measure EuclN} {c u : EuclN → ℝ} {D : ℝ}
    (hb : ∀ᵐ x ∂μ, u x ≠ 0 → ‖c x‖ ≤ D)
    (hcu : AEStronglyMeasurable (fun x => c x * u x) μ) :
    eLpNorm (fun x => c x * u x) 2 μ ≤
      ENNReal.ofReal D * eLpNorm u 2 μ := by
  classical
  have hpt : ∀ᵐ x ∂μ, ‖c x * u x‖ ≤ D * ‖u x‖ := by
    filter_upwards [hb] with x hx
    rw [norm_mul]
    by_cases hu : u x = 0
    · rw [hu, norm_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hx hu) (norm_nonneg _)
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hcu hpt 2

theorem exists_eLpNorm_lowerOrder_le_wkpNorm_one
    {Ω K : Set EuclN} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (c0 : EuclN → ℝ) (c1 : Fin d → EuclN → ℝ)
    (hc0 : ContinuousOn c0 Ω) (hc1 : ∀ i, ContinuousOn (c1 i) Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, MemWkp (d := d) 1 2 u Ω →
      eLpNorm (fun x => c0 x * u x +
        ∑ i : Fin d, c1 i x * chosenWeakPartialOrZero (d := d) 2 i u Ω x) 2
        (volume.restrict K) ≤
      ENNReal.ofReal C * iteratedWeakSobolevNorm (d := d) 1 2 u Ω := by
  classical
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (hc0.mono hKΩ)
  choose Ci hCi using fun i : Fin d =>
    hK.exists_bound_of_continuousOn ((hc1 i).mono hKΩ)
  let C1 : ℝ := ∑ i : Fin d, max (Ci i) 0
  have hC1_nn : 0 ≤ C1 :=
    Finset.sum_nonneg (fun i _ => le_max_right (Ci i) 0)
  have hCi_le : ∀ i : Fin d, max (Ci i) 0 ≤ C1 := by
    intro i
    exact Finset.single_le_sum
      (f := fun i : Fin d => max (Ci i) 0)
      (fun j _ => le_max_right (Ci j) 0) (Finset.mem_univ i)
  let D : ℝ := max (max C0 0) C1
  have hD_nn : 0 ≤ D := le_trans (le_max_right C0 0) (le_max_left _ _)
  have hD0 : ∀ x ∈ K, ‖c0 x‖ ≤ D := by
    intro x hx
    exact (hC0 x hx).trans ((le_max_left C0 0).trans (le_max_left _ _))
  have hD1 : ∀ i : Fin d, ∀ x ∈ K, ‖c1 i x‖ ≤ D := by
    intro i x hx
    exact (hCi i x hx).trans ((le_max_left (Ci i) 0).trans ((hCi_le i).trans (le_max_right _ _)))
  refine ⟨D, hD_nn, ?_⟩
  intro u hu
  have hu_mem : DeGiorgi.MemW1p (d := d) 2 u Ω := (MemWkp.one_iff_memW1p).mp hu
  have hu_lp : MemLp u 2 ((volume : Measure EuclN).restrict Ω) := hu.memLp
  let p : Fin d → EuclN → ℝ :=
    fun i => chosenWeakPartialOrZero (d := d) 2 i u Ω
  have hp_lp : ∀ i : Fin d, MemLp (p i) 2 ((volume : Measure EuclN).restrict Ω) :=
    fun i => chosenWeakPartialOrZero_memLp_of_mem (d := d) hu_mem i
  have hK_meas : MeasurableSet K := hK.measurableSet
  have hmono : (volume : Measure EuclN).restrict K ≤
      (volume : Measure EuclN).restrict Ω :=
    Measure.restrict_mono hKΩ le_rfl
  have hmul : ∀ (c w : EuclN → ℝ), ContinuousOn c K →
      (∀ x ∈ K, ‖c x‖ ≤ D) → MemLp w 2 ((volume : Measure EuclN).restrict Ω) →
      eLpNorm (fun x => c x * w x) 2 ((volume : Measure EuclN).restrict K) ≤
        ENNReal.ofReal D * eLpNorm w 2 ((volume : Measure EuclN).restrict Ω) := by
    intro c w hc hcb hw
    have hwK : AEStronglyMeasurable w ((volume : Measure EuclN).restrict K) :=
      hw.aestronglyMeasurable.mono_measure hmono
    have hcu : AEStronglyMeasurable (fun x => c x * w x)
        ((volume : Measure EuclN).restrict K) :=
      (hc.aestronglyMeasurable hK_meas).mul hwK
    have hb : ∀ᵐ x ∂((volume : Measure EuclN).restrict K), w x ≠ 0 → ‖c x‖ ≤ D := by
      rw [ae_restrict_iff' hK_meas]
      exact Filter.Eventually.of_forall (fun x hx _ => hcb x hx)
    calc
      eLpNorm (fun x => c x * w x) 2 ((volume : Measure EuclN).restrict K)
          ≤ ENNReal.ofReal D * eLpNorm w 2 ((volume : Measure EuclN).restrict K) :=
        eLpNorm_mul_le_of_bound hb hcu
      _ ≤ ENNReal.ofReal D * eLpNorm w 2 ((volume : Measure EuclN).restrict Ω) :=
        mul_le_mul_of_nonneg_left
          (eLpNorm_mono_measure w hmono) (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal D)
  have hterm0 : eLpNorm (fun x => c0 x * u x) 2
      ((volume : Measure EuclN).restrict K) ≤
      ENNReal.ofReal D * eLpNorm u 2 ((volume : Measure EuclN).restrict Ω) :=
    hmul c0 u (hc0.mono hKΩ) hD0 hu_lp
  have htermi : ∀ i : Fin d, eLpNorm (fun x => c1 i x * p i x) 2
      ((volume : Measure EuclN).restrict K) ≤
      ENNReal.ofReal D * eLpNorm (p i) 2 ((volume : Measure EuclN).restrict Ω) :=
    fun i => hmul (c1 i) (p i) ((hc1 i).mono hKΩ) (hD1 i) (hp_lp i)
  have hadd : eLpNorm
      (fun x => c0 x * u x + ∑ i : Fin d, c1 i x * p i x) 2
      ((volume : Measure EuclN).restrict K) ≤
      eLpNorm (fun x => c0 x * u x) 2 ((volume : Measure EuclN).restrict K) +
      eLpNorm (fun x => ∑ i : Fin d, c1 i x * p i x) 2
        ((volume : Measure EuclN).restrict K) := by
    have hfun : (fun x => c0 x * u x + ∑ i : Fin d, c1 i x * p i x) =
        (fun x => c0 x * u x) + (fun x => ∑ i : Fin d, c1 i x * p i x) := by
      funext x
      rfl
    rw [hfun]
    exact eLpNorm_add_le (p := (2 : ℝ≥0∞)) (by norm_num)
  have hsum : eLpNorm (fun x => ∑ i : Fin d, c1 i x * p i x) 2
      ((volume : Measure EuclN).restrict K) ≤
      ∑ i : Fin d, eLpNorm (fun x => c1 i x * p i x) 2
        ((volume : Measure EuclN).restrict K) := by
    have h := eLpNorm_sum_le (p := (2 : ℝ≥0∞))
      (μ := (volume : Measure EuclN).restrict K)
      (s := (Finset.univ : Finset (Fin d)))
      (f := fun i : Fin d => fun x => c1 i x * p i x) (by norm_num)
    have h' : (fun x => ∑ i : Fin d, c1 i x * p i x) =
        ∑ i : Fin d, fun x => c1 i x * p i x := by
      funext x
      rw [Finset.sum_apply]
    rw [h']
    exact h
  calc
    eLpNorm (fun x => c0 x * u x + ∑ i : Fin d, c1 i x * p i x) 2
        ((volume : Measure EuclN).restrict K)
        ≤ eLpNorm (fun x => c0 x * u x) 2 ((volume : Measure EuclN).restrict K) +
          eLpNorm (fun x => ∑ i : Fin d, c1 i x * p i x) 2
            ((volume : Measure EuclN).restrict K) := hadd
    _ ≤ eLpNorm (fun x => c0 x * u x) 2 ((volume : Measure EuclN).restrict K) +
          ∑ i : Fin d, eLpNorm (fun x => c1 i x * p i x) 2
            ((volume : Measure EuclN).restrict K) := add_le_add le_rfl hsum
    _ ≤ ENNReal.ofReal D * eLpNorm u 2 ((volume : Measure EuclN).restrict Ω) +
          ∑ i : Fin d,
            ENNReal.ofReal D * eLpNorm (p i) 2 ((volume : Measure EuclN).restrict Ω) :=
      add_le_add hterm0 (Finset.sum_le_sum (fun i _ => htermi i))
    _ = ENNReal.ofReal D *
          (eLpNorm u 2 ((volume : Measure EuclN).restrict Ω) +
            ∑ i : Fin d, eLpNorm (p i) 2 ((volume : Measure EuclN).restrict Ω)) := by
      rw [mul_add, Finset.mul_sum]
    _ = ENNReal.ofReal D * iteratedWeakSobolevNorm (d := d) 1 2 u Ω := by
      rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) 0 2 Ω u]
      simp only [p, wkpNorm_zero]

end ChartBilinearH1Compl
end Laplacian
end Analysis
end DifferentialGeometry

end
end LowerOrderBoundsSource

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartBilinearH1Compl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeSmoothApprox
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischarge
open DifferentialGeometry.Analysis.Sobolev.SubstitutionNonSmoothChartBilinear
open DifferentialGeometry.Analysis.Sobolev.NirenbergSubstitutionNonSmooth
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private theorem energy_error_triangle_le (a₁ a₂ a₃ af ac : ℝ) :
    ac - a₁ - a₂ - a₃ - af ≤ |a₁| + |a₂| + |a₃| + |af| + |ac| := by
  have h1 := le_abs_self (-a₁)
  have h2 := le_abs_self (-a₂)
  have h3 := le_abs_self (-a₃)
  have hf := le_abs_self (-af)
  have hc := le_abs_self ac
  simp only [abs_neg] at h1 h2 h3 hf
  linarith only [h1, h2, h3, hf, hc]

private theorem shift_mem_cthickening_tsupport {d : ℕ}
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin d) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ tsupport η) :
    x + h • EuclideanSpace.single k 1 ∈ Metric.cthickening |h| (tsupport η) := by
  refine Metric.mem_cthickening_of_dist_le _ _ |h| (tsupport η) hx ?_
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
  have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 :=
    by simp
  rw [hsing, mul_one, Real.norm_eq_abs]

private theorem diffQuot_eq_on_tsupport_of_eq_on_cthickening {d : ℕ}
    (η f g : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin d) (h : ℝ)
    (hfg : ∀ x ∈ Metric.cthickening |h| (tsupport η), f x = g x)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ tsupport η) :
    DifferentialGeometry.Analysis.Sobolev.diffQuot k h f x =
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h g x := by
  change (if h = 0 then 0 else (f (x + h • EuclideanSpace.single k 1) - f x) / h) =
    (if h = 0 then 0 else (g (x + h • EuclideanSpace.single k 1) - g x) / h)
  rw [hfg _ (shift_mem_cthickening_tsupport η k h x hx),
    hfg x (Metric.self_subset_cthickening _ hx)]

theorem weighted_diffQuot_weakPartial_energy_le
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (B : SmoothEllipticBilinearForm
      (Module.finrank ℝ E) (Set.univ : Set EuclN))
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_support : HasCompactSupport η)
    {Ω' : Set EuclN}
    (hΩ'_chart : closure Ω' ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hη_in_Ω' : tsupport η ⊆ Ω')
    {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (h_B_a_match : ∀ y ∈ Metric.cthickening R₀ (tsupport η),
      ∀ i j : Fin (Module.finrank ℝ E),
        B.a y i j = weightedInvGramOnEuclid (I := I) g α i j y)
    (h_B_c_match : ∀ y ∈ Metric.cthickening R₀ (tsupport η),
      B.c y = densityOnEuclid (I := I) g α y) :
    ∀ (k : Fin (Module.finrank ℝ E)),
    ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial l) x ^ 2
        ∂(volume : Measure EuclN) ≤
        |∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate
                (d := Module.finrank ℝ E) k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart x
            ∂(volume : Measure EuclN)| +
        |∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h
                (fun y : EuclN => B.a y i j) x * (η x)^2 *
              ((D.weakPartial i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial j) x
            ∂(volume : Measure EuclN)| +
        |∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((D.weakPartial i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart x
            ∂(volume : Measure EuclN)| +
        |∫ x in (Set.univ : Set EuclN),
            (densityOnEuclid (I := I) g α x * D.fChart x) *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              (d := Module.finrank ℝ E) k h η D.uChart x| +
        |∫ x in (Set.univ : Set EuclN), B.c x * D.uChart x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              (d := Module.finrank ℝ E) k h η D.uChart x
              ∂(volume : Measure EuclN)| := by
  classical
  intro k h hh hh_le
  have hh_abs_pos : 0 < |h| := abs_pos.mpr hh
  have hη_tsupp_compact : IsCompact (tsupport η) := hη_support
  have h_cthickR0_compact : IsCompact (Metric.cthickening R₀ (tsupport η)) :=
    hη_tsupp_compact.cthickening
  have h_cthickR0_in_Ω' : Metric.cthickening R₀ (tsupport η) ⊆ Ω' := by
    have h := hh_support_in_Ω' (h := R₀) (by rw [abs_of_pos hR₀_pos])
    rw [abs_of_pos hR₀_pos] at h
    exact h
  have h_cthickR0_in_chart :
      Metric.cthickening R₀ (tsupport η) ⊆
        chartTargetEuclid (I := I) (M := M) α :=
    h_cthickR0_in_Ω'.trans (subset_closure.trans hΩ'_chart)
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨δ, hδ_pos, hδ_in_chart⟩ :=
    h_cthickR0_compact.exists_cthickening_subset_open h_chart_open
      h_cthickR0_in_chart
  set r : ℝ := R₀ + δ / 2 with hr_def
  have hr_pos : 0 < r := by rw [hr_def]; linarith only [hR₀_pos, hδ_pos]
  have hr_gt_R0 : R₀ < r := by rw [hr_def]; linarith only [hδ_pos]
  have hr_ge_R0 : R₀ ≤ r := hr_gt_R0.le
  have hr_le : r ≤ R₀ + δ := by rw [hr_def]; linarith only [hδ_pos]
  have h_cthick_r_compact : IsCompact (Metric.cthickening r (tsupport η)) :=
    hη_tsupp_compact.cthickening
  have h_cthick_r_in_chart :
      Metric.cthickening r (tsupport η) ⊆
        chartTargetEuclid (I := I) (M := M) α := by
    intro x hx
    have hx' : x ∈ Metric.cthickening (R₀ + δ) (tsupport η) :=
      Metric.cthickening_mono hr_le _ hx
    have h_eq : Metric.cthickening (R₀ + δ) (tsupport η) =
        Metric.cthickening δ (Metric.cthickening R₀ (tsupport η)) := by
      have hδ_le : (0 : ℝ) ≤ δ := hδ_pos.le
      have hR0_le : (0 : ℝ) ≤ R₀ := hR₀_pos.le
      rw [show (R₀ + δ) = (δ + R₀) from add_comm R₀ δ,
        ← cthickening_cthickening hδ_le hR0_le]
    rw [h_eq] at hx'
    exact hδ_in_chart hx'
  obtain ⟨χ, hχ_smooth, hχ_cs, hχ_one_nhds, hχ_tsupp, hχ_range⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact
      (K := Metric.cthickening r (tsupport η))
      (U := chartTargetEuclid (I := I) (M := M) α)
      h_cthick_r_compact h_chart_open h_cthick_r_in_chart
  have hχ_one : ∀ x ∈ Metric.cthickening r (tsupport η), χ x = 1 := fun _ hx =>
    hχ_one_nhds.self_of_nhdsSet hx
  have hχ_nn : ∀ x : EuclN, 0 ≤ χ x ∧ χ x ≤ 1 := by
    intro x
    have hx_range : χ x ∈ Set.range χ := Set.mem_range_self x
    exact ⟨(hχ_range hx_range).1, (hχ_range hx_range).2⟩
  set u_g : EuclN → ℝ := fun x => χ x * D.uChart x with hu_g_def
  set G : Fin (Module.finrank ℝ E) → EuclN → ℝ := fun i x =>
    (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
    χ x * D.weakPartial i x with hG_def
  have hu_g_l2 : MemLp u_g 2 (volume : Measure EuclN) :=
    cutoff_uChart_memLp_two_univ (I := I) (M := M) D hχ_smooth hχ_cs hχ_tsupp
  have hG_l2 : ∀ i, MemLp (G i) 2 (volume : Measure EuclN) := fun i =>
    cutoff_uChart_partial_memLp_two_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_tsupp i
  have hG_isWP : ∀ i, DeGiorgi.HasWeakPartialDeriv
      (d := Module.finrank ℝ E) i (G i) u_g Set.univ := fun i =>
    cutoff_uChart_hasWeakPartialDeriv_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_tsupp i
  set Ω_principal : Set EuclN := Metric.thickening δ
    (Metric.cthickening R₀ (tsupport η)) with hΩ_principal_def
  have hΩ_principal_open : IsOpen Ω_principal := Metric.isOpen_thickening
  have hΩ_principal_compact_closure :
      IsCompact (closure Ω_principal) := by
    have h_subset : closure Ω_principal ⊆
        Metric.cthickening δ (Metric.cthickening R₀ (tsupport η)) :=
      Metric.closure_thickening_subset_cthickening _ _
    refine (h_cthickR0_compact.cthickening (r := δ)).of_isClosed_subset
      isClosed_closure h_subset
  have hΩ_principal_in_univ : closure Ω_principal ⊆ (Set.univ : Set EuclN) := by
    intro x _; exact Set.mem_univ _
  have hh_support_in_Ω_principal :
      ∀ {h' : ℝ}, |h'| ≤ R₀ →
        Metric.cthickening |h'| (tsupport η) ⊆ Ω_principal := by
    intro h' hh'_le x hx
    have h_subset_cthickR0 :
        Metric.cthickening |h'| (tsupport η) ⊆
          Metric.cthickening R₀ (tsupport η) :=
      Metric.cthickening_mono hh'_le _
    have hx_in_cthickR0 :
        x ∈ Metric.cthickening R₀ (tsupport η) := h_subset_cthickR0 hx
    have h_self : Metric.cthickening R₀ (tsupport η) ⊆ Ω_principal := by
      rw [hΩ_principal_def]
      exact Metric.self_subset_thickening hδ_pos _
    exact h_self hx_in_cthickR0
  have h_principal_le :
      B.lam *
        ∫ x, (η x)^2 *
          ∑ l : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (G l) x)^2
          ∂(volume : Measure EuclN) ≤
      ∫ x, ∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Sobolev.translate
          (d := Module.finrank ℝ E) k h
          (fun y : EuclN => B.a y i j)) x *
        (η x)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G j) x
        ∂(volume : Measure EuclN) := by
    exact principal_term_ge_lambda_norm_sq_nonsmooth
      (d := Module.finrank ℝ E) B hG_l2
      hη hη_support hΩ_principal_in_univ
      hh_support_in_Ω_principal k hh_le
  have h_cthick_h_subset_r :
      Metric.cthickening |h| (tsupport η) ⊆ Metric.cthickening r (tsupport η) :=
    Metric.cthickening_mono (hh_le.trans hr_ge_R0) _
  have h_cthick_h_subset_cthickR0 :
      Metric.cthickening |h| (tsupport η) ⊆
        Metric.cthickening R₀ (tsupport η) :=
    Metric.cthickening_mono hh_le _
  have h_cthickR0_subset_r :
      Metric.cthickening R₀ (tsupport η) ⊆ Metric.cthickening r (tsupport η) :=
    Metric.cthickening_mono hr_ge_R0 _
  have h_self_subset_cthick_h :
      tsupport η ⊆ Metric.cthickening |h| (tsupport η) :=
    Metric.self_subset_cthickening _
  have hh_abs_lt_r : |h| < r := by rw [hr_def]; linarith only [hh_le, hδ_pos]
  have h_cthick_h_subset_thick_r :
      Metric.cthickening |h| (tsupport η) ⊆ Metric.thickening r (tsupport η) := by
    intro x hx
    have h_inf : Metric.infEDist x (tsupport η) ≤ ENNReal.ofReal |h| :=
      (Metric.mem_cthickening_iff).mp hx
    have h_ofReal_lt : ENNReal.ofReal |h| < ENNReal.ofReal r :=
      ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr hh_abs_lt_r
    have h_inf_lt : Metric.infEDist x (tsupport η) < ENNReal.ofReal r :=
      lt_of_le_of_lt h_inf h_ofReal_lt
    exact (Metric.mem_thickening_iff_infEDist_lt).mpr h_inf_lt
  have h_thick_r_open : IsOpen (Metric.thickening r (tsupport η)) :=
    Metric.isOpen_thickening
  have h_thick_r_subset_cthick_r :
      Metric.thickening r (tsupport η) ⊆ Metric.cthickening r (tsupport η) :=
    Metric.thickening_subset_cthickening _ _
  have h_fderiv_zero_on_thick_r : ∀ x ∈ Metric.thickening r (tsupport η),
      ∀ l : Fin (Module.finrank ℝ E),
      (fderiv ℝ χ x) (EuclideanSpace.single l 1) = 0 := by
    intro x hx l
    have hχ_eq_one_nhds : (fun y => χ y) =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
      refine Filter.eventually_of_mem (h_thick_r_open.mem_nhds hx) ?_
      intro y hy
      exact hχ_one y (h_thick_r_subset_cthick_r hy)
    have h_fderiv_eq : fderiv ℝ χ x = fderiv ℝ (fun _ : EuclN => (1 : ℝ)) x :=
      Filter.EventuallyEq.fderiv_eq hχ_eq_one_nhds
    rw [h_fderiv_eq]
    simp
  have hG_eq_on_cthick_h : ∀ l : Fin (Module.finrank ℝ E),
      ∀ x ∈ Metric.cthickening |h| (tsupport η),
        G l x = D.weakPartial l x := by
    intro l x hx
    have hx_in_r : x ∈ Metric.cthickening r (tsupport η) :=
      h_cthick_h_subset_r hx
    have hx_in_thick_r : x ∈ Metric.thickening r (tsupport η) :=
      h_cthick_h_subset_thick_r hx
    have hχx : χ x = 1 := hχ_one x hx_in_r
    have hdχx : (fderiv ℝ χ x) (EuclideanSpace.single l 1) = 0 :=
      h_fderiv_zero_on_thick_r x hx_in_thick_r l
    change (fderiv ℝ χ x) (EuclideanSpace.single l 1) * D.uChart x +
      χ x * D.weakPartial l x = D.weakPartial l x
    rw [hdχx, hχx, zero_mul, one_mul, zero_add]
  have hu_g_eq_on_cthick_h : ∀ x ∈ Metric.cthickening |h| (tsupport η),
      u_g x = D.uChart x := by
    intro x hx
    have hx_in_r : x ∈ Metric.cthickening r (tsupport η) :=
      h_cthick_h_subset_r hx
    have hχx : χ x = 1 := hχ_one x hx_in_r
    change χ x * D.uChart x = D.uChart x
    rw [hχx, one_mul]
  have h_diffQuot_G_eq_on_tsupport : ∀ l : Fin (Module.finrank ℝ E),
      ∀ x ∈ tsupport η,
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G l) x =
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial l) x := by
    intro l x hx
    exact diffQuot_eq_on_tsupport_of_eq_on_cthickening η (G l) (D.weakPartial l)
      k h (hG_eq_on_cthick_h l) x hx
  have h_diffQuot_u_g_eq_on_tsupport : ∀ x ∈ tsupport η,
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h u_g x =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart x := by
    intro x hx
    exact diffQuot_eq_on_tsupport_of_eq_on_cthickening η u_g D.uChart
      k h hu_g_eq_on_cthick_h x hx
  have h_LHS_pointwise :
      (fun x => (η x)^2 *
        ∑ l : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G l) x)^2) =
      (fun x => (η x)^2 *
        ∑ l : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial l) x)^2) := by
    funext x
    by_cases hx : x ∈ tsupport η
    · refine congrArg _ ?_
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [h_diffQuot_G_eq_on_tsupport l x hx]
    · have hη_zero : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hη_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
  set K_0 : Set EuclN := tsupport η with hK_0_def
  have hK_0_compact : IsCompact K_0 := hη_tsupp_compact
  have hK_0_in_chart : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α := by
    rw [hK_0_def]
    exact hη_in_Ω'.trans (subset_closure.trans hΩ'_chart)
  have h_thick_K_0_in_chart :
      Metric.cthickening |h| K_0 ⊆
        chartTargetEuclid (I := I) (M := M) α := by
    rw [hK_0_def]
    exact h_cthick_h_subset_cthickR0.trans h_cthickR0_in_chart
  have h_translate_Ba_eq_on_tsupport : ∀ i j : Fin (Module.finrank ℝ E),
      ∀ x ∈ tsupport η,
      DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun y : EuclN => B.a y i j) x =
      DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun y : EuclN => weightedInvGramOnEuclid (I := I) g α i j y) x := by
    intro i j x hx
    have h_shift_in_cthick_h :
        x + h • EuclideanSpace.single k 1 ∈
          Metric.cthickening |h| (tsupport η) := by
      exact shift_mem_cthickening_tsupport η k h x hx
    have h_shift_in_cthickR0 :
        x + h • EuclideanSpace.single k 1 ∈
          Metric.cthickening R₀ (tsupport η) :=
      h_cthick_h_subset_cthickR0 h_shift_in_cthick_h
    change B.a (x + h • EuclideanSpace.single k 1) i j =
      weightedInvGramOnEuclid (I := I) g α i j
        (x + h • EuclideanSpace.single k 1)
    exact h_B_a_match _ h_shift_in_cthickR0 i j
  have h_diffQuot_Ba_eq_on_tsupport : ∀ i j : Fin (Module.finrank ℝ E),
      ∀ x ∈ tsupport η,
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun y : EuclN => B.a y i j) x =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun y : EuclN => weightedInvGramOnEuclid (I := I) g α i j y) x := by
    intro i j x hx
    exact diffQuot_eq_on_tsupport_of_eq_on_cthickening η (fun y => B.a y i j)
      (fun y => weightedInvGramOnEuclid (I := I) g α i j y) k h
      (fun y hy => h_B_a_match y (h_cthick_h_subset_cthickR0 hy) i j) x hx
  have h_RHS_principal_eq :
      ∫ x, ∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h
            (fun y : EuclN => B.a y i j)) x *
          (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G j) x
          ∂(volume : Measure EuclN) =
      principalTermChartBilinear (I := I) (M := M) D K_0 η k h := by
    unfold principalTermChartBilinear
    have h_zero_off : ∀ x ∉ K_0,
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j) x * (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (G i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (G j) x) = 0 := by
      intro x hx
      have hη_zero : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hη_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul,
        Finset.sum_const_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_zero_off]
    refine setIntegral_congr_fun (isClosed_tsupport η).measurableSet ?_
    intro x hx
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [h_translate_Ba_eq_on_tsupport i j x hx,
      h_diffQuot_G_eq_on_tsupport i x hx, h_diffQuot_G_eq_on_tsupport j x hx]
  have h_LHS_principal_eq :
      B.lam *
        ∫ x, (η x)^2 *
          ∑ l : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (G l) x)^2
          ∂(volume : Measure EuclN) =
      B.lam *
        ∫ x, (η x)^2 *
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial l) x ^ 2
          ∂(volume : Measure EuclN) := by
    rw [h_LHS_pointwise]
  have h_subst : chartBilinearLHS (I := I) (M := M) D K_0 η k h =
      chartBilinearRHS (I := I) (M := M) D K_0 η k h :=
    chartBilinear_substitution_identity_holds (I := I) (M := M) D
      hK_0_compact hK_0_in_chart hη hη_support (le_refl _) k hh hh_le
      h_thick_K_0_in_chart
  unfold chartBilinearLHS chartBilinearRHS at h_subst
  have h_principal_eq :
      principalTermChartBilinear (I := I) (M := M) D K_0 η k h =
        cTermChartBilinear (I := I) (M := M) D K_0 η k h
          - cross1TermChartBilinear (I := I) (M := M) D K_0 η k h
          - cross2TermChartBilinear (I := I) (M := M) D K_0 η k h
          - cross3TermChartBilinear (I := I) (M := M) D K_0 η k h
          - fTermChartBilinear (I := I) (M := M) D K_0 η k h := by
    linarith only [h_subst]
  have h_test_support_in_cthick_h :
      Function.support
        (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          (d := Module.finrank ℝ E) k h η D.uChart) ⊆
      Metric.cthickening |h| (tsupport η) := by
    intro x hx
    rw [Function.mem_support] at hx
    have h_unfold :
        DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          (d := Module.finrank ℝ E) k h η D.uChart x =
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h)
          (fun y : EuclN => η y ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart y) x := rfl
    rw [h_unfold] at hx
    have hh_neg : (-h) ≠ 0 := neg_ne_zero.mpr hh
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh_neg
        (fun y : EuclN => η y ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart y) x] at hx
    have h_num_ne : (η (x + (-h) • EuclideanSpace.single k 1))^2 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart
            (x + (-h) • EuclideanSpace.single k 1)) -
        (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart x) ≠ 0 := by
      intro h_zero
      apply hx
      rw [h_zero, zero_div]
    by_cases hηx : η x = 0
    · have hFx_zero : (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart x) = 0 := by
        simp only [hηx, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
      rw [hFx_zero, sub_zero] at h_num_ne
      have hηy_ne : η (x + (-h) • EuclideanSpace.single k 1) ≠ 0 := by
        intro h_zero
        apply h_num_ne
        simp only [h_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
      have hy_in_support :
          x + (-h) • EuclideanSpace.single k 1 ∈ tsupport η :=
        subset_tsupport η (Function.mem_support.mpr hηy_ne)
      refine Metric.mem_cthickening_of_dist_le _
        (x + (-h) • EuclideanSpace.single k 1) |h| (tsupport η) hy_in_support ?_
      rw [dist_eq_norm]
      have h_diff_eq : x - (x + (-h) • EuclideanSpace.single k 1) =
          h • EuclideanSpace.single k 1 := by
        rw [sub_add_eq_sub_sub]
        rw [sub_self, zero_sub, neg_smul, neg_neg]
      rw [h_diff_eq]
      rw [norm_smul]
      have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
      rw [hsing, mul_one, Real.norm_eq_abs]
    · have hx_in_support : x ∈ tsupport η :=
        subset_tsupport η (Function.mem_support.mpr hηx)
      exact h_self_subset_cthick_h hx_in_support
  have h_c_term_eq :
      cTermChartBilinear (I := I) (M := M) D K_0 η k h =
      ∫ x in (Set.univ : Set EuclN), B.c x * D.uChart x *
        DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          (d := Module.finrank ℝ E) k h η D.uChart x
        ∂(volume : Measure EuclN) := by
    unfold cTermChartBilinear
    have h_support_in_cthick_h_K_0 :
        Function.support
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart) ⊆
        Metric.cthickening |h| K_0 := by
      rw [hK_0_def]; exact h_test_support_in_cthick_h
    have h_cthick_h_K_0_subset_cthick1 :
        Metric.cthickening |h| K_0 ⊆ Metric.cthickening R₀ (tsupport η) := by
      rw [hK_0_def]; exact h_cthick_h_subset_cthickR0
    have h_Bc_match_on_support : ∀ x ∈ Metric.cthickening |h| K_0,
        B.c x = densityOnEuclid (I := I) g α x := fun x hx =>
      h_B_c_match x (h_cthick_h_K_0_subset_cthick1 hx)
    have h_cthick_h_K_0_meas : MeasurableSet (Metric.cthickening |h| K_0) :=
      Metric.isClosed_cthickening.measurableSet
    have h_F_zero_off : ∀ x ∉ Metric.cthickening |h| K_0,
        B.c x * D.uChart x *
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart x) = 0 := by
      intro x hx
      have h_test_zero :
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart x = 0 := by
        by_contra h_ne
        exact hx (h_support_in_cthick_h_K_0 h_ne)
      rw [h_test_zero, mul_zero]
    have h_step_a :
        (∫ x in Metric.cthickening |h| K_0,
          densityOnEuclid (I := I) g α x * D.uChart x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              (d := Module.finrank ℝ E) k h η D.uChart x
            ∂(volume : Measure EuclN)) =
        (∫ x in Metric.cthickening |h| K_0,
          B.c x * D.uChart x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              (d := Module.finrank ℝ E) k h η D.uChart x
          ∂(volume : Measure EuclN)) := by
      refine setIntegral_congr_fun h_cthick_h_K_0_meas ?_
      intro x hx
      simp only
      rw [← h_Bc_match_on_support x hx]
    rw [h_step_a]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h_F_zero_off,
        ← MeasureTheory.setIntegral_univ]
  have h_f_term_eq :
      fTermChartBilinear (I := I) (M := M) D K_0 η k h =
      ∫ x in (Set.univ : Set EuclN),
        (densityOnEuclid (I := I) g α x * D.fChart x) *
        DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          (d := Module.finrank ℝ E) k h η D.uChart x
        ∂(volume : Measure EuclN) := by
    unfold fTermChartBilinear
    have h_support_in_cthick_h_K_0 :
        Function.support
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart) ⊆
        Metric.cthickening |h| K_0 := by
      rw [hK_0_def]; exact h_test_support_in_cthick_h
    have h_cthick_h_K_0_meas : MeasurableSet (Metric.cthickening |h| K_0) :=
      Metric.isClosed_cthickening.measurableSet
    have h_F_zero_off : ∀ x ∉ Metric.cthickening |h| K_0,
        (densityOnEuclid (I := I) g α x * D.fChart x) *
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart x) = 0 := by
      intro x hx
      have h_test_zero :
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart x = 0 := by
        by_contra h_ne
        exact hx (h_support_in_cthick_h_K_0 h_ne)
      rw [h_test_zero, mul_zero]
    have h_step_a :
        (∫ x in Metric.cthickening |h| K_0,
          densityOnEuclid (I := I) g α x * D.fChart x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              (d := Module.finrank ℝ E) k h η D.uChart x
          ∂(volume : Measure EuclN)) =
        (∫ x in Metric.cthickening |h| K_0,
          (densityOnEuclid (I := I) g α x * D.fChart x) *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              (d := Module.finrank ℝ E) k h η D.uChart x
          ∂(volume : Measure EuclN)) := by
      rfl
    rw [h_step_a]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h_F_zero_off,
        ← MeasureTheory.setIntegral_univ]
  have h_cross_1_eq :
      cross1TermChartBilinear (I := I) (M := M) D K_0 η k h =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), ∫ x,
            2 * DifferentialGeometry.Analysis.Sobolev.translate
              (d := Module.finrank ℝ E) k h
              (fun y : EuclN => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart x
          ∂(volume : Measure EuclN) := by
    unfold cross1TermChartBilinear
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    have h_compl_zero : ∀ x ∉ K_0,
        2 * DifferentialGeometry.Analysis.Sobolev.translate
          (d := Module.finrank ℝ E) k h
          (fun y : EuclN => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart x = 0 := by
      intro x hx
      rw [hK_0_def] at hx
      have hη_zero : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hη_zero, zero_mul, mul_zero]
    have hK_0_meas : MeasurableSet K_0 := by
      rw [hK_0_def]; exact (isClosed_tsupport η).measurableSet
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_compl_zero]
    refine setIntegral_congr_fun hK_0_meas ?_
    intro x hx
    rw [hK_0_def] at hx
    simp only
    rw [h_translate_Ba_eq_on_tsupport i j x hx]
  have h_cross_2_eq :
      cross2TermChartBilinear (I := I) (M := M) D K_0 η k h =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), ∫ x,
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h
              (fun y : EuclN => B.a y i j) x * (η x)^2 *
            ((D.weakPartial i) x) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) x
          ∂(volume : Measure EuclN) := by
    unfold cross2TermChartBilinear
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    have h_compl_zero : ∀ x ∉ K_0,
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y : EuclN => B.a y i j) x * (η x)^2 *
        (D.weakPartial i x) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial j) x = 0 := by
      intro x hx
      rw [hK_0_def] at hx
      have hη_zero : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hη_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero]
    have hK_0_meas : MeasurableSet K_0 := by
      rw [hK_0_def]; exact (isClosed_tsupport η).measurableSet
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_compl_zero]
    refine setIntegral_congr_fun hK_0_meas ?_
    intro x hx
    rw [hK_0_def] at hx
    simp only
    rw [h_diffQuot_Ba_eq_on_tsupport i j x hx]
  have h_cross_3_eq :
      cross3TermChartBilinear (I := I) (M := M) D K_0 η k h =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), ∫ x,
            2 * DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h
              (fun y : EuclN => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((D.weakPartial i) x) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart x
          ∂(volume : Measure EuclN) := by
    unfold cross3TermChartBilinear
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    have h_compl_zero : ∀ x ∉ K_0,
        2 * DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y : EuclN => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        (D.weakPartial i x) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart x = 0 := by
      intro x hx
      rw [hK_0_def] at hx
      have hη_zero : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hη_zero, zero_mul, mul_zero]
    have hK_0_meas : MeasurableSet K_0 := by
      rw [hK_0_def]; exact (isClosed_tsupport η).measurableSet
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_compl_zero]
    refine setIntegral_congr_fun hK_0_meas ?_
    intro x hx
    rw [hK_0_def] at hx
    simp only
    rw [h_diffQuot_Ba_eq_on_tsupport i j x hx]
  set A_1 : ℝ :=
    ∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E), ∫ x,
          2 * DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h
            (fun y : EuclN => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart x
        ∂(volume : Measure EuclN) with hA_1_def
  set A_2 : ℝ :=
    ∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E), ∫ x,
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (fun y : EuclN => B.a y i j) x * (η x)^2 *
          ((D.weakPartial i) x) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial j) x
        ∂(volume : Measure EuclN) with hA_2_def
  set A_3 : ℝ :=
    ∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E), ∫ x,
          2 * DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (fun y : EuclN => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((D.weakPartial i) x) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart x
        ∂(volume : Measure EuclN) with hA_3_def
  set A_f : ℝ :=
    ∫ x in (Set.univ : Set EuclN),
      (densityOnEuclid (I := I) g α x * D.fChart x) *
      DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
        (d := Module.finrank ℝ E) k h η D.uChart x
      ∂(volume : Measure EuclN) with hA_f_def
  set A_c : ℝ :=
    ∫ x in (Set.univ : Set EuclN), B.c x * D.uChart x *
      DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
        (d := Module.finrank ℝ E) k h η D.uChart x
      ∂(volume : Measure EuclN) with hA_c_def
  have h_principal_in_A :
      principalTermChartBilinear (I := I) (M := M) D K_0 η k h =
        A_c - A_1 - A_2 - A_3 - A_f := by
    rw [h_principal_eq, h_c_term_eq, h_cross_1_eq, h_cross_2_eq, h_cross_3_eq,
        h_f_term_eq]
  have h_LHS_le_principal_A :
      B.lam *
        ∫ x, (η x)^2 *
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial l) x ^ 2
          ∂(volume : Measure EuclN) ≤
      A_c - A_1 - A_2 - A_3 - A_f := by
    rw [← h_LHS_principal_eq, ← h_principal_in_A, ← h_RHS_principal_eq]
    exact h_principal_le
  have h_triangle :
      A_c - A_1 - A_2 - A_3 - A_f ≤
        |A_1| + |A_2| + |A_3| + |A_f| + |A_c| := by
    exact energy_error_triangle_le A_1 A_2 A_3 A_f A_c
  exact h_LHS_le_principal_A.trans h_triangle

end ChartBilinearH1Compl

end Laplacian
end Analysis
end DifferentialGeometry
