import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
import DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.ZeroBoundaryH1
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Family
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.Basic
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Closedness
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.H2Regularity.SmoothWeakSolutionH2
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.SubstitutionIdentity.SubstitutionNonSmooth
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.SubstitutionIdentity.SubstitutionNonSmoothChartBilinear
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.Basic
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.SmoothRegularity
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.WeakRegularity
import DifferentialGeometry.Analysis.Sobolev.Solutions.WeakSolution
import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotient.WeakLimit
import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Basic
import DifferentialGeometry.External.DeGiorgi.SobolevSpace
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Approximation
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Metric.Comparison.BallMonotonicity
import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData
import DifferentialGeometry.Analysis.Multilinear.Curry.Basic
import DifferentialGeometry.Analysis.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Geometry.TensorField.Product.Basis
import DifferentialGeometry.Geometry.TensorField.Algebra.Contraction
import DifferentialGeometry.Geometry.TensorField.Coordinates.Expansion
import DifferentialGeometry.Geometry.TensorField.Field
import DifferentialGeometry.Geometry.TensorField.PositiveSemidefinite
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.Operator
import DifferentialGeometry.Analysis.Sobolev.Tools.DiffQuotLocal

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal Pointwise

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace SubstitutionDischargeSmoothApprox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
theorem exists_chart_target_cutoff
    [I.Boundaryless]
    {α : M}
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {h : ℝ}
    (h_thick :
      Metric.cthickening |h| K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ χ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      (∀ x ∈ Metric.cthickening |h| K_0, χ x = 1) ∧
      tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α := by
  classical
  have h_cthick_compact : IsCompact (Metric.cthickening |h| K_0) := by
    have h_bdd : Bornology.IsBounded (Metric.cthickening |h| K_0) :=
      hK_0_compact.isBounded.cthickening
    have h_closed : IsClosed (Metric.cthickening |h| K_0) :=
      Metric.isClosed_cthickening
    exact (Metric.isCompact_iff_isClosed_bounded).mpr ⟨h_closed, h_bdd⟩
  have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨δ, χ, hδ_pos, _hδΩ, hχ_smooth, hχ_compact, hχ_range, hχ_one,
    hχ_support⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (d := Module.finrank ℝ E) h_cthick_compact h_open h_thick
  refine ⟨χ, hχ_smooth, hχ_compact, ?_, ?_, ?_, hχ_support⟩
  · intro x
    have hx_range : χ x ∈ Set.range χ := Set.mem_range_self x
    have h_in_Icc : χ x ∈ Set.Icc (0 : ℝ) 1 := hχ_range hx_range
    exact h_in_Icc.1
  · intro x
    have hx_range : χ x ∈ Set.range χ := Set.mem_range_self x
    have h_in_Icc : χ x ∈ Set.Icc (0 : ℝ) 1 := hχ_range hx_range
    exact h_in_Icc.2
  · intro x hx
    apply hχ_one
    exact Metric.self_subset_cthickening _ hx

omit [NeZero (Module.finrank ℝ E)] in
lemma cutoff_uChart_memLp_two_univ
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp (fun x => χ x * D.uChart x) 2 (volume : Measure EuclN) := by
  classical
  have hχ_cont : Continuous χ := hχ_smooth.continuous
  have hχ_abs_cont : Continuous (fun x => |χ x|) := hχ_cont.abs
  obtain ⟨M_χ, hM_χ_nn, hM_χ_bd⟩ : ∃ M_χ : ℝ, 0 ≤ M_χ ∧ ∀ x, |χ x| ≤ M_χ := by
    by_cases hSupport_empty : (tsupport χ).Nonempty
    · obtain ⟨xMax, hxMax_in, hxMax_max⟩ :=
        hχ_cs.exists_isMaxOn hSupport_empty hχ_abs_cont.continuousOn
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
  have h_support_meas : MeasurableSet (tsupport χ) := (isClosed_tsupport χ).measurableSet
  have hu_l2_support : MemLp D.uChart 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
      D.u_chart_memLp_weighted h_support_compact h_support_meas hχ_support_in
  have h_u_aesm_restrict : AEStronglyMeasurable D.uChart
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hu_l2_support.aestronglyMeasurable
  have h_pt_le : ∀ᵐ x ∂((volume : Measure EuclN).restrict (tsupport χ)),
      ‖χ x * D.uChart x‖ ≤ ‖M_χ * D.uChart x‖ := by
    refine Filter.Eventually.of_forall ?_
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hM_χ_nn]
    exact mul_le_mul_of_nonneg_right (hM_χ_bd x) (abs_nonneg _)
  have h_prod_aesm_restrict : AEStronglyMeasurable (fun x => χ x * D.uChart x)
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hχ_cont.aestronglyMeasurable.restrict.mul h_u_aesm_restrict
  have h_restrict_lp : MemLp (fun x => χ x * D.uChart x) 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    MemLp.mono (hu_l2_support.const_mul M_χ) h_prod_aesm_restrict h_pt_le
  have h_indicator_eq : (tsupport χ).indicator (fun x => χ x * D.uChart x) =
      (fun x => χ x * D.uChart x) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hχx, zero_mul]
  have h_indicator_lp :
      MemLp ((tsupport χ).indicator (fun x => χ x * D.uChart x)) 2
        (volume : Measure EuclN) :=
    (MeasureTheory.memLp_indicator_iff_restrict h_support_meas).mpr h_restrict_lp
  rw [h_indicator_eq] at h_indicator_lp
  exact h_indicator_lp

omit [NeZero (Module.finrank ℝ E)] in
lemma cutoff_uChart_partial_memLp_two_univ
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (i : Fin (Module.finrank ℝ E)) :
    MemLp (fun x =>
        (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
        χ x * D.weakPartial i x) 2 (volume : Measure EuclN) := by
  classical
  have h_top_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by decide
  have hχ_partial_cont : Continuous
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1)) :=
    (hχ_smooth.continuous_fderiv h_top_ne_zero).clm_apply continuous_const
  have h_support_compact : IsCompact (tsupport χ) := hχ_cs
  have h_support_meas : MeasurableSet (tsupport χ) := (isClosed_tsupport χ).measurableSet
  have hχ_cont : Continuous χ := hχ_smooth.continuous
  have hχ_abs_cont : Continuous (fun x => |χ x|) := hχ_cont.abs
  obtain ⟨M_χ, hM_χ_nn, hM_χ_bd⟩ : ∃ M_χ : ℝ, 0 ≤ M_χ ∧ ∀ x, |χ x| ≤ M_χ := by
    by_cases hSupport_empty : (tsupport χ).Nonempty
    · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
        hχ_cs.exists_isMaxOn hSupport_empty hχ_abs_cont.continuousOn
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
  have h_partial_χ_support : HasCompactSupport
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1)) :=
    hχ_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have h_partial_χ_support_subset : tsupport
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1)) ⊆ tsupport χ :=
    tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)
  obtain ⟨M_dχ, hM_dχ_nn, hM_dχ_bd⟩ : ∃ M_dχ : ℝ, 0 ≤ M_dχ ∧
      ∀ x, |(fderiv ℝ χ x) (EuclideanSpace.single i 1)| ≤ M_dχ := by
    by_cases hSupport_empty :
        (tsupport (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1))).Nonempty
    · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
        h_partial_χ_support.exists_isMaxOn hSupport_empty
          (hχ_partial_cont.abs.continuousOn)
      refine ⟨|(fderiv ℝ χ xMax) (EuclideanSpace.single i 1)|,
        abs_nonneg _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport
          (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1))
      · exact hxMax_max hx
      · have hdχx :
            (fun y : EuclN => (fderiv ℝ χ y) (EuclideanSpace.single i 1)) x = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y : EuclN => (fderiv ℝ χ y) (EuclideanSpace.single i 1))
            hx
        rw [show (fderiv ℝ χ x) (EuclideanSpace.single i 1) = 0 from hdχx,
          abs_zero]
        exact abs_nonneg _
    · refine ⟨0, le_refl _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport
          (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1))
      · exact absurd ⟨x, hx⟩ hSupport_empty
      · have hdχx :
            (fun y : EuclN => (fderiv ℝ χ y) (EuclideanSpace.single i 1)) x = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y : EuclN => (fderiv ℝ χ y) (EuclideanSpace.single i 1))
            hx
        rw [show (fderiv ℝ χ x) (EuclideanSpace.single i 1) = 0 from hdχx,
          abs_zero]
  have hu_l2_support : MemLp D.uChart 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
      D.u_chart_memLp_weighted h_support_compact h_support_meas hχ_support_in
  have hwp_l2_support : MemLp (D.weakPartial i) 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    D.weak_partial_locally_memLp i (tsupport χ) h_support_compact hχ_support_in
  have h_dχ_aesm_restrict : AEStronglyMeasurable
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1))
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hχ_partial_cont.aestronglyMeasurable.restrict
  have h_χ_aesm_restrict : AEStronglyMeasurable χ
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hχ_cont.aestronglyMeasurable.restrict
  have h_term1_aesm_restrict : AEStronglyMeasurable
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x)
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    h_dχ_aesm_restrict.mul hu_l2_support.aestronglyMeasurable
  have h_term2_aesm_restrict : AEStronglyMeasurable
      (fun x => χ x * D.weakPartial i x)
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    h_χ_aesm_restrict.mul hwp_l2_support.aestronglyMeasurable
  have h_pt_le_1 : ∀ᵐ x ∂((volume : Measure EuclN).restrict (tsupport χ)),
      ‖(fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x‖ ≤
        ‖M_dχ * D.uChart x‖ := by
    refine Filter.Eventually.of_forall ?_
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hM_dχ_nn]
    exact mul_le_mul_of_nonneg_right (hM_dχ_bd x) (abs_nonneg _)
  have h_term1_lp : MemLp
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x) 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    MemLp.mono (hu_l2_support.const_mul M_dχ) h_term1_aesm_restrict h_pt_le_1
  have h_pt_le_2 : ∀ᵐ x ∂((volume : Measure EuclN).restrict (tsupport χ)),
      ‖χ x * D.weakPartial i x‖ ≤ ‖M_χ * D.weakPartial i x‖ := by
    refine Filter.Eventually.of_forall ?_
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hM_χ_nn]
    exact mul_le_mul_of_nonneg_right (hM_χ_bd x) (abs_nonneg _)
  have h_term2_lp : MemLp
      (fun x => χ x * D.weakPartial i x) 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    MemLp.mono (hwp_l2_support.const_mul M_χ) h_term2_aesm_restrict h_pt_le_2
  have h_sum_lp : MemLp (fun x =>
      (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
      χ x * D.weakPartial i x) 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    h_term1_lp.add h_term2_lp
  have h_indicator_eq : (tsupport χ).indicator
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
        χ x * D.weakPartial i x) =
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
        χ x * D.weakPartial i x) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hx_notin :
          x ∉ tsupport (fun y : EuclN =>
            (fderiv ℝ χ y) (EuclideanSpace.single i 1)) :=
        fun h => hx (h_partial_χ_support_subset h)
      have hdχx :
          (fun y : EuclN => (fderiv ℝ χ y) (EuclideanSpace.single i 1)) x = 0 :=
        image_eq_zero_of_notMem_tsupport
          (f := fun y : EuclN => (fderiv ℝ χ y) (EuclideanSpace.single i 1))
          hx_notin
      rw [hχx,
        show (fderiv ℝ χ x) (EuclideanSpace.single i 1) = 0 from hdχx,
        zero_mul, zero_mul, add_zero]
  have h_indicator_lp :
      MemLp ((tsupport χ).indicator (fun x =>
          (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
          χ x * D.weakPartial i x)) 2 (volume : Measure EuclN) :=
    (MeasureTheory.memLp_indicator_iff_restrict h_support_meas).mpr h_sum_lp
  rw [h_indicator_eq] at h_indicator_lp
  exact h_indicator_lp

omit [NeZero (Module.finrank ℝ E)] in
lemma cutoff_uChart_hasWeakPartialDeriv_univ
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (i : Fin (Module.finrank ℝ E)) :
    DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
        χ x * D.weakPartial i x)
      (fun x => χ x * D.uChart x) Set.univ := by
  obtain ⟨U, hU_open, hK_sub, hU_closure_sub, hU_closure_compact⟩ :=
    exists_open_between_and_isCompact_closure hχ_cs
      (chartTargetEuclid_isOpen (I := I) (M := M) α) hχ_support_in
  have hU_closure_meas : MeasurableSet (closure U) :=
    isClosed_closure.measurableSet
  have hu_lp : MemLp D.uChart 2 ((volume : Measure EuclN).restrict U) :=
    (memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
      D.u_chart_memLp_weighted hU_closure_compact hU_closure_meas
      hU_closure_sub).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hg_lp : MemLp (D.weakPartial i) 2 ((volume : Measure EuclN).restrict U) :=
    (D.weak_partial_locally_memLp i (closure U) hU_closure_compact
      hU_closure_sub).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hweak : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (D.weakPartial i) D.uChart U :=
    (D.weak_partial_isWeakPartial i).restrict hU_open
      (subset_closure.trans hU_closure_sub)
  have hmain := hasWeakPartialDeriv_mul_cutoff_univ (d := Module.finrank ℝ E)
    hU_open hu_lp hg_lp i hweak hχ_smooth hχ_cs hK_sub
  simpa only [add_comm] using hmain

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_weak_partials_cutoff_uChart
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ G : Fin (Module.finrank ℝ E) → EuclN → ℝ,
      (∀ i, MemLp (G i) 2 (volume : Measure EuclN)) ∧
      (∀ i, DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i (G i)
        (fun x => χ x * D.uChart x) Set.univ) ∧
      MemLp (fun x => χ x * D.uChart x) 2 (volume : Measure EuclN) := by
  classical
  refine ⟨fun i x =>
    (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
    χ x * D.weakPartial i x, ?_, ?_, ?_⟩
  · intro i
    exact cutoff_uChart_partial_memLp_two_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_support_in i
  · intro i
    exact cutoff_uChart_hasWeakPartialDeriv_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_support_in i
  · exact cutoff_uChart_memLp_two_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_support_in

private noncomputable def cutoff_uChart_witness
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    DeGiorgi.MemW1pWitness (d := Module.finrank ℝ E) (ENNReal.ofReal 2)
      (fun x => χ x * D.uChart x) Set.univ where
  memLp := by
    have h_lp := cutoff_uChart_memLp_two_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_support_in
    rw [Measure.restrict_univ]
    have h_two_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    rw [h_two_eq]
    exact h_lp
  weakGrad := fun x =>
    WithLp.toLp 2 fun i =>
      (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
      χ x * D.weakPartial i x
  weakGrad_component_memLp := by
    intro i
    have h_lp := cutoff_uChart_partial_memLp_two_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_support_in i
    rw [Measure.restrict_univ]
    have h_eq :
        (fun x =>
          (WithLp.toLp 2 fun j =>
            (fderiv ℝ χ x) (EuclideanSpace.single j 1) * D.uChart x +
            χ x * D.weakPartial j x) i) =
        (fun x =>
          (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
          χ x * D.weakPartial i x) := by
      funext x
      simp
    rw [h_eq]
    have h_two_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    rw [h_two_eq]
    exact h_lp
  isWeakGrad := by
    intro i
    have h_eq :
        (fun x =>
          (WithLp.toLp 2 fun j =>
            (fderiv ℝ χ x) (EuclideanSpace.single j 1) * D.uChart x +
            χ x * D.weakPartial j x) i) =
        (fun x =>
          (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
          χ x * D.weakPartial i x) := by
      funext x
      simp
    rw [h_eq]
    exact cutoff_uChart_hasWeakPartialDeriv_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_support_in i

theorem exists_smooth_uChart_approx
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ uSeq : ℕ → EuclN → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (uSeq n)) ∧
      (∀ n, HasCompactSupport (uSeq n)) ∧
      Tendsto (fun n => eLpNorm
        (fun x => uSeq n x - χ x * D.uChart x) 2 (volume : Measure EuclN))
        atTop (𝓝 0) ∧
      ∀ i : Fin (Module.finrank ℝ E),
        Tendsto (fun n => eLpNorm
          (fun x => (fderiv ℝ (uSeq n) x) (EuclideanSpace.single i 1) -
            ((fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
             χ x * D.weakPartial i x)) 2 (volume : Measure EuclN))
          atTop (𝓝 0) := by
  classical
  let hw :=
    cutoff_uChart_witness (I := I) (M := M) D hχ_smooth hχ_cs hχ_support_in
  have h_χu_cs : HasCompactSupport (fun x => χ x * D.uChart x) := by
    refine HasCompactSupport.intro' (K := tsupport χ)
      hχ_cs (isClosed_tsupport χ) ?_
    intro x hx
    have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hχx, zero_mul]
  have hp : (1 : ℝ) < 2 := by norm_num
  obtain ⟨uSeq, hu_smooth, hu_cs, _hu_support_thicken, hu_tendsto, hu_grad_tendsto⟩ :=
    DeGiorgi.exists_smooth_compactSupport_W1p_approx_univ
      (d := Module.finrank ℝ E) hp hw h_χu_cs
  refine ⟨uSeq, hu_smooth, hu_cs, ?_, ?_⟩
  · have h_two_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    have h_eq_tendsto :
        (fun n => eLpNorm (fun x => uSeq n x - χ x * D.uChart x) 2
          (volume : Measure EuclN)) =
        (fun n => eLpNorm (fun x => uSeq n x - χ x * D.uChart x)
          (ENNReal.ofReal 2) (volume : Measure EuclN)) := by
      funext n
      rw [h_two_eq]
    rw [h_eq_tendsto]
    exact hu_tendsto
  · intro i
    have h_two_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    have h_eq_tendsto :
        (fun n => eLpNorm
          (fun x => (fderiv ℝ (uSeq n) x) (EuclideanSpace.single i 1) -
            ((fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
             χ x * D.weakPartial i x)) 2 (volume : Measure EuclN)) =
        (fun n => eLpNorm
          (fun x => (fderiv ℝ (uSeq n) x) (EuclideanSpace.single i 1) -
            hw.weakGrad x i) (ENNReal.ofReal 2) (volume : Measure EuclN)) := by
      funext n
      have h_grad_pt : ∀ x : EuclN, hw.weakGrad x i =
          (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
          χ x * D.weakPartial i x := by
        intro x
        change (WithLp.toLp 2 fun j =>
            (fderiv ℝ χ x) (EuclideanSpace.single j 1) * D.uChart x +
            χ x * D.weakPartial j x) i = _
        simp
      have h_lhs_eq :
          (fun x => (fderiv ℝ (uSeq n) x) (EuclideanSpace.single i 1) -
            ((fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
             χ x * D.weakPartial i x)) =
          (fun x => (fderiv ℝ (uSeq n) x) (EuclideanSpace.single i 1) -
            hw.weakGrad x i) := by
        funext x
        rw [h_grad_pt x]
      conv_lhs => rw [h_lhs_eq]
      congr 1
      exact h_two_eq.symm
    rw [h_eq_tendsto]
    exact hu_grad_tendsto i

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem nirenbergTestFunction_smooth_seq
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    {uSeq : ℕ → EuclN → ℝ}
    (hu_seq_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (uSeq n))
    :
    ∀ n, ContDiff ℝ (⊤ : ℕ∞)
      (nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n)) ∧
        HasCompactSupport
          (nirenbergTestFunction (d := Module.finrank ℝ E) k h η
            (uSeq n)) := by
  classical
  intro n
  refine ⟨?_, ?_⟩
  · exact contDiff_nirenbergTestFunction (d := Module.finrank ℝ E)
      hη (hu_seq_smooth n) k hh
  · exact hasCompactSupport_nirenbergTestFunction
      (d := Module.finrank ℝ E) hη_support k h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_diffQuot_le_local
    (k : Fin (Module.finrank ℝ E)) {h : ℝ} (hh : h ≠ 0) {F : EuclN → ℝ} :
    eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h F) 2 (volume : Measure EuclN) ≤
      (2 / ENNReal.ofReal |h|) * eLpNorm F 2 (volume : Measure EuclN) := by
  exact DifferentialGeometry.Analysis.Sobolev.eLpNorm_diffQuot_le
    (d := Module.finrank ℝ E) (p := 2) (by norm_num) k hh F

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma nirenbergTestFunction_sub
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) (η u₁ u₂ : EuclN → ℝ) :
    (nirenbergTestFunction (d := Module.finrank ℝ E) k h η u₁) -
        (nirenbergTestFunction (d := Module.finrank ℝ E) k h η u₂) =
      nirenbergTestFunction (d := Module.finrank ℝ E) k h η (u₁ - u₂) := by
  exact DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction_sub
    (d := Module.finrank ℝ E) k h η u₁ u₂

omit [NeZero (Module.finrank ℝ E)] in
theorem nirenbergTestFunction_seq_tendsto_eLpNorm
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {η : EuclN → ℝ} (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_cs : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    {K_0 : Set EuclN}
    (hχ_one : ∀ x ∈ Metric.cthickening |h| K_0, χ x = 1)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    {uSeq : ℕ → EuclN → ℝ}
    (hu_seq_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (uSeq n))
    (hu_seq_cs : ∀ n, HasCompactSupport (uSeq n))
    (hu_seq_l2_tendsto : Tendsto (fun n => eLpNorm
      (fun x => uSeq n x - χ x * D.uChart x) 2
      (volume : Measure EuclN)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n) x -
        nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart x) 2
      ((volume : Measure EuclN).restrict
        (Metric.cthickening |h| K_0))) atTop (𝓝 0) := by
  classical
  have h_test_eq : nirenbergTestFunction (d := Module.finrank ℝ E) k h η
      (fun x => χ x * D.uChart x) =
      nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart := by
    funext x
    by_cases hh0 : h = 0
    · subst hh0
      simp [nirenbergTestFunction]
    have h_test_eq_pointwise : ∀ v : EuclN → ℝ,
        nirenbergTestFunction (d := Module.finrank ℝ E) k h η v x =
        ((η (x + (-h) • EuclideanSpace.single k 1))^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h v
            (x + (-h) • EuclideanSpace.single k 1) -
          (η x)^2 * DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h v x) / (-h) := by
      intro v
      exact nirenbergTestFunction_apply (d := Module.finrank ℝ E) k h η v x hh0
    rw [h_test_eq_pointwise (fun x => χ x * D.uChart x),
      h_test_eq_pointwise D.uChart]
    have h_diff_apply : ∀ v y,
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h v y =
          (v (y + h • EuclideanSpace.single k 1) - v y) / h := fun v y =>
      DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh0 v y
    rw [h_diff_apply, h_diff_apply, h_diff_apply, h_diff_apply]
    by_cases hxK0 : x ∈ Metric.cthickening |h| K_0
    · have h_prod_eq : ∀ z, (η z)^2 * (((χ (z + h • EuclideanSpace.single k 1)) *
            D.uChart (z + h • EuclideanSpace.single k 1) - χ z * D.uChart z) / h) =
          (η z)^2 * (((D.uChart (z + h • EuclideanSpace.single k 1)) -
            D.uChart z) / h) := by
        intro z
        by_cases hηz : η z = 0
        · rw [show (η z)^2 = 0 from by rw [hηz]; ring, zero_mul, zero_mul]
        have hz_in_support : z ∈ tsupport η := subset_tsupport η hηz
        have hz_in_K0 : z ∈ K_0 := hη_support_in_K_0 hz_in_support
        have hz_in_cthick : z ∈ Metric.cthickening |h| K_0 :=
          Metric.self_subset_cthickening _ hz_in_K0
        have hz_shift_in_cthick : z + h • EuclideanSpace.single k 1 ∈
            Metric.cthickening |h| K_0 := by
          refine Metric.mem_cthickening_of_dist_le _ z |h| K_0 hz_in_K0 ?_
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
          simp [Real.norm_eq_abs]
        have hχz : χ z = 1 := hχ_one z hz_in_cthick
        have hχz_shift : χ (z + h • EuclideanSpace.single k 1) = 1 :=
          hχ_one _ hz_shift_in_cthick
        rw [hχz, hχz_shift, one_mul, one_mul]
      rw [h_prod_eq x, h_prod_eq (x + (-h) • EuclideanSpace.single k 1)]
    · have hηx_zero : η x = 0 := by
        by_contra hηx
        have hx_in_support : x ∈ tsupport η := subset_tsupport η hηx
        have hx_in_K0 : x ∈ K_0 := hη_support_in_K_0 hx_in_support
        exact hxK0 (Metric.self_subset_cthickening _ hx_in_K0)
      have hηx_shift_zero : η (x + (-h) • EuclideanSpace.single k 1) = 0 := by
        by_contra hηxs
        have hxs_in_support : x + (-h) • EuclideanSpace.single k 1 ∈ tsupport η :=
          subset_tsupport η hηxs
        have hxs_in_K0 : x + (-h) • EuclideanSpace.single k 1 ∈ K_0 :=
          hη_support_in_K_0 hxs_in_support
        have hx_in_cthick : x ∈ Metric.cthickening |h| K_0 := by
          refine Metric.mem_cthickening_of_dist_le _
            (x + (-h) • EuclideanSpace.single k 1) |h| K_0 hxs_in_K0 ?_
          rw [dist_eq_norm]
          have h_calc : x - (x + (-h) • EuclideanSpace.single k 1) =
              h • EuclideanSpace.single k 1 := by
            rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul, neg_neg]
          rw [h_calc, norm_smul]
          simp [Real.norm_eq_abs]
        exact hxK0 hx_in_cthick
      rw [show (η x)^2 = 0 from by rw [hηx_zero]; ring,
        show (η (x + (-h) • EuclideanSpace.single k 1))^2 = 0 from by
          rw [hηx_shift_zero]; ring]
      simp
  have h_diff_eq : ∀ n,
      (fun x => nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n) x -
        nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart x) =
      nirenbergTestFunction (d := Module.finrank ℝ E) k h η
        (uSeq n - fun x => χ x * D.uChart x) := by
    intro n
    rw [← h_test_eq]
    exact nirenbergTestFunction_sub k h η (uSeq n)
      (fun x => χ x * D.uChart x)
  have hη_cont : Continuous η := hη_smooth.continuous
  have hη_abs_cont : Continuous (fun x => |η x|) := hη_cont.abs
  obtain ⟨M_η, hM_η_nn, hM_η_bd⟩ : ∃ M_η : ℝ, 0 ≤ M_η ∧ ∀ x, |η x| ≤ M_η := by
    by_cases hSupport_empty : (tsupport η).Nonempty
    · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
        hη_cs.exists_isMaxOn hSupport_empty hη_abs_cont.continuousOn
      refine ⟨|η xMax|, abs_nonneg _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport η
      · exact hxMax_max hx
      · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hηx, abs_zero]; exact abs_nonneg _
    · refine ⟨0, le_refl _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport η
      · exact absurd ⟨x, hx⟩ hSupport_empty
      · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hηx, abs_zero]
  have h_univ_tendsto :
      Tendsto (fun n => eLpNorm
        (fun x => nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n) x -
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart x) 2
        (volume : Measure EuclN)) atTop (𝓝 0) := by
    have h_eLp_eq : ∀ n,
        eLpNorm (fun x =>
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n) x -
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart x) 2
        (volume : Measure EuclN) =
        eLpNorm (nirenbergTestFunction (d := Module.finrank ℝ E) k h η
          (uSeq n - fun x => χ x * D.uChart x)) 2
        (volume : Measure EuclN) := by
      intro n
      rw [h_diff_eq n]
    have h_χu_lp : MemLp (fun x => χ x * D.uChart x) 2
        (volume : Measure EuclN) :=
      cutoff_uChart_memLp_two_univ (I := I) (M := M) D
        hχ_smooth hχ_cs hχ_support_in
    have h_bound : ∀ n,
        eLpNorm (nirenbergTestFunction (d := Module.finrank ℝ E) k h η
          (uSeq n - fun x => χ x * D.uChart x)) 2
        (volume : Measure EuclN) ≤
        (2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M_η^2) *
          ((2 / ENNReal.ofReal |h|) *
            eLpNorm (uSeq n - fun x => χ x * D.uChart x) 2
              (volume : Measure EuclN)) := by
      intro n
      have h_uSeq_lp : MemLp (uSeq n) 2 (volume : Measure EuclN) :=
        (hu_seq_smooth n).continuous.memLp_of_hasCompactSupport (hu_seq_cs n)
      have h_test_bound :=
        eLpNorm_nirenbergTestFunction_sub_le (d := Module.finrank ℝ E)
          k hh hη_cont hM_η_nn hM_η_bd h_uSeq_lp h_χu_lp
      have h_dq_bound :=
        DifferentialGeometry.Analysis.Sobolev.eLpNorm_diffQuot_le
          (d := Module.finrank ℝ E) (p := 2) (by norm_num) k hh
          (uSeq n - fun x => χ x * D.uChart x)
      rw [← nirenbergTestFunction_sub]
      exact h_test_bound.trans (mul_le_mul' le_rfl h_dq_bound)
    have h_diff_eLp_eq : ∀ n,
        eLpNorm (fun x => uSeq n x - χ x * D.uChart x) 2
          (volume : Measure EuclN) =
        eLpNorm (uSeq n - fun x => χ x * D.uChart x) 2
          (volume : Measure EuclN) := by
      intro n; rfl
    have hu_seq_l2_tendsto' :
        Tendsto (fun n => eLpNorm (uSeq n - fun x => χ x * D.uChart x) 2
          (volume : Measure EuclN)) atTop (𝓝 0) := by
      have h_eq : (fun n => eLpNorm (uSeq n - fun x => χ x * D.uChart x) 2
            (volume : Measure EuclN)) =
          (fun n => eLpNorm (fun x => uSeq n x - χ x * D.uChart x) 2
            (volume : Measure EuclN)) := by
        funext n; rfl
      rw [h_eq]
      exact hu_seq_l2_tendsto
    have h_const_tendsto :
        Tendsto (fun n =>
          (2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M_η^2) *
            ((2 / ENNReal.ofReal |h|) *
              eLpNorm (uSeq n - fun x => χ x * D.uChart x) 2
                (volume : Measure EuclN))) atTop (𝓝 0) := by
      have hh_abs_pos : 0 < |h| := abs_pos.mpr hh
      have h_const_ne_top : (2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M_η^2) *
          (2 / ENNReal.ofReal |h|) ≠ ⊤ := by
        refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
        · exact ENNReal.div_ne_top ENNReal.ofNat_ne_top
            (ENNReal.ofReal_pos.mpr hh_abs_pos).ne'
        · exact ENNReal.ofReal_ne_top
        · exact ENNReal.div_ne_top ENNReal.ofNat_ne_top
            (ENNReal.ofReal_pos.mpr hh_abs_pos).ne'
      have h_eq_assoc : ∀ n,
          (2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M_η^2) *
            ((2 / ENNReal.ofReal |h|) *
              eLpNorm (uSeq n - fun x => χ x * D.uChart x) 2
                (volume : Measure EuclN)) =
          ((2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M_η^2) *
            (2 / ENNReal.ofReal |h|)) *
            eLpNorm (uSeq n - fun x => χ x * D.uChart x) 2
              (volume : Measure EuclN) := by
        intro n; ring
      simp only [h_eq_assoc]
      have h := ENNReal.Tendsto.const_mul (a :=
          (2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M_η^2) *
            (2 / ENNReal.ofReal |h|)) hu_seq_l2_tendsto' (Or.inr h_const_ne_top)
      simpa using h
    rw [show (fun n => eLpNorm (fun x =>
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n) x -
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart x) 2
        (volume : Measure EuclN)) = _ from funext h_eLp_eq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_const_tendsto
      ?_ ?_
    · refine Filter.Eventually.of_forall (fun n => ?_)
      exact zero_le
    · exact Filter.Eventually.of_forall h_bound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_univ_tendsto
    ?_ ?_
  · refine Filter.Eventually.of_forall (fun n => ?_)
    exact zero_le
  · refine Filter.Eventually.of_forall (fun n => ?_)
    exact MeasureTheory.eLpNorm_mono_measure
      (fun x =>
        nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n) x -
        nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart x)
      Measure.restrict_le_self

end SubstitutionDischargeSmoothApprox
end Sobolev
end Analysis
end DifferentialGeometry
