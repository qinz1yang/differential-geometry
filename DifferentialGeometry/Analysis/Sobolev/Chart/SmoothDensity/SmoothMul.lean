import Mathlib.Analysis.Calculus.ContDiff.Basic
import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Basic
import DifferentialGeometry.Analysis.Sobolev.Approximation.Density.Preliminaries
import DifferentialGeometry.Analysis.Sobolev.Approximation.Density.Smooth
import DifferentialGeometry.Analysis.Sobolev.Chart.AtlasNorm.Atlas
import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.Completeness
import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.CompletenessLp
import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartBound
import DifferentialGeometry.Analysis.Sobolev.Chart.Defs
import DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.ChartSobolevDensity
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.Basic
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Multiply
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Equivalence.Basic
import DifferentialGeometry.Analysis.Sobolev.Tools.StrictStrongSupport
import DifferentialGeometry.External.DeGiorgi.BallExtension.RoughInput
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Coordinates.Fields.Scalar
import DifferentialGeometry.Geometry.Metric.Comparison.BallMonotonicity
import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
import DifferentialGeometry.Analysis.Multilinear.Curry.Basic
import DifferentialGeometry.Analysis.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Geometry.TensorField.Product.Basis
import DifferentialGeometry.Geometry.Coordinates.Chart.Extension
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

lemma exists_chart_cutoff_M
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] (α : M) :
    ∃ b : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ b ∧
      Set.range b ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
        I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ), b x = 1) ∧
      tsupport b ⊆ (chartAt H α).source := by
  classical
  obtain ⟨K, hK_compact, hK_chart, h_tsupp_in_int_K⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.exists_compact_neighborhood_of_tsupport_pou
      (I := I) (M := M) α
  obtain ⟨η, hη_smooth, hη_range, _hη_support, hη_one_on_tsupp, hη_tsupport_in_K⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.exists_manifold_cutoff_one_on_tsupport_pou
      (I := I) (M := M) α hK_compact h_tsupp_in_int_K
  refine ⟨η, hη_smooth, hη_range, hη_one_on_tsupp, ?_⟩
  exact hη_tsupport_in_K.trans hK_chart

def smoothExtensionScalar (α : M) (f : M → ℝ) : EuclN → ℝ := by
  classical
  exact fun y =>
    if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
      f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    else 0

private noncomputable def smoothExtensionChart [I.Boundaryless] (α : M) :
    OpenPartialHomeomorph M EuclN :=
  (DifferentialGeometry.PartialDiffeomorph.extChartAt I ∞ α).toOpenPartialHomeomorph.trans
    (toEuclidean (E := E)).toHomeomorph.toOpenPartialHomeomorph

private lemma smoothExtensionChart_source [I.Boundaryless] (α : M) :
    (smoothExtensionChart (I := I) α).source = (chartAt H α).source := by
  simp [smoothExtensionChart]

private lemma smoothExtensionChart_target [I.Boundaryless] (α : M) :
    (smoothExtensionChart (I := I) α).target =
      chartTargetEuclid (I := I) (M := M) α := by
  rw [chartTargetEuclid_eq_preimage_symm]
  simp [smoothExtensionChart]

private lemma smoothExtensionChart_symm_apply [I.Boundaryless] (α : M) (y : EuclN) :
    (smoothExtensionChart (I := I) α).symm y =
      (extChartAt I α).symm ((toEuclidean (E := E)).symm y) := by
  simp only [smoothExtensionChart]
  rw [OpenPartialHomeomorph.coe_trans_symm]
  rfl

private lemma smoothExtensionChart_contMDiffOn_symm [I.Boundaryless] (α : M) :
    ContMDiffOn (modelWithCornersSelf ℝ EuclN) I ∞
      (smoothExtensionChart (I := I) α).symm
      (smoothExtensionChart (I := I) α).target := by
  classical
  let L : OpenPartialHomeomorph E EuclN :=
    (toEuclidean (E := E)).toHomeomorph.toOpenPartialHomeomorph
  have hL : ContMDiffOn (modelWithCornersSelf ℝ EuclN)
      (modelWithCornersSelf ℝ E) ∞ (L.symm) Set.univ :=
    (ContinuousLinearEquiv.contDiff (toEuclidean (E := E)).symm).contMDiff.contMDiffOn
  have hmaps : MapsTo L.symm (smoothExtensionChart (I := I) α).target
      (extChartAt I α).target := by
    intro y hy
    rw [smoothExtensionChart_target] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    have hyz : L.symm y = z := by
      rw [← hzy]
      simp [L]
    simpa [hyz] using hz
  have hcomp := (contMDiffOn_extChartAt_symm (I := I) α).comp
    (hL.mono (Set.subset_univ _)) hmaps
  have hsymm : (smoothExtensionChart (I := I) α).symm =
      (extChartAt I α).symm ∘ (toEuclidean (E := E)).symm := by
    funext y
    exact smoothExtensionChart_symm_apply (I := I) α y
  rw [hsymm]
  simpa [L, extChartAt_coe_symm] using hcomp

private theorem exists_contDiff_compactSupport_smoothExtensionScalar
    [CompactSpace M] [I.Boundaryless]
    (α : M) {f : M → ℝ} (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∃ g : EuclN → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ k, ∃ C, 0 ≤ C ∧ ∀ j ≤ k, ∀ y : EuclN,
        ‖iteratedFDeriv ℝ j g y‖ ≤ C) ∧ g = smoothExtensionScalar (I := I) (M := M) α f := by
  classical
  have hf_compact : HasCompactSupport f := (isClosed_tsupport f).isCompact
  have hs_ext : tsupport f ⊆ (smoothExtensionChart (I := I) α).source := by
    rw [smoothExtensionChart_source]
    exact hf_support
  obtain ⟨g, hg_smooth, hg_compact, hg_on, hg_off, hg_bound⟩ :=
    Geometry.exists_contDiff_compactSupport_chartExtension
      (I := I) (M := M) (G := EuclN)
      (e := smoothExtensionChart (I := I) α)
      (smoothExtensionChart_contMDiffOn_symm (I := I) (M := M) α)
      hf hf_compact hs_ext
  have hg_eq : g = smoothExtensionScalar (I := I) (M := M) α f := by
    funext y
    by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
    · have hyt : y ∈ (smoothExtensionChart (I := I) α).target := by
        rwa [smoothExtensionChart_target]
      rw [hg_on y hyt]
      rw [chartTargetEuclid_eq_preimage_symm] at hy
      have hpre : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
        simpa only [Set.mem_preimage] using hy
      change f ((smoothExtensionChart (I := I) α).symm y) =
        (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
          f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) else 0)
      rw [smoothExtensionChart_symm_apply, ite_eq_left hpre]
    · have hyt : y ∉ (smoothExtensionChart (I := I) α).target := by
        rwa [smoothExtensionChart_target]
      rw [hg_off y hyt]
      rw [chartTargetEuclid_eq_preimage_symm] at hy
      have hpre : (toEuclidean (E := E)).symm y ∉ (extChartAt I α).target := by
        simpa only [Set.mem_preimage] using hy
      change 0 = (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
        f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) else 0)
      rw [ite_eq_right hpre]
  exact ⟨g, hg_smooth, hg_compact, hg_bound, hg_eq⟩

omit [IsManifold I ∞ M] in
private lemma smoothExtensionScalar_apply_of_mem_target
    (α : M) (f : M → ℝ) {y : EuclN}
    (hy : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target) :
    smoothExtensionScalar (I := I) (M := M) α f y =
      f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
      f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    else 0) = f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
  rw [ite_eq_left hy]

omit [IsManifold I ∞ M] in
private lemma smoothExtensionScalar_apply_of_notMem_target
    (α : M) (f : M → ℝ) {y : EuclN}
    (hy : (toEuclidean (E := E)).symm y ∉ (extChartAt I α).target) :
    smoothExtensionScalar (I := I) (M := M) α f y = 0 := by
  classical
  change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
      f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    else 0) = 0
  rw [ite_eq_right hy]

omit [IsManifold I ∞ M] in
private lemma smoothExtensionScalar_apply_of_mem_chartTargetEuclid
    (α : M) (f : M → ℝ) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    smoothExtensionScalar (I := I) (M := M) α f y =
      f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  apply smoothExtensionScalar_apply_of_mem_target
  rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
  exact hy

omit [IsManifold I ∞ M] in
private lemma smoothExtensionScalar_apply_of_notMem_chartTargetEuclid
    (α : M) (f : M → ℝ) {y : EuclN}
    (hy : y ∉ chartTargetEuclid (I := I) (M := M) α) :
    smoothExtensionScalar (I := I) (M := M) α f y = 0 := by
  apply smoothExtensionScalar_apply_of_notMem_target
  rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
  exact hy

lemma contDiff_smoothExtensionScalar
    [CompactSpace M] [I.Boundaryless]
    (α : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ContDiff ℝ ∞ (smoothExtensionScalar (I := I) (M := M) α f) := by
  obtain ⟨F, hF_smooth, _hF_compact, _hF_bound, hF_eq⟩ :=
    exists_contDiff_compactSupport_smoothExtensionScalar
      (I := I) (M := M) α hf hf_support
  simpa [hF_eq] using hF_smooth

lemma smoothExtensionScalar_iteratedFDeriv_bound
    [CompactSpace M] [I.Boundaryless]
    (α : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ k, ∀ y : EuclN,
      ‖iteratedFDeriv ℝ j (smoothExtensionScalar (I := I) (M := M) α f) y‖ ≤ C := by
  obtain ⟨F, _hF_smooth, _hF_compact, hF_bound, hF_eq⟩ :=
    exists_contDiff_compactSupport_smoothExtensionScalar
      (I := I) (M := M) α hf hf_support
  simpa [hF_eq] using hF_bound k

lemma chartPushed_mul_eq_smoothExtension_mul_chartPushed
    [T2Space M] [SigmaCompactSpace M]
    (α : M) {b φ u : M → ℝ}
    (hb_one : ∀ x ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
      I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ), b x = 1)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
        (fun x => φ x * u x) y =
      smoothExtensionScalar (I := I) (M := M) α (fun x => b x * φ x) y *
        chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y := by
  classical
  set x : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hx_def
  have hLHS :
      chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
        (fun x => φ x * u x) y =
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * (φ x * u x) := rfl
  have hRHS1 : smoothExtensionScalar (I := I) (M := M) α (fun x => b x * φ x) y =
      b x * φ x := by
    rw [smoothExtensionScalar_apply_of_mem_chartTargetEuclid (I := I) (M := M) α
      (fun x => b x * φ x) hy]
  have hRHS2 : chartPushed (I := I) (M := M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y =
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) x * u x := rfl
  rw [hLHS, hRHS1, hRHS2]
  by_cases hρ : (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
    : C^∞⟮I, M; ℝ⟯) x = 0
  · rw [hρ]; ring
  · have hx_support : x ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
        I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
      subset_tsupport _ (Function.mem_support.mpr hρ)
    have hb_x : b x = 1 := hb_one x hx_support
    rw [hb_x]; ring

theorem MemWkpChart_smooth_mul
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (φ : C^∞⟮I, M; ℝ⟯) {u : M → ℝ}
    (hu : MemWkpChart (I := I) (M := M) k p u) :
    MemWkpChart (I := I) (M := M) k p (fun x => (φ : M → ℝ) x * u x) := by
  classical
  intro α
  obtain ⟨b, hb_smooth, _, hb_one_on_tsupp, hb_support⟩ :=
    exists_chart_cutoff_M (I := I) (M := M) α
  have hbφ_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => b x * (φ : M → ℝ) x) :=
    hb_smooth.mul φ.contMDiff
  have hbφ_support : tsupport (fun x : M => b x * (φ : M → ℝ) x) ⊆ (chartAt H α).source := by
    have h_eq : (fun x : M => b x * (φ : M → ℝ) x) = (fun x : M => b x • (φ : M → ℝ) x) := by
      funext x; rfl
    rw [h_eq]
    refine (tsupport_smul_subset_left (f := b) (g := (φ : M → ℝ))).trans hb_support
  obtain ⟨C, hC_nn, hC_bound⟩ :=
    smoothExtensionScalar_iteratedFDeriv_bound
      (I := I) (M := M) α hbφ_smooth hbφ_support k
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  set Λ : EuclN → ℝ := smoothExtensionScalar (I := I) (M := M) α
    (fun x : M => b x * (φ : M → ℝ) x) with hΛ_def
  have hΛ_smooth : ContDiff ℝ ∞ Λ := by
    rw [hΛ_def]
    exact contDiff_smoothExtensionScalar (I := I) (M := M) α hbφ_smooth hbφ_support
  have hΛ_smooth_top : ContDiff ℝ (⊤ : ℕ∞) Λ := hΛ_smooth
  have h_factorize :
      (fun y : EuclN => chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α
        (fun x => (φ : M → ℝ) x * u x) y)
        =ᵐ[volume.restrict Ω]
      (fun y : EuclN => Λ y *
        chartPushed (I := I) (M := M)
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y) := by
    refine (MeasureTheory.ae_restrict_iff' (chartTargetEuclid_measurableSet
      (I := I) (M := M) α)).mpr ?_
    refine Filter.Eventually.of_forall (fun y hy => ?_)
    rw [hΛ_def]
    exact chartPushed_mul_eq_smoothExtension_mul_chartPushed
      (I := I) (M := M) (α := α) (b := b) (φ := (φ : M → ℝ)) (u := u)
      hb_one_on_tsupp hy
  have hΛ_bound :
      ∀ j ≤ k, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ j Λ y‖ ≤ C := fun j hj y _ =>
    hC_bound j hj y
  have hu_α : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k p
      (chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u) Ω := hu α
  have h_mem :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) k p
        (fun y : EuclN => Λ y *
          chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u y) Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.smul_smooth_bounded
      (d := Module.finrank ℝ E) k hp hΩ_open hΛ_smooth_top hΛ_bound hu_α
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
    (d := Module.finrank ℝ E) hp hΩ_open h_factorize.symm).mp h_mem

end Chart
end Sobolev
end Analysis
end DifferentialGeometry

end
