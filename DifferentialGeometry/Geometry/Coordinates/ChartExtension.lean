module

public import DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
public import DifferentialGeometry.Geometry.Coordinates.Chart.Extension
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart
public import Mathlib.Topology.UniformSpace.Uniformizable
public import DifferentialGeometry.Analysis.Sobolev.Manifold.Algebra.SmoothExtension.Defs

@[expose] public section

noncomputable section

open Bundle Manifold Set Topology Function MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

namespace Analysis
namespace Sobolev
namespace Chart


end Chart
end Sobolev
end Analysis

open Analysis.Sobolev.Chart

private noncomputable def euclideanChart [I.Boundaryless] (α : M) :
    OpenPartialHomeomorph M EuclN :=
  (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.extChartAt I ∞ α).toOpenPartialHomeomorph.trans
    (toEuclidean (E := E)).toHomeomorph.toOpenPartialHomeomorph

private lemma euclideanChart_source [I.Boundaryless] (α : M) :
    (euclideanChart (I := I) α).source = (chartAt H α).source := by
  simp [euclideanChart]

private lemma euclideanChart_target [I.Boundaryless] (α : M) :
    (euclideanChart (I := I) α).target =
      chartTargetEuclid (I := I) (M := M) α := by
  rw [Analysis.Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm]
  simp [euclideanChart]

private lemma euclideanChart_symm_apply [I.Boundaryless] (α : M) (y : EuclN) :
    (euclideanChart (I := I) α).symm y =
      (extChartAt I α).symm ((toEuclidean (E := E)).symm y) := by
  simp only [euclideanChart]
  rw [OpenPartialHomeomorph.coe_trans_symm]
  rfl

private lemma euclideanChart_contMDiffOn_symm [I.Boundaryless] (α : M) :
    ContMDiffOn (modelWithCornersSelf ℝ EuclN) I ∞
      (euclideanChart (I := I) α).symm
      (euclideanChart (I := I) α).target := by
  classical
  let L : OpenPartialHomeomorph E EuclN :=
    (toEuclidean (E := E)).toHomeomorph.toOpenPartialHomeomorph
  have hL : ContMDiffOn (modelWithCornersSelf ℝ EuclN)
      (modelWithCornersSelf ℝ E) ∞ (L.symm) Set.univ :=
    (ContinuousLinearEquiv.contDiff (toEuclidean (E := E)).symm).contMDiff.contMDiffOn
  have hmaps : MapsTo L.symm (euclideanChart (I := I) α).target
      (extChartAt I α).target := by
    intro y hy
    rw [euclideanChart_target] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    have hyz : L.symm y = z := by
      rw [← hzy]
      simp [L]
    simpa [hyz] using hz
  have hcomp := (contMDiffOn_extChartAt_symm (I := I) α).comp
    (hL.mono (Set.subset_univ _)) hmaps
  have hsymm : (euclideanChart (I := I) α).symm =
      (extChartAt I α).symm ∘ (toEuclidean (E := E)).symm := by
    funext y
    exact euclideanChart_symm_apply (I := I) α y
  rw [hsymm]
  simpa [L, extChartAt_coe_symm] using hcomp

omit [IsManifold I ∞ M] in
private lemma chartTargetEuclid_mem_target {α : M} {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
  simp only [chartTargetEuclid, Set.mem_image] at hy
  obtain ⟨z, hz, hzy⟩ := hy
  rwa [← hzy, (toEuclidean (E := E)).symm_apply_apply]

omit [IsManifold I ∞ M] in
private lemma not_mem_chartTargetEuclid_not_mem_target {α : M} {y : EuclN}
    (hy : y ∉ chartTargetEuclid (I := I) (M := M) α) :
    (toEuclidean (E := E)).symm y ∉ (extChartAt I α).target := by
  intro hz
  exact hy ⟨(toEuclidean (E := E)).symm y, hz,
    (toEuclidean (E := E)).apply_symm_apply y⟩

omit [IsManifold I ∞ M] in
private lemma chartSmoothExt_eq_zero_off_image_tsupport
    (α : M) {f : M → ℝ} {y : EuclN}
    (hy_off : y ∉ (toEuclidean (E := E)) ''
      ((extChartAt I α) '' (tsupport f))) :
    Analysis.Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α f y = 0 := by
  classical
  change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
      f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    else 0) = 0
  by_cases hpre : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target
  · rw [ite_eq_left hpre]
    by_contra hne
    apply hy_off
    refine ⟨(toEuclidean (E := E)).symm y,
      ⟨(extChartAt I α).symm ((toEuclidean (E := E)).symm y), ?_, ?_⟩, ?_⟩
    · exact subset_tsupport _ (Function.mem_support.mpr hne)
    · exact (extChartAt I α).right_inv hpre
    · exact (toEuclidean (E := E)).apply_symm_apply y
  · rw [ite_eq_right hpre]

omit [IsManifold I ∞ M] in
theorem chartSmoothExt_hasCompactSupport_of_isCompact_tsupport
    (α : M) {f : M → ℝ}
    (hs : tsupport f ⊆ (chartAt H α).source)
    (hc : IsCompact (tsupport f)) :
    HasCompactSupport (Analysis.Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α f) := by
  classical
  let K : Set EuclN :=
    (toEuclidean (E := E)) '' ((extChartAt I α) '' (tsupport f))
  have hK : IsCompact K := by
    have hsub : tsupport f ⊆ (extChartAt I α).source := by
      intro x hx
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
        (I := I) (M := M)]
      exact hs hx
    have hcont : ContinuousOn (extChartAt I α) (tsupport f) :=
      (continuousOn_extChartAt α).mono hsub
    exact (hc.image_of_continuousOn hcont).image (toEuclidean (E := E)).continuous
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro y hy
  by_contra hyK
  exact hy (chartSmoothExt_eq_zero_off_image_tsupport
    (I := I) (M := M) α (f := f) hyK)

omit [IsManifold I ∞ M] in
theorem chartSmoothExt_eventuallyEq_formula
    (α : M) (f : M → ℝ) :
    Analysis.Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α f =ᵐ[volume.restrict
      (chartTargetEuclid (I := I) (M := M) α)]
      (fun y => f ((extChartAt I α).symm
        ((toEuclidean (E := E)).symm y))) := by
  classical
  refine (MeasureTheory.ae_restrict_iff' (Analysis.Integration.Measure.Chart.chartTargetEuclid_measurableSet
    (I := I) (M := M) α)).mpr ?_
  refine Filter.Eventually.of_forall ?_
  intro y hy
  have hpre := chartTargetEuclid_mem_target (I := I) (M := M) hy
  change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
      f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    else 0) = f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
  rw [ite_eq_left hpre]

theorem chartSmoothExt_contDiff_hasCompactSupport_of_tsupport_subset
    [I.Boundaryless] (α : M) {f : M → ℝ}
    (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ f)
    (hs : tsupport f ⊆ (chartAt H α).source)
    (hc : IsCompact (tsupport f)) :
    ContDiff ℝ ∞ (Analysis.Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α f) ∧
      HasCompactSupport (Analysis.Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α f) ∧
      Analysis.Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α f =ᵐ[volume.restrict
        (chartTargetEuclid (I := I) (M := M) α)]
        (fun y => f ((extChartAt I α).symm
          ((toEuclidean (E := E)).symm y))) := by
  classical
  have hs_ext : tsupport f ⊆ (euclideanChart (I := I) α).source := by
    rw [euclideanChart_source]
    exact hs
  obtain ⟨F, hF_smooth, _hF_compact, hF_on, hF_off, _hF_bound⟩ :=
    Geometry.exists_contDiff_compactSupport_chartExtension
      (I := I) (M := M) (G := EuclN) (e := euclideanChart (I := I) α)
      (euclideanChart_contMDiffOn_symm (I := I) (M := M) α) hf hc hs_ext
  have h_eq : Analysis.Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α f = F := by
    funext y
    by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
    · have hyt : y ∈ (euclideanChart (I := I) α).target := by
        rwa [euclideanChart_target]
      rw [hF_on y hyt]
      have hpre := chartTargetEuclid_mem_target (I := I) (M := M) hy
      change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
        f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) else 0) =
        f ((euclideanChart (I := I) α).symm y)
      rw [ite_eq_left hpre, euclideanChart_symm_apply]
    · have hyt : y ∉ (euclideanChart (I := I) α).target := by
        rwa [euclideanChart_target]
      rw [hF_off y hyt]
      have hpre := not_mem_chartTargetEuclid_not_mem_target (I := I) (M := M) hy
      change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
        f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) else 0) = 0
      rw [ite_eq_right hpre]
  constructor
  · rw [h_eq]
    exact hF_smooth
  constructor
  · exact chartSmoothExt_hasCompactSupport_of_isCompact_tsupport
      (I := I) (M := M) α hs hc
  · exact chartSmoothExt_eventuallyEq_formula (I := I) (M := M) α f

end DifferentialGeometry

end
