module

public import DifferentialGeometry.Analysis.Calculus.Matrix.Continuity
public import DifferentialGeometry.Geometry.Coordinates.ChartExtension

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem contDiff_chartSmoothExt_of_tsupport_subset_interior
    [CompactSpace M] (α : M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hsrc : tsupport f ⊆ (chartAt H α).source)
    (hint : tsupport f ⊆ I.interior M) :
    ContDiff ℝ ∞ (Chart.smoothExtensionScalar (I := I) (M := M) α f) := by
  classical
  set K : Set EuclN :=
    toEuclidean '' (extChartAt I α '' tsupport f) with hK_def
  have hf_compact : IsCompact (tsupport f) := (isClosed_tsupport f).isCompact
  have hsource_ext : tsupport f ⊆ (extChartAt I α).source := by
    intro x hx
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source]
    exact hsrc hx
  have hK_compact : IsCompact K := by
    have hcont : ContinuousOn (extChartAt I α) (tsupport f) :=
      (continuousOn_extChartAt α).mono hsource_ext
    exact (hf_compact.image_of_continuousOn hcont).image toEuclidean.continuous
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_interior : K ⊆ interior (chartTargetEuclid (I := I) (M := M) α) := by
    rintro y ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    have hzsrc : z ∈ (chartAt H α).source := hsrc hz
    have hzint : I.IsInteriorPoint z := hint hz
    have hextint : extChartAt I α z ∈ interior (extChartAt I α).target := by
      have h := (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (e := chartAt H α)
        (x := z) (by simp) (chart_mem_atlas H α) hzsrc).mp hzint
      simpa only [extChartAt] using h
    have hto : toEuclidean (E := E) (extChartAt I α z) ∈
        interior ((toEuclidean (E := E)).toHomeomorph '' (extChartAt I α).target) := by
      rw [← (toEuclidean (E := E)).toHomeomorph.image_interior]
      exact ⟨extChartAt I α z, hextint, rfl⟩
    simpa only [chartTargetEuclid, ContinuousLinearEquiv.coe_toHomeomorph] using hto
  have hformula : ContDiffOn ℝ ∞
      (fun y : EuclN => f ((extChartAt I α).symm (toEuclidean.symm y)))
      (chartTargetEuclid (I := I) (M := M) α) := by
    have hscalar : ContDiffOn ℝ ∞
        (fun y : E => f ((extChartAt I α).symm y)) (extChartAt I α).target :=
      DifferentialGeometry.Tensor.Coordinates.scalarOnE_contDiffOn (I := I) α hf
    have hto : ContDiff ℝ ∞ (toEuclidean.symm : EuclN → E) :=
      ContinuousLinearEquiv.contDiff _
    refine hscalar.comp hto.contDiffOn ?_
    rintro y ⟨z, hz, rfl⟩
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      using hz
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hyK : y ∈ K
  · have hyint : y ∈ interior (chartTargetEuclid (I := I) (M := M) α) :=
      hK_interior hyK
    have hyT : y ∈ chartTargetEuclid (I := I) (M := M) α := interior_subset hyint
    have hAt : ContDiffAt ℝ ∞
        (fun y : EuclN => f ((extChartAt I α).symm (toEuclidean.symm y))) y :=
      (hformula y hyT).contDiffAt
        (mem_of_superset (isOpen_interior.mem_nhds hyint) interior_subset)
    refine hAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.mem_nhds hyint] with z hz
    have hzT : toEuclidean.symm z ∈ (extChartAt I α).target := by
      have hz' : z ∈ toEuclidean '' (extChartAt I α).target := interior_subset hz
      rcases hz' with ⟨w, hw, hwz⟩
      rw [← hwz]
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hw
    simp only [Chart.smoothExtensionScalar, ite_eq_left hzT]
  · have hzero : (fun y : EuclN => Chart.smoothExtensionScalar (I := I) (M := M) α f y) =ᶠ[𝓝 y]
        fun _ => (0 : ℝ) := by
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hyK] with z hz
      by_cases hzT : toEuclidean.symm z ∈ (extChartAt I α).target
      · rw [Chart.smoothExtensionScalar, ite_eq_left hzT]
        by_contra hne
        apply hz
        let w : M := (extChartAt I α).symm (toEuclidean.symm z)
        have hw : w ∈ tsupport f := subset_tsupport _ (Function.mem_support.mpr hne)
        refine ⟨extChartAt I α w, ⟨w, hw, rfl⟩, ?_⟩
        rw [(extChartAt I α).right_inv hzT, ContinuousLinearEquiv.apply_symm_apply]
      · rw [Chart.smoothExtensionScalar, ite_eq_right hzT]
    exact ContDiffAt.congr_of_eventuallyEq contDiffAt_const hzero

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
