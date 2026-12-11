module

public import DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison

public section

section

open MeasureTheory Set Filter Topology Bundle Manifold
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Geometry.Coordinates.Frame
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [IsManifold I ∞ M] in
lemma isCompact_chartImage_tsupport (α : M) {f : M → ℝ}
    (hfc : HasCompactSupport f) (hsupp : tsupport f ⊆ (chartAt H α).source) :
    IsCompact ((toEuclidean (E := E)) '' ((extChartAt I α) '' tsupport f)) := by
  have hsub_target : tsupport f ⊆ (extChartAt I α).source := by
    intro x hx
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact hsupp hx
  have h2 : IsCompact ((extChartAt I α) '' tsupport f) :=
    hfc.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (I := I) α).mono hsub_target)
  exact h2.image (toEuclidean (E := E)).continuous

omit [IsManifold I ∞ M] in
lemma chartPushedRaw_eq_zero_of_notMem_chartImage_tsupport (α : M) {f : M → ℝ}
    {z : EuclN}
    (hz : z ∉ (toEuclidean (E := E)) '' ((extChartAt I α) '' tsupport f)) :
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α f z = 0 := by
  classical
  by_cases hzt : z ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α f hzt]
    by_contra hne
    rcases hzt with ⟨w, hw, hwz⟩
    have hw_eq : (toEuclidean (E := E)).symm z = w := by
      rw [← hwz]
      exact (toEuclidean (E := E)).symm_apply_apply w
    have hx : (extChartAt I α).symm ((toEuclidean (E := E)).symm z) ∈ tsupport f := by
      refine subset_tsupport f ?_
      simpa [Function.mem_support] using hne
    refine hz ⟨w, ⟨(extChartAt I α).symm w, ?_, ?_⟩, hwz⟩
    · rw [hw_eq] at hx
      exact hx
    · exact (extChartAt I α).right_inv hw
  · exact Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) α f hzt

omit [IsManifold I ∞ M] in
theorem hasCompactSupport_chartPushedRaw_of_tsupport_subset (α : M) {f : M → ℝ}
    (hfc : HasCompactSupport f) (hsupp : tsupport f ⊆ (chartAt H α).source) :
    HasCompactSupport (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α f) := by
  have hK := isCompact_chartImage_tsupport (I := I) (M := M) α hfc hsupp
  refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal ?_ hK.isClosed
  intro z hz
  by_contra hzK
  exact (Function.mem_support.mp hz)
    (chartPushedRaw_eq_zero_of_notMem_chartImage_tsupport (I := I) (M := M) α hzK)

theorem contMDiff_chartPushedRaw_of_tsupport_subset [I.Boundaryless] (α : M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ (chartAt H α).source) :
    ContMDiff 𝓘(ℝ, EuclN) 𝓘(ℝ, ℝ) ∞ (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α f) ∧
      HasCompactSupport (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α f) := by
  classical
  have htarget_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  set K : Set EuclN := (toEuclidean (E := E)) '' ((extChartAt I α) '' tsupport f) with hK_def
  have hK_compact : IsCompact K :=
    isCompact_chartImage_tsupport (I := I) (M := M) α hfc hsupp
  have hK_subset : K ⊆ chartTargetEuclid (I := I) (M := M) α := by
    intro z hz
    rcases hz with ⟨w, hw, hwz⟩
    rcases hw with ⟨x, hx, rfl⟩
    refine ⟨extChartAt I α x, (extChartAt I α).map_source ?_, hwz⟩
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact hsupp hx
  set F : EuclN → ℝ :=
    fun z => f ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) with hF_def
  have hF_contDiffOn : ContDiffOn ℝ ∞ F (chartTargetEuclid (I := I) (M := M) α) := by
    have h_inner : ContMDiff 𝓘(ℝ, EuclN) 𝓘(ℝ, E) ∞
        (fun z : EuclN => (toEuclidean (E := E)).symm z) :=
      (contMDiff_iff_contDiff (n := (⊤ : ℕ∞))).mpr
        (ContinuousLinearEquiv.contDiff (toEuclidean (E := E)).symm)
    have h_outer : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm (extChartAt I α).target :=
      contMDiffOn_extChartAt_symm (I := I) α
    have hmaps : MapsTo (fun z : EuclN => (toEuclidean (E := E)).symm z)
        (chartTargetEuclid (I := I) (M := M) α) (extChartAt I α).target := by
      intro z hz
      rcases hz with ⟨w, hw, hwz⟩
      have h_eq : (toEuclidean (E := E)).symm z = w := by
        rw [← hwz]
        exact (toEuclidean (E := E)).symm_apply_apply w
      simpa [h_eq] using hw
    have h_symm : ContMDiffOn 𝓘(ℝ, EuclN) I ∞
        (fun z : EuclN => (extChartAt I α).symm ((toEuclidean (E := E)).symm z))
        (chartTargetEuclid (I := I) (M := M) α) :=
      h_outer.comp h_inner.contMDiffOn hmaps
    have hcomp := hf.comp_contMDiffOn h_symm
    exact (contMDiffOn_iff_contDiffOn).mp hcomp
  have hzero : ∀ z ∉ K, Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α f z = 0 :=
    fun z hz => chartPushedRaw_eq_zero_of_notMem_chartImage_tsupport (I := I) (M := M) α hz
  have hsmooth : ContMDiff 𝓘(ℝ, EuclN) 𝓘(ℝ, ℝ) ∞ (Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α f) := by
    rw [contMDiff_iff_contDiff]
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzt : z ∈ chartTargetEuclid (I := I) (M := M) α
    · have hAt : ContDiffAt ℝ ∞ F z :=
        (hF_contDiffOn z hzt).contDiffAt (htarget_open.mem_nhds hzt)
      refine hAt.congr_of_eventuallyEq ?_
      filter_upwards [htarget_open.mem_nhds hzt] with z' hz'
      exact Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α f hz'
    · have hzK : z ∉ K := fun h => hzt (hK_subset h)
      have hcompl : IsOpen Kᶜ := hK_compact.isClosed.isOpen_compl
      refine ContDiffAt.congr_of_eventuallyEq
        (f := fun _ : EuclN => (0 : ℝ)) contDiffAt_const ?_
      filter_upwards [hcompl.mem_nhds hzK] with z' hz'
      exact hzero z' hz'
  exact ⟨hsmooth, hasCompactSupport_chartPushedRaw_of_tsupport_subset (I := I) (M := M) α hfc hsupp⟩

end Calculus
end Analysis
end DifferentialGeometry
