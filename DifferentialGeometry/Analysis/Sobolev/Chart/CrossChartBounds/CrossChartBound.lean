module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.ChainRule.CompactExtension
public import DifferentialGeometry.Analysis.Sobolev.Tools.StrictStrongSupport
public import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.ChartPullbackSmooth

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def crossChartCompact
    [T2Space M] [SigmaCompactSpace M] (γ α : M) : Set M :=
  tsupport
    ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) :
      M → ℝ) ∩
  tsupport
    ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) :
      M → ℝ)

lemma crossChartCompact_subset_chartAt_source_γ
    [T2Space M] [SigmaCompactSpace M] (γ α : M) :
    crossChartCompact (I := I) (M := M) γ α ⊆ (chartAt H γ).source := by
  intro x hx
  exact DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M γ hx.1

lemma crossChartCompact_subset_chartAt_source_α
    [T2Space M] [SigmaCompactSpace M] (γ α : M) :
    crossChartCompact (I := I) (M := M) γ α ⊆ (chartAt H α).source := by
  intro x hx
  exact DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M α hx.2

lemma crossChartCompact_isCompact
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] (γ α : M) :
    IsCompact (crossChartCompact (I := I) (M := M) γ α) :=
  (IsClosed.inter (isClosed_tsupport _) (isClosed_tsupport _)).isCompact


lemma chartTransitionEuclid_det_fderiv_ne_zero_of_mem
    [I.Boundaryless] (γ α : M) {y : EuclN}
    (hy : y ∈ chartOverlapEuclid (I := I) (M := M) γ α) :
    (fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y).det ≠ 0 := by
  have hT_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (chartTransitionEuclid (I := I) (M := M) γ α)
      (chartOverlapEuclid (I := I) (M := M) γ α) :=
    chartTransitionEuclid_contDiffOn_overlap (I := I) (M := M) γ α
  have hS_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (chartTransitionEuclid (I := I) (M := M) α γ)
      (chartOverlapEuclid (I := I) (M := M) α γ) :=
    chartTransitionEuclid_contDiffOn_overlap (I := I) (M := M) α γ
  have hTU : Set.MapsTo (chartTransitionEuclid (I := I) (M := M) γ α)
      (chartOverlapEuclid (I := I) (M := M) γ α)
      (chartOverlapEuclid (I := I) (M := M) α γ) :=
    fun x hx => chartTransitionEuclid_mapsTo_overlap (I := I) (M := M) γ α hx
  have hTx_open : chartTransitionEuclid (I := I) (M := M) γ α y ∈
      chartOverlapEuclid (I := I) (M := M) α γ := hTU hy
  have hTdiff : DifferentiableAt ℝ (chartTransitionEuclid (I := I) (M := M) γ α) y :=
    (hT_smooth.differentiableOn (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0) y hy).differentiableAt
      ((chartOverlapEuclid_isOpen (I := I) (M := M) γ α).mem_nhds hy)
  have hSdiff : DifferentiableAt ℝ (chartTransitionEuclid (I := I) (M := M) α γ)
      (chartTransitionEuclid (I := I) (M := M) γ α y) :=
    (hS_smooth.differentiableOn (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0) _ hTx_open).differentiableAt
      ((chartOverlapEuclid_isOpen (I := I) (M := M) α γ).mem_nhds hTx_open)
  have hleft : (fun z => chartTransitionEuclid (I := I) (M := M) α γ
      (chartTransitionEuclid (I := I) (M := M) γ α z))
      =ᶠ[𝓝 y] (fun z => z) := by
    refine Filter.eventually_of_mem
      ((chartOverlapEuclid_isOpen (I := I) (M := M) γ α).mem_nhds hy) ?_
    intro z hz
    exact chartTransitionEuclid_left_inv (I := I) (M := M) γ α hz
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.det_ne_zero_of_eventually_left_inverse
    hTdiff hSdiff hleft

theorem exists_cross_chart_diffeomorph
    [I.Boundaryless] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (γ α : M) :
    ∃ (Ω_γα Ω_αγ : Set EuclN)
      (_hΩ_γα : IsOpen Ω_γα) (_hΩ_αγ : IsOpen Ω_αγ),
      ((toEuclidean : E ≃L[ℝ] _) ∘ extChartAt I γ) ''
          (crossChartCompact (I := I) (M := M) γ α) ⊆ Ω_γα ∧
      ∃ (Φ : DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.TransitionDiffeo.SmoothDiffeoBoundedAtOrder
          (Module.finrank ℝ E) Ω_γα Ω_αγ 1),
        ∀ x ∈ crossChartCompact (I := I) (M := M) γ α,
          Φ.toFun ((toEuclidean ∘ extChartAt I γ) x) =
            (toEuclidean ∘ extChartAt I α) x := by
  classical
  let K_E : Set EuclN :=
    (fun x : M => (toEuclidean (E := E)) (extChartAt I γ x)) ''
      (crossChartCompact (I := I) (M := M) γ α)
  have hK_compact : IsCompact K_E :=
    Tools.chartImage_isCompact_of_compact_in_source (I := I) (M := M) γ
      (crossChartCompact_isCompact (I := I) (M := M) γ α)
      (crossChartCompact_subset_chartAt_source_γ (I := I) (M := M) γ α)
  have hK_source_γ : crossChartCompact (I := I) (M := M) γ α ⊆ (chartAt H γ).source :=
    crossChartCompact_subset_chartAt_source_γ (I := I) (M := M) γ α
  have hK_source_α : crossChartCompact (I := I) (M := M) γ α ⊆ (chartAt H α).source :=
    crossChartCompact_subset_chartAt_source_α (I := I) (M := M) γ α
  have hK_overlap : K_E ⊆ chartOverlapEuclid (I := I) (M := M) γ α :=
    kEuclid_subset_overlap (I := I) (M := M) γ α hK_source_γ hK_source_α
  have hT_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (chartTransitionEuclid (I := I) (M := M) γ α)
      (chartOverlapEuclid (I := I) (M := M) γ α) :=
    chartTransitionEuclid_contDiffOn_overlap (I := I) (M := M) γ α
  have hS_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (chartTransitionEuclid (I := I) (M := M) α γ)
      (chartOverlapEuclid (I := I) (M := M) α γ) :=
    chartTransitionEuclid_contDiffOn_overlap (I := I) (M := M) α γ
  have hTU : Set.MapsTo (chartTransitionEuclid (I := I) (M := M) γ α)
      (chartOverlapEuclid (I := I) (M := M) γ α)
      (chartOverlapEuclid (I := I) (M := M) α γ) :=
    fun x hx => chartTransitionEuclid_mapsTo_overlap (I := I) (M := M) γ α hx
  have hT_inj : Set.InjOn (chartTransitionEuclid (I := I) (M := M) γ α)
      (chartOverlapEuclid (I := I) (M := M) γ α) :=
    chartTransitionEuclid_injOn_overlap (I := I) (M := M) γ α
  have hlocal : ∀ x ∈ K_E,
      (fderiv ℝ (chartTransitionEuclid (I := I) (M := M) γ α) x).det ≠ 0 :=
    fun x hx => chartTransitionEuclid_det_fderiv_ne_zero_of_mem (I := I) (M := M) γ α (hK_overlap hx)
  obtain ⟨U0, V0, hU0_open, hV0_open, hK_U0, _hU0_U, _hK_V0, _hV0_V, Φ, hΦ_eq, _hΦ_eqK⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smoothDiffeoBoundedAtOrder_of_compact_localDiffeomorph
      (d := Module.finrank ℝ E) (k := 1) (U := chartOverlapEuclid (I := I) (M := M) γ α)
      (V := chartOverlapEuclid (I := I) (M := M) α γ)
      (chartOverlapEuclid_isOpen (I := I) (M := M) γ α) hT_smooth hTU
      hK_compact hK_overlap (hT_inj.mono hK_overlap) hlocal
  refine ⟨U0, V0, hU0_open, hV0_open, ?_, Φ, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hK_U0 ⟨z, hz, rfl⟩
  · intro z hz
    have hxU0 : (fun x : M => (toEuclidean (E := E)) (extChartAt I γ x)) z ∈ U0 :=
      hK_U0 ⟨z, hz, rfl⟩
    have h1 := hΦ_eq _ hxU0
    have h2 := chartTransitionEuclid_eq_chartα_image (I := I) (M := M) γ α (hK_source_γ hz)
    simpa [Function.comp_def] using h1.trans h2

theorem cross_chart_bound_empty
    [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M]
    (γ α : M)
    (hempty : crossChartCompact (I := I) (M := M) γ α = ∅)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {χ : EuclN → ℝ},
        ContDiff ℝ ⊤ χ →
        HasCompactSupport χ →
        tsupport χ ⊆
          (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) ''
            tsupport
              ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
                : C^∞⟮I, M; ℝ⟯) : M → ℝ) →
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 1 p
          (chartPushed (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) γ
            (chartPullback I α χ))
          (chartTargetEuclid (I := I) (M := M) γ) ≤
        ENNReal.ofReal K *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 p χ
            (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  refine ⟨1, one_pos, ?_⟩
  intro χ _hχ_smooth _hχ_compact hχ_support
  have h_pushed_zero : chartPushed (I := I) (M := M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) γ
      (chartPullback I α χ) =
      (fun _ : EuclN => (0 : ℝ)) := by
    funext y
    unfold chartPushed
    set z : M := (extChartAt I γ).symm ((toEuclidean (E := E)).symm y) with hz_def
    by_cases hρ_zero : (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M γ
        : C^∞⟮I, M; ℝ⟯) z = 0
    · rw [hρ_zero]; ring
    · have hz_in_support_γ : z ∈ tsupport
          ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M γ
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
        have h_in : z ∈ Function.support
            ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M γ
              : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
          simp only [Function.mem_support, ne_eq]; exact hρ_zero
        exact subset_tsupport _ h_in
      by_cases hpb_zero : chartPullback I α χ z = 0
      · rw [hpb_zero]; ring
      · exfalso
        have hz_chartα : z ∈ (chartAt H α).source := by
          by_contra hcontra
          apply hpb_zero
          exact chartPullback_apply_of_notMem (I := I) (M := M) α χ hcontra
        rw [chartPullback_apply_of_mem (I := I) (M := M) α χ hz_chartα] at hpb_zero
        have h_arg_in_tsupp : (toEuclidean (E := E)) (extChartAt I α z) ∈ tsupport χ := by
          have : (toEuclidean (E := E)) (extChartAt I α z) ∈ Function.support χ := by
            simp only [Function.mem_support, ne_eq]; exact hpb_zero
          exact subset_tsupport _ this
        have h_arg_in_chartα_image : (toEuclidean (E := E)) (extChartAt I α z) ∈
            (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) ''
              tsupport
                ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
                  : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
          hχ_support h_arg_in_tsupp
        obtain ⟨x', hx'_in_support_α, hx'_eq⟩ := h_arg_in_chartα_image
        have hx'_chartα : x' ∈ (chartAt H α).source :=
          DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M α
            hx'_in_support_α
        have h_eq_chart_α : extChartAt I α x' = extChartAt I α z := by
          have : (toEuclidean (E := E)) (extChartAt I α x') =
              (toEuclidean (E := E)) (extChartAt I α z) := hx'_eq
          exact (toEuclidean (E := E)).injective this
        have hz_eq_x' : z = x' := by
          have hz_extChart_source : z ∈ (extChartAt I α).source := by
            rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
              (I := I) (M := M)]
            exact hz_chartα
          have hx'_extChart_source : x' ∈ (extChartAt I α).source := by
            rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
              (I := I) (M := M)]
            exact hx'_chartα
          have h_inj := (extChartAt I α).injOn hx'_extChart_source hz_extChart_source
            h_eq_chart_α
          exact h_inj.symm
        have hz_in_support_α : z ∈ tsupport
            ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
              : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
          rw [hz_eq_x']; exact hx'_in_support_α
        have hz_in_K : z ∈ crossChartCompact (I := I) (M := M) γ α :=
          ⟨hz_in_support_γ, hz_in_support_α⟩
        rw [hempty] at hz_in_K
        exact Set.notMem_empty z hz_in_K
  rw [h_pushed_zero]
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_zero_fun_zero
    (d := Module.finrank ℝ E) hp_one
    (chartTargetEuclid_isOpen (I := I) (M := M) γ)]
  exact zero_le

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
