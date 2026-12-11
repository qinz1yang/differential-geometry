module

public import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.QuasiMeasurePreserving
public import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartBoundStrictMemWkpHigherOrder
public import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.ChartPullbackSmooth
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.CompositionBounds
public import DifferentialGeometry.Analysis.Sobolev.Tools.StrictStrongSupport

@[expose] public section

section CrossChartTransferBody

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal Nat BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma contMDiffOn_extChartSymm_toEuclideanSymm (α : M) :
    ContMDiffOn 𝓘(ℝ, EuclN) I ∞
      (fun y : EuclN => (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
      (chartTargetEuclid (I := I) (M := M) α) := by
  have h_inner_contDiff : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : EuclN => (toEuclidean (E := E)).symm y) :=
    (toEuclidean (E := E)).symm.contDiff
  have h_inner : ContMDiff 𝓘(ℝ, EuclN) 𝓘(ℝ, E) ∞
      (fun y : EuclN => (toEuclidean (E := E)).symm y) :=
    (contMDiff_iff_contDiff (n := (⊤ : ℕ∞))).mpr h_inner_contDiff
  have h_outer : ContMDiffOn 𝓘(ℝ, E) I ∞
      (extChartAt I α).symm (extChartAt I α).target :=
    contMDiffOn_extChartAt_symm (I := I) α
  have h_maps : MapsTo (fun y : EuclN => (toEuclidean (E := E)).symm y)
      (chartTargetEuclid (I := I) (M := M) α) (extChartAt I α).target := by
    intro y hy
    rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  exact h_outer.comp h_inner.contMDiffOn h_maps

def pouCoeffPushed
    (ρ : SmoothPartitionOfUnity M I M Set.univ) (β : M) : EuclN → ℝ :=
  Integration.Measure.Chart.chartPushedRaw I β (fun x => (ρ β : C^∞⟮I, M; ℝ⟯) x)

omit [IsManifold I ∞ M] in
theorem crossChart_pushed_eq_pou_mul_comp_on_overlap
    (ρ : SmoothPartitionOfUnity M I M Set.univ) (β α : M) (u : M → ℝ)
    {y : EuclN} (hy : y ∈ chartOverlapEuclid (I := I) (M := M) β α) :
    chartPushed (I := I) (M := M) ρ β u y =
      pouCoeffPushed (I := I) (M := M) ρ β y *
        Integration.Measure.Chart.chartPushedRaw I α u (chartTransitionEuclid (I := I) (M := M) β α y) := by
  classical
  rcases hy with ⟨z, ⟨x, hx_in, hxz⟩, hzy⟩
  have hx_β : x ∈ (chartAt H β).source := hx_in.1
  have hx_α : x ∈ (chartAt H α).source := hx_in.2
  have hy_eq : y = (toEuclidean (E := E)) (extChartAt I β x) := by rw [← hzy, ← hxz]
  have hx_β_ext : x ∈ (extChartAt I β).source := by
    rw [extChartAt_source (I := I)]; exact hx_β
  have h_symm_y : (extChartAt I β).symm ((toEuclidean (E := E)).symm y) = x := by
    rw [hy_eq, (toEuclidean (E := E)).symm_apply_apply, (extChartAt I β).left_inv hx_β_ext]
  have h_lhs : chartPushed (I := I) (M := M) ρ β u y =
      (ρ β : C^∞⟮I, M; ℝ⟯) x * u x := by
    unfold chartPushed
    rw [h_symm_y]
  have hy_target_β : y ∈ chartTargetEuclid (I := I) (M := M) β := by
    rw [hy_eq]
    exact ⟨extChartAt I β x, (extChartAt I β).map_source hx_β_ext, rfl⟩
  have h_pou : pouCoeffPushed (I := I) (M := M) ρ β y =
      (ρ β : C^∞⟮I, M; ℝ⟯) x := by
    unfold pouCoeffPushed
    rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target_β, h_symm_y]
  have h_T_eq : chartTransitionEuclid (I := I) (M := M) β α y =
      (toEuclidean (E := E)) (extChartAt I α x) := by
    rw [hy_eq]
    exact chartTransitionEuclid_eq_chartα_image (I := I) (M := M) β α hx_β
  have h_Ty_target_α : chartTransitionEuclid (I := I) (M := M) β α y ∈
      chartTargetEuclid (I := I) (M := M) α := by
    rw [h_T_eq]
    have hx_α_ext : x ∈ (extChartAt I α).source := by
      rw [extChartAt_source (I := I)]; exact hx_α
    exact ⟨extChartAt I α x, (extChartAt I α).map_source hx_α_ext, rfl⟩
  have h_comp : Integration.Measure.Chart.chartPushedRaw I α u (chartTransitionEuclid (I := I) (M := M) β α y) =
      u x := by
    rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α u h_Ty_target_α, h_T_eq,
      (toEuclidean (E := E)).symm_apply_apply]
    have hx_α_ext : x ∈ (extChartAt I α).source := by
      rw [extChartAt_source (I := I)]; exact hx_α
    rw [(extChartAt I α).left_inv hx_α_ext]
  rw [h_lhs, h_pou, h_comp]

lemma pouCoeffPushed_contDiffOn
    (ρ : SmoothPartitionOfUnity M I M Set.univ) (β : M) :
    ContDiffOn ℝ ∞ (pouCoeffPushed (I := I) (M := M) ρ β)
      (chartTargetEuclid (I := I) (M := M) β) := by
  classical
  set Φ : EuclN → ℝ := fun y =>
    (ρ β : C^∞⟮I, M; ℝ⟯) ((extChartAt I β).symm ((toEuclidean (E := E)).symm y))
    with hΦ_def
  have hEqOn : Set.EqOn (pouCoeffPushed (I := I) (M := M) ρ β) Φ
      (chartTargetEuclid (I := I) (M := M) β) := by
    intro y hy
    unfold pouCoeffPushed
    rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy]
  have h_chart_symm : ContMDiffOn 𝓘(ℝ, EuclN) I ∞
      (fun y : EuclN => (extChartAt I β).symm ((toEuclidean (E := E)).symm y))
      (chartTargetEuclid (I := I) (M := M) β) :=
    contMDiffOn_extChartSymm_toEuclideanSymm (I := I) (M := M) β
  have h_pou_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      ((ρ β : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
    (ρ β).contMDiff
  have h_comp : ContMDiffOn 𝓘(ℝ, EuclN) 𝓘(ℝ, ℝ) ∞ Φ
      (chartTargetEuclid (I := I) (M := M) β) := by
    intro y hy
    exact (h_pou_smooth _).comp_contMDiffWithinAt y (h_chart_symm y hy)
  have h_contDiffOn : ContDiffOn ℝ ∞ Φ (chartTargetEuclid (I := I) (M := M) β) :=
    (contMDiffOn_iff_contDiffOn).mp h_comp
  exact h_contDiffOn.congr hEqOn

theorem crossChart_transfer_bound
    [I.Boundaryless] (ρ : SmoothPartitionOfUnity M I M Set.univ) (β α : M) (k : ℕ)
    {K_M : Set M} (hK_compact : IsCompact K_M)
    (hK_β : K_M ⊆ (chartAt H β).source)
    (hK_α : K_M ⊆ (chartAt H α).source) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ u →
        ∀ j ∈ Finset.range (k + 1),
        ∀ x ∈ K_M,
          ‖iteratedFDeriv ℝ j (chartPushed (I := I) (M := M) ρ β u)
              ((toEuclidean (E := E)) (extChartAt I β x))‖ ≤
            C * ∑ i ∈ Finset.range (j + 1),
              ‖iteratedFDeriv ℝ i (Integration.Measure.Chart.chartPushedRaw I α u)
                (chartTransitionEuclid (I := I) (M := M) β α
                  ((toEuclidean (E := E)) (extChartAt I β x)))‖ := by
  classical
  set Ωβ : Set EuclN := chartOverlapEuclid (I := I) (M := M) β α with hΩβ_def
  have hΩβ_open : IsOpen Ωβ := chartOverlapEuclid_isOpen (I := I) (M := M) β α
  set Ωα : Set EuclN := chartOverlapEuclid (I := I) (M := M) α β with hΩα_def
  have hΩα_open : IsOpen Ωα := chartOverlapEuclid_isOpen (I := I) (M := M) α β
  set fβ : M → EuclN := fun x => (toEuclidean (E := E)) (extChartAt I β x) with hfβ_def
  have hK_E_compact : IsCompact (fβ '' K_M) :=
    Tools.chartImage_isCompact_of_compact_in_source (I := I) (M := M) β hK_compact hK_β
  have hK_E_sub : fβ '' K_M ⊆ Ωβ :=
    kEuclid_subset_overlap (I := I) (M := M) β α hK_β hK_α
  have hT_contDiffOn : ContDiffOn ℝ ∞
      (chartTransitionEuclid (I := I) (M := M) β α) Ωβ :=
    (chartTransitionEuclid_contDiffOn_overlap (I := I) (M := M) β α).of_le
      (by exact_mod_cast le_top)
  have hT_maps : MapsTo (chartTransitionEuclid (I := I) (M := M) β α) Ωβ Ωα :=
    fun y hy => chartTransitionEuclid_mapsTo_overlap (I := I) (M := M) β α hy
  have hrho : ContDiffOn ℝ ∞ (pouCoeffPushed (I := I) (M := M) ρ β) Ωβ :=
    (pouCoeffPushed_contDiffOn (I := I) (M := M) ρ β).mono
      (chartOverlapEuclid_subset_chartTarget (I := I) (M := M) β α)
  obtain ⟨C, hC0, hC⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_iteratedFDeriv_mul_comp_le
      (d := Module.finrank ℝ E) (k := k) hΩβ_open hΩα_open hT_contDiffOn hT_maps hrho
      hK_E_compact hK_E_sub
  refine ⟨C, hC0, ?_⟩
  intro u hu_smooth j hj x hx
  have hj_le : j ≤ k := Finset.mem_range_succ_iff.mp hj
  set y : EuclN := fβ x with hy_def
  have hy_mem_image : y ∈ fβ '' K_M := ⟨x, hx, rfl⟩
  have hy_overlap : y ∈ Ωβ := hK_E_sub hy_mem_image
  have hraw_contDiffOn : ContDiffOn ℝ ∞ (Integration.Measure.Chart.chartPushedRaw I α u) Ωα := by
    have hΨ_eqOn : Set.EqOn (Integration.Measure.Chart.chartPushedRaw I α u)
        (fun z => u ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)))
        (chartTargetEuclid (I := I) (M := M) α) := by
      intro z hz
      exact Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α u hz
    have h_chart_symm : ContMDiffOn 𝓘(ℝ, EuclN) I ∞
        (fun z : EuclN => (extChartAt I α).symm ((toEuclidean (E := E)).symm z))
        (chartTargetEuclid (I := I) (M := M) α) :=
      contMDiffOn_extChartSymm_toEuclideanSymm (I := I) (M := M) α
    have h_comp : ContMDiffOn 𝓘(ℝ, EuclN) 𝓘(ℝ, ℝ) ∞
        (fun z => u ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)))
        (chartTargetEuclid (I := I) (M := M) α) := by
      intro z hz
      exact (hu_smooth _).comp_contMDiffWithinAt z (h_chart_symm z hz)
    have h_target_contDiffOn : ContDiffOn ℝ ∞
        (fun z => u ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)))
        (chartTargetEuclid (I := I) (M := M) α) :=
      (contMDiffOn_iff_contDiffOn).mp h_comp
    have hΩα_sub_target : Ωα ⊆ chartTargetEuclid (I := I) (M := M) α :=
      chartOverlapEuclid_subset_chartTarget (I := I) (M := M) α β
    exact (h_target_contDiffOn.congr hΨ_eqOn).mono hΩα_sub_target
  have h_eqOn_prod : Set.EqOn (chartPushed (I := I) (M := M) ρ β u)
      (fun z => pouCoeffPushed (I := I) (M := M) ρ β z *
        Integration.Measure.Chart.chartPushedRaw I α u (chartTransitionEuclid (I := I) (M := M) β α z)) Ωβ := by
    intro z hz
    exact crossChart_pushed_eq_pou_mul_comp_on_overlap (I := I) (M := M) ρ β α u hz
  have h_iter_lhs : iteratedFDeriv ℝ j (chartPushed (I := I) (M := M) ρ β u) y =
      iteratedFDeriv ℝ j (fun z => pouCoeffPushed (I := I) (M := M) ρ β z *
        Integration.Measure.Chart.chartPushedRaw I α u (chartTransitionEuclid (I := I) (M := M) β α z)) y := by
    have h_within_pushed : iteratedFDerivWithin ℝ j
        (chartPushed (I := I) (M := M) ρ β u) Ωβ y =
        iteratedFDeriv ℝ j (chartPushed (I := I) (M := M) ρ β u) y :=
      iteratedFDerivWithin_of_isOpen j hΩβ_open hy_overlap
    rw [← h_within_pushed, iteratedFDerivWithin_congr h_eqOn_prod hy_overlap j,
      iteratedFDerivWithin_of_isOpen j hΩβ_open hy_overlap]
  rw [h_iter_lhs]
  exact hC (Integration.Measure.Chart.chartPushedRaw I α u) hraw_contDiffOn j hj_le y hy_mem_image

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
end
end CrossChartTransferBody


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

def compactRep (K : Set EuclN) (v : EuclN → ℝ) : EuclN → ℝ :=
  K.indicator v

omit [FiniteDimensional ℝ E] in
lemma compactRep_support {K : Set EuclN} (hK : IsClosed K) (v : EuclN → ℝ) :
    tsupport (compactRep K v) ⊆ K := by
  change closure (Function.support (K.indicator v)) ⊆ K
  calc
    closure (Function.support (K.indicator v)) ⊆ closure K :=
      closure_mono Set.support_indicator_subset
    _ = K := hK.closure_eq

omit [FiniteDimensional ℝ E] in
lemma compactRep_ae {Ω K : Set EuclN} (hK : MeasurableSet K)
    {v : EuclN → ℝ}
    (hv : v =ᵐ[(volume : Measure EuclN).restrict (Ω \ K)] 0) :
    compactRep K v =ᵐ[(volume : Measure EuclN).restrict Ω] v := by
  have hv' : v =ᵐ[((volume : Measure EuclN).restrict Ω).restrict Kᶜ] 0 := by
    rw [Measure.restrict_restrict hK.compl]
    simpa only [Set.sdiff_eq, Set.inter_comm] using hv
  simpa only [compactRep] using
    (indicator_ae_eq_of_restrict_compl_ae_eq_zero
      (μ := (volume : Measure EuclN).restrict Ω) hK hv')

omit [IsManifold I ∞ M] in
lemma rawPullback_self (α : M) (v : EuclN → ℝ) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    Integration.Measure.Chart.chartPushedRaw I α (chartPullback I α v) y = v y := by
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
  have hx := Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource
    (I := I) (M := M) α hy
  rw [chartPullback_apply_of_mem (I := I) (M := M) α v hx]
  have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  rw [(extChartAt I α).right_inv hy_target,
    (toEuclidean (E := E)).apply_symm_apply]

theorem crossPullback_ae [I.Boundaryless]
    (ρ : SmoothPartitionOfUnity M I M Set.univ) (γ α : M)
    {v w : EuclN → ℝ}
    (hvw : v =ᵐ[(volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α)] w) :
    chartPushed (I := I) (M := M) ρ γ (chartPullback I α v) =ᵐ[
      (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) γ)]
      chartPushed (I := I) (M := M) ρ γ (chartPullback I α w) := by
  let Oγα := chartOverlapEuclid (I := I) (M := M) γ α
  let Oαγ := chartOverlapEuclid (I := I) (M := M) α γ
  let Tγ := chartTargetEuclid (I := I) (M := M) γ
  have hOγα_open : IsOpen Oγα :=
    chartOverlapEuclid_isOpen (I := I) (M := M) γ α
  have hOαγ_sub : Oαγ ⊆ chartTargetEuclid (I := I) (M := M) α :=
    chartOverlapEuclid_subset_chartTarget (I := I) (M := M) α γ
  have hOγα_sub : Oγα ⊆ Tγ :=
    chartOverlapEuclid_subset_chartTarget (I := I) (M := M) γ α
  have hvw_overlap : v =ᵐ[(volume : Measure EuclN).restrict Oαγ] w :=
    hvw.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hOαγ_sub))
  have hcomp := chartTransitionEuclid_comp_ae_eq_restrict
    (I := I) (M := M) γ α hvw_overlap
  have h_on_overlap :
      chartPushed (I := I) (M := M) ρ γ (chartPullback I α v) =ᵐ[
        (volume : Measure EuclN).restrict Oγα]
        chartPushed (I := I) (M := M) ρ γ (chartPullback I α w) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hOγα_open.measurableSet] at hcomp ⊢
    filter_upwards [hcomp] with y hycomp
    intro hy
    have hTy_overlap :=
      chartTransitionEuclid_mapsTo_overlap (I := I) (M := M) γ α hy
    have hTy_target : chartTransitionEuclid (I := I) (M := M) γ α y ∈
        chartTargetEuclid (I := I) (M := M) α :=
      chartOverlapEuclid_subset_chartTarget (I := I) (M := M) α γ hTy_overlap
    rw [crossChart_pushed_eq_pou_mul_comp_on_overlap
          (I := I) (M := M) ρ γ α (chartPullback I α v) hy,
      crossChart_pushed_eq_pou_mul_comp_on_overlap
          (I := I) (M := M) ρ γ α (chartPullback I α w) hy,
      rawPullback_self (I := I) (M := M) α v hTy_target,
      rawPullback_self (I := I) (M := M) α w hTy_target,
      hycomp hy]
  have hdiff_meas : MeasurableSet (Tγ \ Oγα) :=
    (chartTargetEuclid_isOpen (I := I) (M := M) γ).measurableSet.diff
      hOγα_open.measurableSet
  have h_on_diff :
      chartPushed (I := I) (M := M) ρ γ (chartPullback I α v) =ᵐ[
        (volume : Measure EuclN).restrict (Tγ \ Oγα)]
        chartPushed (I := I) (M := M) ρ γ (chartPullback I α w) := by
    refine (ae_restrict_iff' hdiff_meas).mpr ?_
    refine Filter.Eventually.of_forall fun y hy => ?_
    let x : M := (extChartAt I γ).symm ((toEuclidean (E := E)).symm y)
    have hxγ : x ∈ (chartAt H γ).source :=
      Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) γ hy.1
    have hxα : x ∉ (chartAt H α).source := by
      intro hxα
      apply hy.2
      have hcoord : (toEuclidean (E := E)) (extChartAt I γ x) = y := by
        have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I γ).target := by
          have hyT : y ∈ chartTargetEuclid (I := I) (M := M) γ := by
            simpa only [Tγ] using hy.1
          rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hyT
          exact hyT
        dsimp only [x]
        rw [(extChartAt I γ).right_inv hy_target,
          (toEuclidean (E := E)).apply_symm_apply]
      exact ⟨extChartAt I γ x, ⟨x, ⟨hxγ, hxα⟩, rfl⟩, hcoord⟩
    unfold chartPushed
    change (ρ γ : C^∞⟮I, M; ℝ⟯) x * chartPullback I α v x =
      (ρ γ : C^∞⟮I, M; ℝ⟯) x * chartPullback I α w x
    rw [chartPullback_apply_of_notMem (I := I) (M := M) α v hxα,
      chartPullback_apply_of_notMem (I := I) (M := M) α w hxα]
  have h_union :
      chartPushed (I := I) (M := M) ρ γ (chartPullback I α v) =ᵐ[
        (volume : Measure EuclN).restrict (Oγα ∪ (Tγ \ Oγα))]
        chartPushed (I := I) (M := M) ρ γ (chartPullback I α w) := by
    rw [Filter.EventuallyEq, ae_restrict_union_eq]
    exact ⟨h_on_overlap, h_on_diff⟩
  rw [Set.union_sdiff_cancel hOγα_sub] at h_union
  exact h_union

theorem crossChartAeJoint
    [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    (γ α : M) {K_α : Set M} (hK_compact : IsCompact K_α)
    (hK_α_in_α : K_α ⊆ (chartAt H α).source) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {v : EuclN → ℝ},
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) k p v
            (chartTargetEuclid (I := I) (M := M) α) →
        v =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' K_α)] 0 →
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) k p
            (chartPushed (I := I) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) γ
              (chartPullback I α v))
            (chartTargetEuclid (I := I) (M := M) γ) ∧
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) k p
            (chartPushed (I := I) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) γ
              (chartPullback I α v))
            (chartTargetEuclid (I := I) (M := M) γ) ≤
          ENNReal.ofReal C *
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) k p v
              (chartTargetEuclid (I := I) (M := M) α) := by
  let K_E : Set EuclN :=
    (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' K_α
  have hKE_compact : IsCompact K_E :=
    Tools.chartImage_isCompact_of_compact_in_source (I := I) (M := M) α
      hK_compact hK_α_in_α
  have hKE_closed : IsClosed K_E := hKE_compact.isClosed
  obtain ⟨C, hC, hjoint⟩ := crossChartJointK (I := I) (M := M)
    k hp_one hp_top γ α hK_compact hK_α_in_α
  refine ⟨C, hC, ?_⟩
  intro v hv hvzero
  let vK : EuclN → ℝ := compactRep K_E v
  have hvK_ae : vK =ᵐ[(volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α)] v := by
    exact compactRep_ae hKE_compact.measurableSet hvzero
  have hvK_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k p vK
      (chartTargetEuclid (I := I) (M := M) α) :=
    (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
      (d := Module.finrank ℝ E) hp_one
      (chartTargetEuclid_isOpen (I := I) (M := M) α) hvK_ae).mpr hv
  have hvK_support : tsupport vK ⊆
      (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' K_α := by
    exact compactRep_support hKE_closed v
  have hj := hjoint hvK_mem hvK_support
  have hout_ae := crossPullback_ae (I := I) (M := M)
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) γ α hvK_ae
  have hout_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k p
      (chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) γ
        (chartPullback I α v))
      (chartTargetEuclid (I := I) (M := M) γ) :=
    (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
      (d := Module.finrank ℝ E) hp_one
      (chartTargetEuclid_isOpen (I := I) (M := M) γ) hout_ae).mp hj.1
  refine ⟨hout_mem, ?_⟩
  calc
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) k p
        (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) γ
          (chartPullback I α v))
        (chartTargetEuclid (I := I) (M := M) γ) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) k p
        (chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) γ
          (chartPullback I α vK))
        (chartTargetEuclid (I := I) (M := M) γ) :=
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
        (d := Module.finrank ℝ E) hp_one
        (chartTargetEuclid_isOpen (I := I) (M := M) γ) hout_ae).symm
    _ ≤ ENNReal.ofReal C *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) k p vK
          (chartTargetEuclid (I := I) (M := M) α) := hj.2
    _ = ENNReal.ofReal C *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) k p v
          (chartTargetEuclid (I := I) (M := M) α) := by
      rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
        (d := Module.finrank ℝ E) hp_one
        (chartTargetEuclid_isOpen (I := I) (M := M) α) hvK_ae]

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
