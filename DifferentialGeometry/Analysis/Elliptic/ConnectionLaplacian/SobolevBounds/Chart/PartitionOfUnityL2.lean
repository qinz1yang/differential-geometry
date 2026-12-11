module

public import DifferentialGeometry.Analysis.Integration.Measure.Chart.TensorPullback
public import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.CompletenessLp
public import DifferentialGeometry.Geometry.Connection.Laplacian.TensorConnLaplacian
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.SlotCorrection.OperatorNorm
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance

@[expose] public section

section DensityBound

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry
namespace Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Chart.PartitionOfUnityL2
namespace Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem exists_pou_chartDensity_bound_on_chartTarget
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ M_α : ℝ, 0 ≤ M_α ∧
      ∀ y ∈ (extChartAt I α).target,
        (Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ) ((extChartAt I α).symm y) *
            Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y) ≤ M_α := by
  classical
  set ρα : M → ℝ := fun x => (Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ) x with hρα_def
  set T : Set M := tsupport ρα with hT_def
  have hT_closed : IsClosed T := isClosed_tsupport _
  have hT_compact : IsCompact T := hT_closed.isCompact
  have hT_sub_chart : T ⊆ (chartAt H α).source :=
    (Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate (I := I) (M := M) α)
  have hT_sub_extSource : T ⊆ (extChartAt I α).source := by
    intro x hx
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I) (M := M)]
    exact hT_sub_chart hx
  have hext_contOn : ContinuousOn (extChartAt I α) T :=
    (continuousOn_extChartAt α).mono hT_sub_extSource
  set K : Set E := (extChartAt I α) '' T with hK_def
  have hK_compact : IsCompact K := hT_compact.image_of_continuousOn hext_contOn
  have hK_sub_target : K ⊆ (extChartAt I α).target := by
    rintro y ⟨x, hxT, rfl⟩
    exact (extChartAt I α).map_source (hT_sub_extSource hxT)
  have hρα_cont : Continuous ρα := ((Integration.Measure.Riemannian.chartAtlasPOU I M α)).contMDiff.continuous
  have hρα_le_one : ∀ x, ρα x ≤ 1 :=
    fun x => (Integration.Measure.Riemannian.chartAtlasPOU (I := I) (M := M)).le_one _ _
  have hρα_nonneg : ∀ x, 0 ≤ ρα x :=
    fun x => (Integration.Measure.Riemannian.chartAtlasPOU (I := I) (M := M)).nonneg _ _
  have hdens_contOn : ContinuousOn (Integration.Measure.Chart.chartDensity g α) (chartAt H α).source := by
    have := Integration.Measure.Riemannian.chartDensity_continuousOn (I := I) g α
    simpa [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source (I := I) (M := M)] using this
  by_cases hK_ne : K.Nonempty
  · obtain ⟨M_sup, hM_sup_pos, hM_sup_le⟩ :=
      (by
        have hdens_pos_target : ∀ y ∈ (extChartAt I α).target,
            0 < Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y) := by
          intro y hy
          have hsource : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
            (extChartAt I α).map_target hy
          have hsource' : (extChartAt I α).symm y ∈ (chartAt H α).source := by
            rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I) (M := M)] at hsource
            exact hsource
          have hsymm_in_base :
              (extChartAt I α).symm y ∈
                (trivializationAt E (TangentSpace I) α).baseSet := by
            rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source (I := I) (M := M)]
            exact hsource'
          exact Integration.Measure.Chart.chartDensity_pos (I := I) g α hsymm_in_base
        have hdens_symm_contOn :
            ContinuousOn
              (fun y : E => Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y))
              (extChartAt I α).target := by
          refine (hdens_contOn).comp (continuousOn_extChartAt_symm (I := I) α) ?_
          intro y hy
          have hsource : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
            (extChartAt I α).map_target hy
          rwa [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I) (M := M)] at hsource
        have hdens_symm_contOn_K :
            ContinuousOn
              (fun y : E => Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y)) K :=
          hdens_symm_contOn.mono hK_sub_target
        obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
          hK_compact.exists_isMaxOn hK_ne hdens_symm_contOn_K
        refine ⟨Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y₀),
          hdens_pos_target y₀ (hK_sub_target hy₀_mem), ?_⟩
        intro y hy
        exact hy₀_max hy : ∃ M_sup : ℝ, 0 < M_sup ∧ ∀ y ∈ K,
          Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y) ≤ M_sup)
    refine ⟨M_sup, hM_sup_pos.le, ?_⟩
    intro y hy_target
    by_cases hy_K : y ∈ K
    · have hdens_le : Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y) ≤ M_sup :=
        hM_sup_le y hy_K
      have hdens_nn : 0 ≤ Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y) :=
        Real.sqrt_nonneg _
      have hρ_le : ρα ((extChartAt I α).symm y) ≤ 1 := hρα_le_one _
      have hρ_nn : 0 ≤ ρα ((extChartAt I α).symm y) := hρα_nonneg _
      have step₁ :
          ρα ((extChartAt I α).symm y) *
              Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y)
            ≤ 1 * Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y) :=
        mul_le_mul_of_nonneg_right hρ_le hdens_nn
      have step₂ :
          1 * Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y) ≤ 1 * M_sup :=
        mul_le_mul_of_nonneg_left hdens_le zero_le_one
      have hM_sup_le' :
          ρα ((extChartAt I α).symm y) *
              Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y) ≤ M_sup := by
        have h₁ : ρα ((extChartAt I α).symm y) *
              Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y) ≤ 1 * M_sup :=
          le_trans step₁ step₂
        simpa using h₁
      exact hM_sup_le'
    · have hρα_zero : ρα ((extChartAt I α).symm y) = 0 := by
        by_contra h_ne
        have hmem : (extChartAt I α).symm y ∈ Function.support ρα :=
          Function.mem_support.mpr h_ne
        have hmem_T : (extChartAt I α).symm y ∈ T :=
          subset_tsupport _ hmem
        have hy_back : (extChartAt I α) ((extChartAt I α).symm y) = y :=
          (extChartAt I α).right_inv hy_target
        have : y ∈ K := ⟨(extChartAt I α).symm y, hmem_T, hy_back⟩
        exact hy_K this
      have : ρα ((extChartAt I α).symm y) *
            Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y) = 0 := by
        rw [hρα_zero]; ring
      rw [this]
      exact hM_sup_pos.le
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    refine ⟨0, le_rfl, ?_⟩
    intro y hy_target
    have hρα_zero : ρα ((extChartAt I α).symm y) = 0 := by
      by_contra h_ne
      have hmem : (extChartAt I α).symm y ∈ Function.support ρα :=
        Function.mem_support.mpr h_ne
      have hmem_T : (extChartAt I α).symm y ∈ T :=
        subset_tsupport _ hmem
      have hy_back : (extChartAt I α) ((extChartAt I α).symm y) = y :=
        (extChartAt I α).right_inv hy_target
      have hyK : y ∈ K := ⟨(extChartAt I α).symm y, hmem_T, hy_back⟩
      rw [hK_ne] at hyK
      exact hyK
    have hprod_zero :
        ρα ((extChartAt I α).symm y) *
            Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y) = 0 := by
      rw [hρα_zero]; ring
    rw [hprod_zero]

end Measure
end Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Chart.PartitionOfUnityL2
end DifferentialGeometry

end

end DensityBound

section L2TargetBound

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function DifferentialGeometry.Geometry.TensorField
open scoped Manifold ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Chart.PartitionOfUnityL2
namespace Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance _root_.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Chart.PartitionOfUnityL2.L2TargetBound.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Analysis.Sobolev.Chart

variable (I M) in
private noncomputable def chartL2BridgeMα
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) : ℝ :=
  (exists_pou_chartDensity_bound_on_chartTarget
    (I := I) (M := M) g α).choose

private lemma chartL2BridgeMα_nonneg
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) :
    0 ≤ chartL2BridgeMα (I := I) (M := M) g α :=
  (exists_pou_chartDensity_bound_on_chartTarget
    (I := I) (M := M) g α).choose_spec.1

private lemma chartL2BridgeMα_le
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {y : E} (hy : y ∈ (extChartAt I α).target) :
    (Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ) ((extChartAt I α).symm y) *
        Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y) ≤
      chartL2BridgeMα (I := I) (M := M) g α :=
  (exists_pou_chartDensity_bound_on_chartTarget
    (I := I) (M := M) g α).choose_spec.2 y hy

variable (I M) in
private noncomputable def chartTargetL2BridgeConstant
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) : ℝ :=
  (Integration.Measure.Chart.euclideanHaarFactor E : ℝ) *
    ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      (chartL2BridgeMα (I := I) (M := M) g α + 1)

private lemma chartTargetL2BridgeConstant_nonneg
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    0 ≤ chartTargetL2BridgeConstant (I := I) (M := M) g := by
  refine mul_nonneg ?_ ?_
  · exact (Integration.Measure.Chart.euclideanHaarFactor_pos (E := E)).le
  · refine Finset.sum_nonneg ?_
    intro α _
    have := chartL2BridgeMα_nonneg (I := I) (M := M) g α
    linarith

private lemma norm_eq_norm_toModel
    {r s : ℕ} {x : M} (T : TensorRSSpace r s I x) :
    ‖T‖ = ‖TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
      (r := r) (s := s) (x := x) T‖ := rfl

private lemma enorm_sq_apply_eq_ofReal_pushedNormSq
    (r s : ℕ) (α : M)
    (S : Π b : M, TensorRSSpace r s I b)
    {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    (‖S ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ₑ : ℝ≥0∞) ^ 2
      = ENNReal.ofReal
          (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y) := by
  classical
  set x : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hx_def
  have hnorm_eq : ‖S x‖ = ‖TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I)
      (M := M) (r := r) (s := s) (x := x) (S x)‖ :=
    norm_eq_norm_toModel (S x)
  have henorm_eq : ‖S x‖ₑ = ENNReal.ofReal ‖S x‖ := (ofReal_norm _).symm
  have hpush_eq :
      Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y
        = ‖TensorRSSpace.toModel (𝕜 := ℝ) (E := E) (I := I) (M := M)
            (r := r) (s := s) (x := x) (S x)‖ ^ 2 := by
    rw [Integration.Chart.Measure.tensorTrivProjPushedNormSq_apply_of_mem (I := I) (M := M) r s α S hy]
  rw [henorm_eq, hpush_eq, ← hnorm_eq]
  rw [← ENNReal.ofReal_pow (norm_nonneg _) 2]

private theorem manifold_l2_norm_sq_le_chartTargetL2BridgeConstant
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Π b : M, TensorRSSpace r s I b)
    (hS_meas : Measurable (fun x : M => ‖S x‖ ^ 2)) :
    ∫⁻ x, (‖S x‖ₑ : ℝ≥0∞) ^ 2
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ENNReal.ofReal
          (chartTargetL2BridgeConstant (I := I) (M := M) g) *
        ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
          ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal
              (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y)
            ∂(volume : Measure EuclN) := by
  classical
  set Sfin : Finset M := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M) with hSfin_def
  set F : M → ℝ≥0∞ := fun x => (‖S x‖ₑ : ℝ≥0∞) ^ 2 with hF_def
  have hF_meas : Measurable F := by
    have heq : F = fun x : M => ENNReal.ofReal (‖S x‖ ^ 2) := by
      funext x
      have hen : ‖S x‖ₑ = ENNReal.ofReal ‖S x‖ := (ofReal_norm _).symm
      change (‖S x‖ₑ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖S x‖ ^ 2)
      rw [hen, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [heq]
    exact ENNReal.measurable_ofReal.comp hS_meas
  let Mα : M → ℝ := fun α =>
    chartL2BridgeMα (I := I) (M := M) g α
  have hMα_nn : ∀ α : M, 0 ≤ Mα α := fun α =>
    chartL2BridgeMα_nonneg (I := I) (M := M) g α
  have hMα_le : ∀ α : M, ∀ y ∈ (extChartAt I α).target,
      (Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ) ((extChartAt I α).symm y) *
          Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y) ≤ Mα α :=
    fun α y hy => chartL2BridgeMα_le (I := I) (M := M) g α hy
  set cE : ℝ := (Integration.Measure.Chart.euclideanHaarFactor E : ℝ) with hcE_def
  have hcE_nn : 0 ≤ cE := (Integration.Measure.Chart.euclideanHaarFactor_pos (E := E)).le
  set C : ℝ := chartTargetL2BridgeConstant (I := I) (M := M) g
    with hC_def
  have hC_unfold : C = cE * ∑ α ∈ Sfin, (Mα α + 1) := by
    rw [hC_def, hcE_def, hSfin_def]
    rfl
  rw [Integration.Measure.Riemannian.riemannianVolumeMeasure_def]
  rw [Integration.Measure.Riemannian.riemannianMeasure_lintegral_eq (I := I) g (Integration.Measure.Riemannian.chartAtlasPOU I M) hF_meas]
  have htsum_eq_finsum :
      ∑' β : M, ∫⁻ x, ENNReal.ofReal
              ((Integration.Measure.Riemannian.chartAtlasPOU I M β : M → ℝ) x) * F x
            ∂(Integration.Measure.Chart.chartLocalMeasure (I := I) g β) =
        ∑ β ∈ Sfin, ∫⁻ x, ENNReal.ofReal
              ((Integration.Measure.Riemannian.chartAtlasPOU I M β : M → ℝ) x) * F x
            ∂(Integration.Measure.Chart.chartLocalMeasure (I := I) g β) := by
    rw [tsum_eq_sum]
    intro β hβ
    have hρ_zero : ∀ x : M, (Integration.Measure.Riemannian.chartAtlasPOU I M β : M → ℝ) x = 0 := fun x =>
      Integration.Measure.Family.chartAtlasPOU_weight_zero_of_notMem (I := I) (M := M) hβ x
    have hint_zero : ∀ x : M, ENNReal.ofReal
        ((Integration.Measure.Riemannian.chartAtlasPOU I M β : M → ℝ) x) * F x = 0 := by
      intro x
      rw [hρ_zero x]
      simp
    have hintegrand : (fun x : M => ENNReal.ofReal
        ((Integration.Measure.Riemannian.chartAtlasPOU I M β : M → ℝ) x) * F x) =
        (fun _ : M => (0 : ℝ≥0∞)) := by
      funext x
      exact hint_zero x
    rw [hintegrand]
    simp
  rw [htsum_eq_finsum]
  refine
    le_trans
      (b := ∑ α ∈ Sfin,
        ENNReal.ofReal (cE * (Mα α + 1)) *
          ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal
              (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y)
            ∂(volume : Measure EuclN))
      (Finset.sum_le_sum ?_) ?_
  · intro α hα_mem
    have hρα_meas : Measurable (fun x : M =>
        ENNReal.ofReal ((Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ) x)) :=
      Integration.Measure.Riemannian.measurable_ofReal_pou_weight (Integration.Measure.Riemannian.chartAtlasPOU I M) α
    have hgα_meas : Measurable
        (fun x : M => ENNReal.ofReal ((Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ) x) * F x) :=
      hρα_meas.mul hF_meas
    have hbridge :=
      Integration.Measure.Chart.chartLocalMeasure_lintegral_eq_chartTargetEuclid
        (I := I) (M := M) g α (F := fun x : M =>
          ENNReal.ofReal ((Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ) x) * F x) hgα_meas
    rw [hbridge]
    have hpt_bound : ∀ y, y ∈ chartTargetEuclid (I := I) (M := M) α →
        ENNReal.ofReal
            (Integration.Measure.Chart.chartDensity g α
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          (ENNReal.ofReal
              ((Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        ≤ ENNReal.ofReal (Mα α + 1) *
            ENNReal.ofReal
              (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y) := by
      intro y hy
      have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
        rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
        exact hy
      have hdens_pos := Integration.Measure.Chart.chartDensity_pos_on_target
        (I := I) (M := M) g α hy_target
      have hdens_nn := hdens_pos.le
      have hρα_nn := (Integration.Measure.Riemannian.chartAtlasPOU I M).nonneg α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
      have hprod_le := hMα_le α ((toEuclidean (E := E)).symm y) hy_target
      have hkey :
          ENNReal.ofReal
              (Integration.Measure.Chart.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ENNReal.ofReal
              ((Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
            ≤ ENNReal.ofReal (Mα α + 1) := by
        have hbase :
            Integration.Measure.Chart.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
              (Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
              ≤ Mα α + 1 := by
          have hsym : (Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
              Integration.Measure.Chart.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
              ≤ Mα α := hprod_le
          have : Integration.Measure.Chart.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
              (Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
              ≤ Mα α := by
            rw [mul_comm]; exact hsym
          linarith
        rw [← ENNReal.ofReal_mul hdens_nn]
        exact ENNReal.ofReal_le_ofReal hbase
      have hF_eq :
          F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
            ENNReal.ofReal
              (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y) := by
        rw [hF_def]
        exact enorm_sq_apply_eq_ofReal_pushedNormSq
          (I := I) (M := M) r s α S hy
      calc ENNReal.ofReal
              (Integration.Measure.Chart.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            (ENNReal.ofReal
                ((Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
          = (ENNReal.ofReal
                (Integration.Measure.Chart.chartDensity g α
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ENNReal.ofReal
                ((Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) *
              F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
            ring
        _ ≤ ENNReal.ofReal (Mα α + 1) *
              F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
            exact mul_le_mul_left hkey _
        _ = ENNReal.ofReal (Mα α + 1) *
              ENNReal.ofReal
                (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y) := by
            rw [hF_eq]
    have hint_le :
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
              (Integration.Measure.Chart.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            (ENNReal.ofReal
                ((Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
            ∂(volume : Measure EuclN)
          ≤ ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal (Mα α + 1) *
                ENNReal.ofReal
                  (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y)
              ∂(volume : Measure EuclN) := by
      exact MeasureTheory.setLIntegral_mono_ae'
        (Integration.Measure.Chart.chartTargetEuclid_measurableSet (I := I) (M := M) α)
        (Filter.Eventually.of_forall hpt_bound)
    have hpull :
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal (Mα α + 1) *
              ENNReal.ofReal
                (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y)
            ∂(volume : Measure EuclN)
          = ENNReal.ofReal (Mα α + 1) *
              ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y)
                ∂(volume : Measure EuclN) := by
      rw [MeasureTheory.lintegral_const_mul']
      exact ENNReal.ofReal_ne_top
    calc (Integration.Measure.Chart.euclideanHaarFactor E : ℝ≥0∞) *
          ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal
                (Integration.Measure.Chart.chartDensity g α
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              (ENNReal.ofReal
                  ((Integration.Measure.Riemannian.chartAtlasPOU I M α : M → ℝ)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
            ∂(volume : Measure EuclN)
        ≤ (Integration.Measure.Chart.euclideanHaarFactor E : ℝ≥0∞) *
            ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal (Mα α + 1) *
                ENNReal.ofReal
                  (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y)
              ∂(volume : Measure EuclN) := by
          exact mul_le_mul_right hint_le _
      _ = (Integration.Measure.Chart.euclideanHaarFactor E : ℝ≥0∞) *
            (ENNReal.ofReal (Mα α + 1) *
              ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y)
                ∂(volume : Measure EuclN)) := by
          rw [hpull]
      _ = ((Integration.Measure.Chart.euclideanHaarFactor E : ℝ≥0∞) *
            ENNReal.ofReal (Mα α + 1)) *
              ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y)
                ∂(volume : Measure EuclN) := by
          ring
      _ = ENNReal.ofReal (cE * (Mα α + 1)) *
            ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal
                (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y)
              ∂(volume : Measure EuclN) := by
          congr 1
          rw [hcE_def]
          have hMα1_nn : 0 ≤ Mα α + 1 := by have := hMα_nn α; linarith
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
          congr 1
          rw [ENNReal.ofReal_coe_nnreal]
  · have hper_term_le : ∀ α ∈ Sfin,
        ENNReal.ofReal (cE * (Mα α + 1)) ≤ ENNReal.ofReal C := by
      intro α hα_mem
      refine ENNReal.ofReal_le_ofReal ?_
      have h_term_le : Mα α + 1 ≤ ∑ β ∈ Sfin, (Mα β + 1) := by
        have hsum_nn : ∀ β ∈ Sfin, 0 ≤ Mα β + 1 := by
          intro β _; have := hMα_nn β; linarith
        exact Finset.single_le_sum (f := fun β => Mα β + 1) hsum_nn hα_mem
      rw [hC_unfold]
      exact mul_le_mul_of_nonneg_left h_term_le hcE_nn
    have hper_term_bound : ∀ α ∈ Sfin,
        ENNReal.ofReal (cE * (Mα α + 1)) *
            ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal
                (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y)
              ∂(volume : Measure EuclN)
          ≤ ENNReal.ofReal C *
              ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y)
                ∂(volume : Measure EuclN) := by
      intro α hα_mem
      exact mul_le_mul_left (hper_term_le α hα_mem) _
    have hsum_bound :=
      Finset.sum_le_sum hper_term_bound
    have hpull_out :
        ∑ α ∈ Sfin,
            ENNReal.ofReal C *
              ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y)
                ∂(volume : Measure EuclN)
          = ENNReal.ofReal C *
              ∑ α ∈ Sfin,
                ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                  ENNReal.ofReal
                    (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y)
                  ∂(volume : Measure EuclN) := by
      rw [← Finset.mul_sum]
    rw [← hpull_out]
    exact hsum_bound

theorem uniform_manifold_l2_norm_sq_le_finset_sum_chart_target_l2_norm_sq
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r s : ℕ) (S : Π b : M, TensorRSSpace r s I b),
        Measurable (fun x : M => ‖S x‖ ^ 2) →
          ∫⁻ x, (‖S x‖ₑ : ℝ≥0∞) ^ 2
              ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) ≤
            ENNReal.ofReal C *
              ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
                ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                  ENNReal.ofReal
                    (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y)
                  ∂(volume : Measure EuclN) :=
  ⟨chartTargetL2BridgeConstant (I := I) (M := M) g,
    chartTargetL2BridgeConstant_nonneg (I := I) (M := M) g,
    fun r s S hS =>
      manifold_l2_norm_sq_le_chartTargetL2BridgeConstant (I := I) (M := M) g r s S hS⟩

theorem manifold_l2_norm_sq_le_finset_sum_chart_target_l2_norm_sq
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Π b : M, TensorRSSpace r s I b)
    (hS_meas : Measurable (fun x : M => ‖S x‖ ^ 2)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∫⁻ x, (‖S x‖ₑ : ℝ≥0∞) ^ 2
          ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) ≤
        ENNReal.ofReal C *
          ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
            ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal
                (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α S y)
              ∂(volume : Measure EuclN) := by
  obtain ⟨C, hC, hbound⟩ :=
    uniform_manifold_l2_norm_sq_le_finset_sum_chart_target_l2_norm_sq
      (I := I) (M := M) g
  exact ⟨C, hC, hbound r s S hS_meas⟩

end Measure
end Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Chart.PartitionOfUnityL2
end DifferentialGeometry

end

end L2TargetBound

section Norm

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open MeasureTheory
open scoped Manifold Topology ContDiff BigOperators ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

local notation "EuclN" =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance Norm.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def chartSobolevRawNorm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    ℝ≥0∞ :=
  ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
    ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
      ENNReal.ofReal
        (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α
          (fun b : M =>
            rawTensorConnLap (I := I) g r s
              (fun z : M => T.toSection z) b)
          y)
      ∂(volume : Measure EuclN)

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
@[simp] lemma chartSobolevRawNorm_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    chartSobolevRawNorm (I := I) (M := M) g r s T =
      ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
            (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α
              (fun b : M =>
                rawTensorConnLap (I := I) g r s
                  (fun z : M => T.toSection z) b)
              y)
          ∂(volume : Measure EuclN) := rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
theorem rawTensorConnLap_L2NormSq_le_chartSobolevRawNorm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g r s),
        Measurable
          (fun x : M =>
            ‖rawTensorConnLap (I := I) g r s
              (fun z : M => T.toSection z) x‖ ^ 2) →
          ∫⁻ x,
              (‖rawTensorConnLap (I := I) g r s
                  (fun z : M => T.toSection z) x‖ₑ : ℝ≥0∞) ^ 2
              ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
            ENNReal.ofReal C *
              chartSobolevRawNorm (I := I) (M := M) g r s T := by
  classical
  obtain ⟨C, hC, hbound⟩ :=
    ConnectionLaplacian.SobolevBounds.Chart.PartitionOfUnityL2.Measure.uniform_manifold_l2_norm_sq_le_finset_sum_chart_target_l2_norm_sq
      (I := I) (M := M) g
  refine ⟨C, hC, ?_⟩
  intro T hΔT_meas
  rw [chartSobolevRawNorm_def]
  exact hbound r s
    (fun b : M => rawTensorConnLap (I := I) g r s (fun z : M => T.toSection z) b)
    hΔT_meas

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
theorem rawTensorConnLap_L2NormSq_le_chartSobolevRawNorm_of_section
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T₀ : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
              (fun x : M => TensorRSSpace r s I x)⟯),
        Measurable
          (fun x : M =>
            ‖rawTensorConnLap (I := I) g r s
              (fun z : M => T₀ z) x‖ ^ 2) →
          ∫⁻ x,
              (‖rawTensorConnLap (I := I) g r s
                  (fun z : M => T₀ z) x‖ₑ : ℝ≥0∞) ^ 2
              ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
            ENNReal.ofReal C *
              ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
                ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                  ENNReal.ofReal
                    (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α
                      (fun b : M =>
                        rawTensorConnLap (I := I) g r s
                          (fun z : M => T₀ z) b)
                      y)
                  ∂(volume : Measure EuclN) := by
  classical
  obtain ⟨C, hC, hbound⟩ :=
    ConnectionLaplacian.SobolevBounds.Chart.PartitionOfUnityL2.Measure.uniform_manifold_l2_norm_sq_le_finset_sum_chart_target_l2_norm_sq
      (I := I) (M := M) g
  refine ⟨C, hC, ?_⟩
  intro T₀ hΔT_meas
  exact hbound r s
    (fun b : M => rawTensorConnLap (I := I) g r s (fun z : M => T₀ z) b)
    hΔT_meas

end Elliptic
end Analysis
end DifferentialGeometry

end

end Norm

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open MeasureTheory
open scoped Manifold Topology ContDiff BigOperators ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

local notation "EuclN" =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance ConnectionLaplacian.SobolevBounds.Chart.PartitionOfUnityL2.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def chartSobolevRawNormPou
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    ℝ≥0∞ :=
  ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
    ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
      ENNReal.ofReal
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2) *
        ENNReal.ofReal
          (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α
            (fun b : M =>
              rawTensorConnLap (I := I) g r s
                (fun z : M => T.toSection z) b)
            y)
      ∂(volume : Measure EuclN)

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
@[simp] lemma chartSobolevRawNormPou_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    chartSobolevRawNormPou (I := I) (M := M) g r s T =
      ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2) *
            ENNReal.ofReal
              (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α
                (fun b : M =>
                  rawTensorConnLap (I := I) g r s
                    (fun z : M => T.toSection z) b)
                y)
          ∂(volume : Measure EuclN) := rfl

variable (I M) in
noncomputable def ChartAtlasPOUTsupportNonempty
    (α : M) : Prop :=
  (tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty

variable (I M) in
noncomputable def chartDensitySupPou
    (g : SmoothRiemannianMetric I M) (α : M) : ℝ :=
  open Classical in
  if h : ChartAtlasPOUTsupportNonempty (I := I) (M := M) α then
    (exists_sup_chartDensity_on_pou_tsupport_image (I := I) (M := M)
      g α h).choose
  else 0

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
lemma chartDensitySupPou_nonneg
    (g : SmoothRiemannianMetric I M) (α : M) :
    0 ≤ chartDensitySupPou (I := I) (M := M) g α := by
  classical
  unfold chartDensitySupPou
  by_cases h : ChartAtlasPOUTsupportNonempty (I := I) (M := M) α
  · rw [dite_eq_left h]
    exact le_of_lt
      (exists_sup_chartDensity_on_pou_tsupport_image (I := I) (M := M)
        g α h).choose_spec.1
  · rw [dite_eq_right h]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
lemma chartDensitySupPou_le
    (g : SmoothRiemannianMetric I M) (α : M)
    (h_support_ne :
      (tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty)
    {y : E}
    (hy_image :
      y ∈ (extChartAt I α) '' (tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))) :
    Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y) ≤
      chartDensitySupPou (I := I) (M := M) g α := by
  classical
  have h_pred : ChartAtlasPOUTsupportNonempty (I := I) (M := M) α := h_support_ne
  have h := (exists_sup_chartDensity_on_pou_tsupport_image (I := I) (M := M)
    g α h_support_ne).choose_spec.2 y hy_image
  unfold chartDensitySupPou
  rw [dite_eq_left h_pred]
  convert h using 2

variable (I M) in
noncomputable def chartSobolevRawNormPouBridgeConstant
    (g : SmoothRiemannianMetric I M) : ℝ :=
  ((Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)).card : ℝ) *
    ((Integration.Measure.Chart.euclideanHaarFactor E : ℝ) *
      ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        (chartDensitySupPou (I := I) (M := M) g α + 1))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
lemma chartSobolevRawNormPouBridgeConstant_nonneg
    (g : SmoothRiemannianMetric I M) :
    0 ≤ chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g := by
  refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ?_ ?_)
  · exact (Integration.Measure.Chart.euclideanHaarFactor_pos (E := E)).le
  · refine Finset.sum_nonneg ?_
    intro α _
    exact add_nonneg
      (chartDensitySupPou_nonneg (I := I) (M := M) g α) zero_le_one

protected lemma sq_sum_le_card_mul_sum_sq
    {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  classical
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero] at hs
    subst hs
    simp
  · have h_double_sum : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        2 * ((s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
      classical
      set S : ℝ := ∑ i ∈ s, f i with hS_def
      set Q : ℝ := ∑ i ∈ s, (f i) ^ 2 with hQ_def
      have h_inner : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
          (s.card : ℝ) * (f i) ^ 2 - 2 * (f i) * S + Q := by
        intro i hi
        have hexp : ∀ j, (f i - f j) ^ 2 =
            (f i) ^ 2 - 2 * (f i) * (f j) + (f j) ^ 2 := by
          intro j; ring
        calc ∑ j ∈ s, (f i - f j) ^ 2
            = ∑ j ∈ s, ((f i) ^ 2 - 2 * (f i) * (f j) + (f j) ^ 2) :=
              Finset.sum_congr rfl (fun j _ => hexp j)
          _ = (∑ _j ∈ s, (f i) ^ 2)
                - (∑ j ∈ s, 2 * (f i) * (f j)) + (∑ j ∈ s, (f j) ^ 2) := by
              rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          _ = (s.card : ℝ) * (f i) ^ 2 - 2 * (f i) * S + Q := by
              rw [Finset.sum_const]
              rw [show (∑ j ∈ s, 2 * (f i) * (f j)) = 2 * (f i) * S from by
                rw [show (fun j => 2 * (f i) * (f j)) =
                  (fun j => (2 * (f i)) * (f j)) from by funext j; ring]
                rw [← Finset.mul_sum, ← hS_def]]
              rw [← hQ_def, nsmul_eq_mul]
      calc ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2
          = ∑ i ∈ s, ((s.card : ℝ) * (f i) ^ 2 - 2 * (f i) * S + Q) :=
            Finset.sum_congr rfl h_inner
        _ = (∑ i ∈ s, (s.card : ℝ) * (f i) ^ 2)
              - (∑ i ∈ s, 2 * (f i) * S) + (∑ i ∈ s, Q) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        _ = (s.card : ℝ) * Q - 2 * S * S + (s.card : ℝ) * Q := by
            rw [show (∑ i ∈ s, (s.card : ℝ) * (f i) ^ 2) =
                (s.card : ℝ) * Q from by
              rw [← Finset.mul_sum, ← hQ_def]]
            rw [show (∑ i ∈ s, 2 * (f i) * S) = 2 * S * S from by
              rw [show (fun i => 2 * (f i) * S) = (fun i => (2 * S) * (f i)) from by
                funext i; ring]
              rw [← Finset.mul_sum, ← hS_def]]
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * ((s.card : ℝ) * Q - S ^ 2) := by ring
    have h_nn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    rw [h_double_sum] at h_nn
    nlinarith

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
private lemma normSq_le_card_mul_sum_pou_sq_mul_normSq
    {r s : ℕ} (g : SmoothRiemannianMetric I M)
    (T₀ : Π b : M, TensorRSSpace r s I b) (x : M) :
    (‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2 : ℝ) ≤
      ((Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)).card : ℝ) *
        ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
          ((chartAtlasPOU I M α : M → ℝ) x) ^ 2 *
            ‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2 := by
  classical
  set v : ℝ := ‖rawTensorConnLap (I := I) g r s T₀ x‖ with hv_def
  set sset : Finset M := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M) with hs_def
  have h_sum :=
    Integration.Measure.Chart.chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x
  have hv_sq_eq :
      v ^ 2 = (∑ α ∈ sset, (chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 := by
    have heq : ∑ α ∈ sset, (chartAtlasPOU I M α : M → ℝ) x * v = v := by
      rw [← Finset.sum_mul, h_sum, one_mul]
    rw [heq]
  have hCS :=
    Elliptic.sq_sum_le_card_mul_sum_sq sset (fun α => (chartAtlasPOU I M α : M → ℝ) x * v)
  have h_factor_eq : ∑ α ∈ sset, ((chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 =
      ∑ α ∈ sset, ((chartAtlasPOU I M α : M → ℝ) x) ^ 2 * v ^ 2 :=
    Finset.sum_congr rfl (fun α _ => mul_pow _ _ 2)
  rw [h_factor_eq] at hCS
  calc (‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2 : ℝ)
      = v ^ 2 := rfl
    _ = (∑ α ∈ sset, (chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 := hv_sq_eq
    _ ≤ (sset.card : ℝ) *
          ∑ α ∈ sset, ((chartAtlasPOU I M α : M → ℝ) x) ^ 2 * v ^ 2 := hCS

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
private lemma manifold_lintegral_pou_sq_normSq_eq_chartTarget
    {r s : ℕ} (g : SmoothRiemannianMetric I M)
    (T₀ : Π b : M, TensorRSSpace r s I b)
    (hraw_meas :
      Measurable (fun x : M => ‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2))
    (α : M) :
    ∫⁻ x,
        ENNReal.ofReal (((chartAtlasPOU I M α : M → ℝ) x) ^ 2 *
            ‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      (Integration.Measure.Chart.euclideanHaarFactor E : ℝ≥0∞) *
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
              (Integration.Measure.Chart.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2 *
                ‖rawTensorConnLap (I := I) g r s T₀
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ ^ 2)
          ∂(volume : Measure EuclN) := by
  classical
  set F : M → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (((chartAtlasPOU I M α : M → ℝ) x) ^ 2 *
      ‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2) with hF_def
  have hρ_cont : Continuous (fun x : M => (chartAtlasPOU I M α : M → ℝ) x) :=
    ((chartAtlasPOU I M α)).contMDiff.continuous
  have hρ_meas : Measurable (fun x : M => (chartAtlasPOU I M α : M → ℝ) x) :=
    hρ_cont.measurable
  have hρ_sq_meas : Measurable (fun x : M => ((chartAtlasPOU I M α : M → ℝ) x) ^ 2) :=
    hρ_meas.pow_const 2
  have hF_meas : Measurable F := by
    rw [hF_def]
    exact ENNReal.measurable_ofReal.comp (hρ_sq_meas.mul hraw_meas)
  have hF_support : ∀ x : M, x ∉ (chartAt H α).source → F x = 0 := by
    intro x hx
    have hρ_zero : (chartAtlasPOU I M α : M → ℝ) x = 0 := by
      have hsub : tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ (chartAt H α).source :=
        chartAtlasPOU_isSubordinate (I := I) (M := M) α
      have hx_notsupp : x ∉ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := fun hc => hx (hsub hc)
      exact image_eq_zero_of_notMem_tsupport hx_notsupp
    change ENNReal.ofReal (((chartAtlasPOU I M α : M → ℝ) x) ^ 2 *
      ‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2) = 0
    rw [hρ_zero]
    simp
  rw [show riemannianVolumeMeasure (I := I) (M := M) g =
      riemannianMeasure (I := I) g (chartAtlasPOU I M) from rfl]
  rw [Integration.Measure.Chart.riemannianMeasure_lintegral_eq_chartLocalMeasure_of_supportIn
      (I := I) (M := M) g α hF_meas hF_support]
  rw [Integration.Measure.Chart.chartLocalMeasure_lintegral_eq_chartTargetEuclid
      (I := I) (M := M) g α hF_meas]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private lemma normSq_apply_eq_pushedNormSq
    {r s : ℕ} (g : SmoothRiemannianMetric I M)
    (T₀ : Π b : M, TensorRSSpace r s I b)
    (α : M) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    (‖rawTensorConnLap (I := I) g r s T₀
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ ^ 2 : ℝ) =
      Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α
        (fun b : M => rawTensorConnLap (I := I) g r s T₀ b) y := by
  classical
  rw [Integration.Chart.Measure.tensorTrivProjPushedNormSq_apply_of_mem
      (I := I) (M := M) r s α
      (fun b : M => rawTensorConnLap (I := I) g r s T₀ b) hy]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
lemma chartDensity_mul_chartAtlasPOU_sq_le
    (g : SmoothRiemannianMetric I M) (α : M)
    (h_support_ne :
      (tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty)
    {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    Integration.Measure.Chart.chartDensity g α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
      (((chartAtlasPOU I M α : M → ℝ)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2) ≤
      (chartDensitySupPou (I := I) (M := M) g α + 1) *
      (((chartAtlasPOU I M α : M → ℝ)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2) := by
  classical
  set x : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hx_def
  set ρ : ℝ := (chartAtlasPOU I M α : M → ℝ) x with hρ_def
  set dens : ℝ := Integration.Measure.Chart.chartDensity g α x with hdens_def
  have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  have hρ_nn : 0 ≤ ρ := (chartAtlasPOU I M).nonneg α x
  have hρ_sq_nn : 0 ≤ ρ ^ 2 := sq_nonneg _
  by_cases hρ_zero : ρ = 0
  · rw [show ρ ^ 2 = 0 from by rw [hρ_zero]; ring]
    simp
  · have hx_support : x ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
      subset_tsupport _ (Function.mem_support.mpr hρ_zero)
    have hy_image : (toEuclidean (E := E)).symm y ∈
        (extChartAt I α) '' (tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) := by
      refine ⟨x, hx_support, ?_⟩
      rw [hx_def]
      exact (extChartAt I α).right_inv hy_target
    have hdens_le : dens ≤ chartDensitySupPou (I := I) (M := M) g α := by
      rw [hdens_def, hx_def]
      exact chartDensitySupPou_le (I := I) (M := M) g α h_support_ne hy_image
    have hbound : dens ≤ chartDensitySupPou (I := I) (M := M) g α + 1 :=
      le_trans hdens_le (le_add_of_nonneg_right zero_le_one)
    exact mul_le_mul_of_nonneg_right hbound hρ_sq_nn

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
private lemma manifold_lintegral_pou_sq_normSq_eq_zero_of_empty
    {r s : ℕ} (g : SmoothRiemannianMetric I M)
    (T₀ : Π b : M, TensorRSSpace r s I b)
    (α : M)
    (h_support_empty :
      ¬ (tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty) :
    (fun x : M => (chartAtlasPOU I M α : M → ℝ) x ^ 2 *
        ‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2) = 0 := by
  classical
  rw [Set.not_nonempty_iff_eq_empty] at h_support_empty
  funext x
  have hρ_zero : (chartAtlasPOU I M α : M → ℝ) x = 0 := by
    have hx_notsupp : x ∉ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
      rw [h_support_empty]; exact Set.notMem_empty x
    exact image_eq_zero_of_notMem_tsupport hx_notsupp
  rw [hρ_zero]; simp

lemma ofReal_mul_le_of_mul_le_mul_right
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a * b ≤ c * b) :
    ENNReal.ofReal a * ENNReal.ofReal (b * d) ≤
      ENNReal.ofReal c * (ENNReal.ofReal b * ENNReal.ofReal d) := by
  calc
    ENNReal.ofReal a * ENNReal.ofReal (b * d)
        = (ENNReal.ofReal a * ENNReal.ofReal b) * ENNReal.ofReal d := by
          rw [ENNReal.ofReal_mul hb, mul_assoc]
    _ = ENNReal.ofReal (a * b) * ENNReal.ofReal d := by
      rw [ENNReal.ofReal_mul ha]
    _ ≤ ENNReal.ofReal (c * b) * ENNReal.ofReal d :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _
    _ = ENNReal.ofReal c * (ENNReal.ofReal b * ENNReal.ofReal d) := by
      rw [ENNReal.ofReal_mul hc, mul_assoc]

private lemma lintegral_ofReal_le_mul_finset_sum
    {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Finset ι) (N : ℝ) (hN : 0 ≤ N)
    (f : X → ℝ) (F : ι → X → ℝ)
    (hF_nonneg : ∀ i ∈ S, ∀ x, 0 ≤ F i x)
    (hF_meas : ∀ i ∈ S, Measurable (F i))
    (hbound : ∀ x, f x ≤ N * ∑ i ∈ S, F i x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤
      ENNReal.ofReal N * ∑ i ∈ S, ∫⁻ x, ENNReal.ofReal (F i x) ∂μ := by
  classical
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (N * ∑ i ∈ S, F i x) ∂μ :=
      lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hbound x))
    _ = ∫⁻ x, ENNReal.ofReal N * (∑ i ∈ S, ENNReal.ofReal (F i x)) ∂μ :=
      lintegral_congr (fun x => by
        rw [ENNReal.ofReal_mul hN,
          ENNReal.ofReal_sum_of_nonneg (fun i hi => hF_nonneg i hi x)])
    _ = ENNReal.ofReal N * ∫⁻ x, ∑ i ∈ S, ENNReal.ofReal (F i x) ∂μ := by
      rw [lintegral_const_mul']
      exact ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal N * ∑ i ∈ S, ∫⁻ x, ENNReal.ofReal (F i x) ∂μ :=
      congrArg (ENNReal.ofReal N * ·)
        (lintegral_finsetSum S
          (fun i hi => ENNReal.measurable_ofReal.comp (hF_meas i hi)))

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
theorem rawTensorConnLap_L2NormSq_le_chartSobolevRawNormPou
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g r s),
        Measurable
          (fun x : M =>
            ‖rawTensorConnLap (I := I) g r s
              (fun z : M => T.toSection z) x‖ ^ 2) →
          ∫⁻ x,
              (‖rawTensorConnLap (I := I) g r s
                  (fun z : M => T.toSection z) x‖ₑ : ℝ≥0∞) ^ 2
              ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
            ENNReal.ofReal
                (chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g) *
              chartSobolevRawNormPou (I := I) (M := M) g r s T := by
  classical
  refine ⟨chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g,
    chartSobolevRawNormPouBridgeConstant_nonneg (I := I) (M := M) g, ?_⟩
  intro T hraw_meas
  let T₀ : Π b : M, TensorRSSpace r s I b := fun z => T.toSection z
  let Sfin := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)
  let N : ℝ := Sfin.card
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let L : M → ℝ := fun x => ‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2
  let W : M → M → ℝ := fun α x => ((chartAtlasPOU I M α : M → ℝ) x) ^ 2
  let F : M → M → ℝ := fun α x => W α x * L x
  let inv : M → EuclN → M := fun α y =>
    (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let Q : M → EuclN → ℝ≥0∞ := fun α y =>
    ENNReal.ofReal (W α (inv α y)) *
      ENNReal.ofReal (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α
        (fun b => rawTensorConnLap (I := I) g r s T₀ b) y)
  let J : M → ℝ≥0∞ := fun α =>
    ∫⁻ y in chartTargetEuclid (I := I) (M := M) α, Q α y ∂(volume : Measure EuclN)
  let D : M → ℝ := fun α => chartDensitySupPou (I := I) (M := M) g α
  let cE : ℝ := Integration.Measure.Chart.euclideanHaarFactor E
  let C_inner : ℝ := cE * ∑ α ∈ Sfin, (D α + 1)
  have hcE_nn : 0 ≤ cE := (Integration.Measure.Chart.euclideanHaarFactor_pos (E := E)).le
  have hD_nn : ∀ α, 0 ≤ D α :=
    fun α => chartDensitySupPou_nonneg (I := I) (M := M) g α
  have h_int : ∫⁻ x, ENNReal.ofReal (L x) ∂μ ≤
      ENNReal.ofReal N * ∑ α ∈ Sfin, ∫⁻ x, ENNReal.ofReal (F α x) ∂μ :=
    lintegral_ofReal_le_mul_finset_sum μ Sfin N (Nat.cast_nonneg _) L F
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun α _ =>
        (((chartAtlasPOU I M α).contMDiff.continuous.measurable).pow_const 2).mul
          hraw_meas)
      (fun x => normSq_le_card_mul_sum_pou_sq_mul_normSq
        (I := I) (M := M) g T₀ x)
  have h_per_alpha : ∀ α ∈ Sfin,
      ∫⁻ x, ENNReal.ofReal (F α x) ∂μ ≤
        ENNReal.ofReal (cE * (D α + 1)) * J α := by
    intro α hα
    have h_support_ne : (tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty :=
      (Integration.Measure.Family.chartAtlasPOU_finset_mem.mp hα).mono (subset_tsupport _)
    have hpt : ∀ y, y ∈ chartTargetEuclid (I := I) (M := M) α →
        ENNReal.ofReal (Integration.Measure.Chart.chartDensity g α (inv α y)) *
            ENNReal.ofReal (F α (inv α y)) ≤ ENNReal.ofReal (D α + 1) * Q α y := by
      intro y hy
      dsimp only [Q]
      rw [← normSq_apply_eq_pushedNormSq (I := I) (M := M) g T₀ α hy]
      exact ofReal_mul_le_of_mul_le_mul_right (Real.sqrt_nonneg _) (sq_nonneg _)
        (add_nonneg (hD_nn α) zero_le_one)
        (chartDensity_mul_chartAtlasPOU_sq_le (I := I) (M := M) g α h_support_ne hy)
    have hchart :
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal (Integration.Measure.Chart.chartDensity g α (inv α y)) *
            ENNReal.ofReal (F α (inv α y)) ∂(volume : Measure EuclN) ≤
          ENNReal.ofReal (D α + 1) * J α := by
      calc
        _ ≤ ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal (D α + 1) * Q α y ∂(volume : Measure EuclN) :=
          setLIntegral_mono_ae' (Integration.Measure.Chart.chartTargetEuclid_measurableSet (I := I) (M := M) α)
            (Filter.Eventually.of_forall hpt)
        _ = ENNReal.ofReal (D α + 1) * J α := by
          rw [lintegral_const_mul']
          exact ENNReal.ofReal_ne_top
    calc
      _ = (Integration.Measure.Chart.euclideanHaarFactor E : ℝ≥0∞) *
          ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal (Integration.Measure.Chart.chartDensity g α (inv α y)) *
              ENNReal.ofReal (F α (inv α y)) ∂(volume : Measure EuclN) :=
        manifold_lintegral_pou_sq_normSq_eq_chartTarget
          (I := I) (M := M) g T₀ hraw_meas α
      _ ≤ (Integration.Measure.Chart.euclideanHaarFactor E : ℝ≥0∞) * (ENNReal.ofReal (D α + 1) * J α) :=
        mul_le_mul_right hchart _
      _ = ENNReal.ofReal (cE * (D α + 1)) * J α := by
        change (Integration.Measure.Chart.euclideanHaarFactor E : ℝ≥0∞) * (ENNReal.ofReal (D α + 1) * J α) =
          ENNReal.ofReal ((Integration.Measure.Chart.euclideanHaarFactor E : ℝ) * (D α + 1)) * J α
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _),
          ENNReal.ofReal_coe_nnreal, mul_assoc]
  have hterm : ∀ α ∈ Sfin, cE * (D α + 1) ≤ C_inner := by
    intro α hα
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun β => D β + 1)
        (fun β _ => add_nonneg (hD_nn β) zero_le_one) hα) hcE_nn
  have hsum : (∑ α ∈ Sfin, ∫⁻ x, ENNReal.ofReal (F α x) ∂μ) ≤
      ENNReal.ofReal C_inner * ∑ α ∈ Sfin, J α := by
    calc
      _ ≤ ∑ α ∈ Sfin, ENNReal.ofReal C_inner * J α :=
        Finset.sum_le_sum (fun α hα =>
          (h_per_alpha α hα).trans
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hterm α hα)) _))
      _ = ENNReal.ofReal C_inner * ∑ α ∈ Sfin, J α := by rw [Finset.mul_sum]
  have hconstant : ENNReal.ofReal N * ENNReal.ofReal C_inner =
      ENNReal.ofReal (chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g) := by
    rw [← ENNReal.ofReal_mul (show 0 ≤ N from Nat.cast_nonneg _)]
    rfl
  calc
    _ = ∫⁻ x, ENNReal.ofReal (L x) ∂μ := lintegral_congr (fun x => by
      change (‖rawTensorConnLap (I := I) g r s T₀ x‖ₑ : ℝ≥0∞) ^ 2 =
        ENNReal.ofReal (‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2])
    _ ≤ ENNReal.ofReal N * ∑ α ∈ Sfin, ∫⁻ x, ENNReal.ofReal (F α x) ∂μ := h_int
    _ ≤ ENNReal.ofReal N * (ENNReal.ofReal C_inner * ∑ α ∈ Sfin, J α) :=
      mul_le_mul_right hsum _
    _ = ENNReal.ofReal (chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g) *
        chartSobolevRawNormPou (I := I) (M := M) g r s T := by
      rw [← mul_assoc, hconstant]
      rfl

end Elliptic
end Analysis
end DifferentialGeometry

end
