module

public import DifferentialGeometry.Analysis.Elliptic.MetricExtension
public import DifferentialGeometry.Analysis.Sobolev.Chart.Defs
public import DifferentialGeometry.Analysis.Integration.Lp.FiniteSum
public import DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated.BilinearH1Compl
public import DifferentialGeometry.Analysis.Integration.L2.CompactSupport
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
public import DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS.Basic
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Riemannian
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Tensor.TensorRSRiemannian
open DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma eLpNorm_volume_restrict_contDiffOn_mul_le
    (α : M)
    {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α))
    {K : Set EuclN} (hK_compact : IsCompact K) (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (w : EuclN → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      eLpNorm (fun y => c y * w y) 2 ((volume : Measure EuclN).restrict K)
        ≤ ENNReal.ofReal C *
          eLpNorm w 2 ((volume : Measure EuclN).restrict K) := by
  classical
  set μ : Measure EuclN := (volume : Measure EuclN).restrict K with hμ_def
  have hcontOn_K : ContinuousOn c K := hc.continuousOn.mono hK_in
  have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖c y‖ ≤ C := by
    by_cases hK_empty : K = ∅
    · exact ⟨0, le_refl _, fun y hy => absurd (hK_empty ▸ hy) (Set.notMem_empty y)⟩
    · obtain ⟨C₀, hC₀⟩ := hK_compact.bddAbove_image hcontOn_K.norm
      exact ⟨max C₀ 0, le_max_right _ _,
        fun y hy => (hC₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨C₀, _, hC₀_bd⟩ := hbdd
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_nn : 0 ≤ C := hC_pos.le
  have hC_bd : ∀ y ∈ K, ‖c y‖ ≤ C :=
    fun y hy => (hC₀_bd y hy).trans (le_max_left _ _)
  refine ⟨C, hC_nn, ?_⟩
  by_cases hw : AEStronglyMeasurable w μ
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hw,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  have hcw : AEStronglyMeasurable (fun y => c y * w y) μ :=
    (hcontOn_K.aestronglyMeasurable hK_meas).mul hw
  have h_dom : ∀ᵐ y ∂μ, ‖c y * w y‖ ≤ ‖(C : ℝ) • w y‖ := by
    rw [hμ_def, ae_restrict_iff' hK_meas]
    refine Filter.Eventually.of_forall (fun y hyK => ?_)
    have hlhs : ‖c y * w y‖ = ‖c y‖ * ‖w y‖ := norm_mul _ _
    have hrhs : ‖(C : ℝ) • w y‖ = C * ‖w y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC_nn]
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right (hC_bd y hyK) (norm_nonneg _)
  have h_mono :
      eLpNorm (fun y => c y * w y) 2 μ ≤ eLpNorm (fun y => (C : ℝ) • w y) 2 μ :=
    eLpNorm_mono_ae hcw h_dom
  have h_smul :
      eLpNorm (fun y => (C : ℝ) • w y) 2 μ
        = ENNReal.ofReal C * eLpNorm w 2 μ := by
    have h := eLpNorm_const_smul (μ := μ) (p := 2) (C : ℝ) w
    rw [Real.enorm_of_nonneg hC_nn] at h
    change eLpNorm (fun y => (C : ℝ) • w y) 2 μ =
      ENNReal.ofReal C * eLpNorm w 2 μ at h
    exact h
  calc
    eLpNorm (fun y => c y * w y) 2 μ
        ≤ eLpNorm (fun y => (C : ℝ) • w y) 2 μ := h_mono
    _ = ENNReal.ofReal C * eLpNorm w 2 μ := h_smul

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma eLpNorm_sum_le_const_mul_aggregate
    {ι : Type*} [Fintype ι] {μ : Measure EuclN} (F : ι → EuclN → ℝ)
    (A : ℝ≥0∞)
    (hbd : ∀ j : ι, ∃ C : ℝ, 0 ≤ C ∧ eLpNorm (F j) 2 μ ≤ ENNReal.ofReal C * A) :
    ∃ C : ℝ, 0 ≤ C ∧
      eLpNorm (fun y => ∑ j : ι, F j y) 2 μ ≤ ENNReal.ofReal C * A := by
  simpa using DifferentialGeometry.Analysis.Integration.Lp.exists_eLpNorm_sum_le_mul_uniform
    (μ := μ) (ν := Unit) (F := fun j (_ : Unit) => F j) (A := fun _ => A)
    (fun j => by
      obtain ⟨C, hC_nn, hC⟩ := hbd j
      exact ⟨C, hC_nn, fun _ => hC⟩)

section MainBoundUniform

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma eLpNorm_volume_restrict_contDiffOn_mul_le_uniform
    (α : M)
    {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α))
    {K : Set EuclN} (hK_compact : IsCompact K) (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : EuclN → ℝ,
      eLpNorm (fun y => c y * w y) 2 ((volume : Measure EuclN).restrict K)
        ≤ ENNReal.ofReal C *
          eLpNorm w 2 ((volume : Measure EuclN).restrict K) := by
  classical
  set μ : Measure EuclN := (volume : Measure EuclN).restrict K with hμ_def
  have hcontOn_K : ContinuousOn c K := hc.continuousOn.mono hK_in
  have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖c y‖ ≤ C := by
    by_cases hK_empty : K = ∅
    · exact ⟨0, le_refl _, fun y hy => absurd (hK_empty ▸ hy) (Set.notMem_empty y)⟩
    · obtain ⟨C₀, hC₀⟩ := hK_compact.bddAbove_image hcontOn_K.norm
      exact ⟨max C₀ 0, le_max_right _ _,
        fun y hy => (hC₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨C₀, _, hC₀_bd⟩ := hbdd
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_nn : 0 ≤ C := hC_pos.le
  have hC_bd : ∀ y ∈ K, ‖c y‖ ≤ C :=
    fun y hy => (hC₀_bd y hy).trans (le_max_left _ _)
  refine ⟨C, hC_nn, fun w => ?_⟩
  by_cases hw : AEStronglyMeasurable w μ
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hw,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  have hcw : AEStronglyMeasurable (fun y => c y * w y) μ :=
    (hcontOn_K.aestronglyMeasurable hK_meas).mul hw
  have h_dom : ∀ᵐ y ∂μ, ‖c y * w y‖ ≤ ‖(C : ℝ) • w y‖ := by
    rw [hμ_def, ae_restrict_iff' hK_meas]
    refine Filter.Eventually.of_forall (fun y hyK => ?_)
    have hlhs : ‖c y * w y‖ = ‖c y‖ * ‖w y‖ := norm_mul _ _
    have hrhs : ‖(C : ℝ) • w y‖ = C * ‖w y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC_nn]
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right (hC_bd y hyK) (norm_nonneg _)
  have h_mono :
      eLpNorm (fun y => c y * w y) 2 μ ≤ eLpNorm (fun y => (C : ℝ) • w y) 2 μ :=
    eLpNorm_mono_ae hcw h_dom
  have h_smul :
      eLpNorm (fun y => (C : ℝ) • w y) 2 μ
        = ENNReal.ofReal C * eLpNorm w 2 μ := by
    have h := eLpNorm_const_smul (μ := μ) (p := 2) (C : ℝ) w
    rw [Real.enorm_of_nonneg hC_nn] at h
    change eLpNorm (fun y => (C : ℝ) • w y) 2 μ =
      ENNReal.ofReal C * eLpNorm w 2 μ at h
    exact h
  calc
    eLpNorm (fun y => c y * w y) 2 μ
        ≤ eLpNorm (fun y => (C : ℝ) • w y) 2 μ := h_mono
    _ = ENNReal.ofReal C * eLpNorm w 2 μ := h_smul

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma eLpNorm_sum_le_const_mul_aggregate_uniform
    {ι : Type*} [Fintype ι] {ν : Type*} {μ : Measure EuclN}
    (F : ι → ν → EuclN → ℝ) (A : ν → ℝ≥0∞)
    (hbd : ∀ j : ι, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ν, eLpNorm (F j n) 2 μ ≤ ENNReal.ofReal C * A n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ν,
        eLpNorm (fun y => ∑ j : ι, F j n y) 2 μ ≤ ENNReal.ofReal C * A n :=
  DifferentialGeometry.Analysis.Integration.Lp.exists_eLpNorm_sum_le_mul_uniform F A hbd

end MainBoundUniform

section SharpAtomBounds

omit [CompleteSpace E] in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma chosenWp_memLp_volume_restrict
    (b : Fin (Module.finrank ℝ E)) (w : EuclN → ℝ) {Ω K : Set EuclN}
    (hK_meas : MeasurableSet K) (hK_in : K ⊆ Ω) :
    MemLp (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 b w Ω) 2
      ((volume : Measure EuclN).restrict K) := by
  classical
  have h_global : MemLp (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 b w Ω)
      2 ((volume : Measure EuclN).restrict Ω) := by
    by_cases hw : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 w Ω
    · exact chosenWeakPartialOrZero_memLp_of_mem hw b
    · rw [chosenWeakPartialOrZero_of_not_mem hw b]
      exact MemLp.zero
  have h_eq : ((volume : Measure EuclN).restrict Ω).restrict K =
      (volume : Measure EuclN).restrict K := by
    rw [Measure.restrict_restrict hK_meas]
    exact congrArg _ (Set.inter_eq_self_of_subset_left hK_in)
  exact h_eq ▸ h_global.restrict K

end SharpAtomBounds

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
