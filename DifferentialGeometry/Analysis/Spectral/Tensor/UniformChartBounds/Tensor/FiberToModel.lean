module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Topology.VectorBundle.Hom
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Separation.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.TensorRSContRiemannianBundle
public import DifferentialGeometry.Geometry.TensorField.BundleTrivialization.TensorRSBundleTransition
public import DifferentialGeometry.Topology.VectorBundle.Trivialization.OpNorm

@[expose] public section

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor.ChartTensor.Inner
open DifferentialGeometry.Geometry.TensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

local instance tensorRSChartFiberToModelRiemannianNormedAddCommGroup
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

attribute [-instance] Bundle.continuousMultilinearMap.instNormedAddCommGroup
  Bundle.continuousMultilinearMap.instNormedSpace
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorRSChartFiberToModel_local_bound
    (r s : ℕ) (α y₀ b : M)
    [Bundle.RiemannianBundle (fun x : M => TensorRSSpace r s I x)]
    (hb_y₀_source : b ∈ (chartAt H y₀).source)
    (hb_α_source : b ∈ (chartAt H α).source)
    (C₁ C₂ : ℝ) (hC₂_nn : 0 ≤ C₂)
    (h_clm_norm_le : ‖(trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) y₀).continuousLinearMapAt ℝ b‖ ≤ C₁)
    (h_cc_norm_le : ‖((trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) y₀).coordChangeL ℝ
      (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α) b :
      TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)‖ ≤ C₂)
    (T : TensorRSSpace r s I b) :
    ‖((trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b T :
      TensorRSModel r s ℝ E)‖ ≤ C₂ * C₁ * ‖T‖ := by
  have hb_tan_y₀ : b ∈ (trivializationAt E (TangentSpace I) y₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) y₀]
    exact hb_y₀_source
  have hb_tan_α : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) α]
    exact hb_α_source
  have hb_y₀_RS : b ∈ (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) y₀).baseSet := ⟨hb_tan_y₀, hb_tan_y₀⟩
  have hb_α_RS : b ∈ (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet := ⟨hb_tan_α, hb_tan_α⟩
  set ey₀ := trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) y₀
  set eα := trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) α
  have h_cc_apply :
      (ey₀.coordChangeL ℝ eα b
          : TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)
        (ey₀.continuousLinearMapAt ℝ b T) =
      eα.continuousLinearMapAt ℝ b
        (ey₀.symmL ℝ b (ey₀.continuousLinearMapAt ℝ b T)) := by
    change (ey₀.coordChangeL ℝ eα b) (ey₀.continuousLinearMapAt ℝ b T) = _
    rw [Trivialization.coordChangeL_apply _ _ ⟨hb_y₀_RS, hb_α_RS⟩]
    rw [← Bundle.Trivialization.symmL_apply (R := ℝ) ey₀ hb_y₀_RS
      (ey₀.continuousLinearMapAt ℝ b T)]
    simp only [Bundle.Trivialization.continuousLinearMapAt_apply,
      Bundle.Trivialization.coe_linearMapAt_of_mem _ hb_α_RS,
      Bundle.Trivialization.coe_linearMapAt_of_mem _ hb_y₀_RS]
  have h_inv : ey₀.symmL ℝ b (ey₀.continuousLinearMapAt ℝ b T) = T :=
    Trivialization.symmL_continuousLinearMapAt (R := ℝ) ey₀ hb_y₀_RS T
  have h_factor :
      (eα.continuousLinearMapAt ℝ b T : TensorRSModel r s ℝ E) =
      (ey₀.coordChangeL ℝ eα b
          : TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)
        (ey₀.continuousLinearMapAt ℝ b T) := by
    rw [h_cc_apply, h_inv]
  have h_norm_clm_T : ‖ey₀.continuousLinearMapAt ℝ b T‖ ≤ C₁ * ‖T‖ :=
    (ey₀.continuousLinearMapAt ℝ b).le_opNorm T |>.trans
      (mul_le_mul_of_nonneg_right h_clm_norm_le (norm_nonneg _))
  calc
    ‖(eα.continuousLinearMapAt ℝ b T : TensorRSModel r s ℝ E)‖
        ≤ ‖(ey₀.coordChangeL ℝ eα b :
            TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)‖ *
          ‖ey₀.continuousLinearMapAt ℝ b T‖ := by
            rw [h_factor]
            exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ C₂ * ‖ey₀.continuousLinearMapAt ℝ b T‖ :=
      mul_le_mul_of_nonneg_right h_cc_norm_le (norm_nonneg _)
    _ ≤ C₂ * (C₁ * ‖T‖) :=
      mul_le_mul_of_nonneg_left h_norm_clm_T hC₂_nn
    _ = C₂ * C₁ * ‖T‖ := by ring

attribute [-instance] Bundle.continuousMultilinearMap.instNormedAddCommGroup
  Bundle.continuousMultilinearMap.instNormedSpace
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_W_and_constant
    (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (α y₀ : M) (h_y₀_α : y₀ ∈ (chartAt H α).source) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
    ∃ W : Set M, IsOpen W ∧ y₀ ∈ W ∧ ∃ N : ℝ, 0 < N ∧ ∀ b ∈ W,
      ∀ T : TensorRSSpace r s I b,
        ‖((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b T :
            TensorRSModel r s ℝ E)‖ ≤ N * ‖T‖ := by
  classical
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
  have hICRB : IsContinuousRiemannianBundle (TensorRSModel r s ℝ E)
      (fun b : M => TensorRSSpace r s I b) :=
    tensorRS_isContinuousRiemannianBundle (I := I) (M := M) g r s
  obtain ⟨C₁, hC₁_pos, hC₁_ev⟩ :=
    eventually_norm_trivializationAt_lt (TensorRSModel r s ℝ E)
      (fun b : M => TensorRSSpace r s I b) y₀
  set ccF : M → (TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E) := fun b =>
    (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) y₀).coordChangeL ℝ
      (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α) b with hccF_def
  have hy₀_y₀ : y₀ ∈ (chartAt H y₀).source := mem_chart_source H y₀
  have h_cc_continuousAt : ContinuousAt ccF y₀ :=
    BundleTrivialization.tensorRS_coordChangeL_continuousAt (I := I) r s y₀ α y₀ hy₀_y₀ h_y₀_α
  have h_norm_continuousAt : ContinuousAt (fun b => ‖ccF b‖) y₀ :=
    continuous_norm.continuousAt.comp h_cc_continuousAt
  set C₂ : ℝ := ‖ccF y₀‖ + 1 with hC₂_def
  have hC₂_pos : 0 < C₂ := by
    rw [hC₂_def]; positivity
  have h_cc_ev : ∀ᶠ b in 𝓝 y₀, ‖ccF b‖ < C₂ := by
    have h_lt : ‖ccF y₀‖ < C₂ := by
      rw [hC₂_def]
      exact lt_add_of_pos_right _ zero_lt_one
    have h_mem_nhds : Set.Iio C₂ ∈ 𝓝 ‖ccF y₀‖ := Iio_mem_nhds h_lt
    exact h_norm_continuousAt h_mem_nhds
  rcases (Filter.eventually_iff_exists_mem.mp hC₁_ev) with ⟨U₁, hU₁_nhd, hU₁_bound⟩
  rcases mem_nhds_iff.mp hU₁_nhd with ⟨V₁, hV₁_sub, hV₁_open, hV₁_mem⟩
  rcases (Filter.eventually_iff_exists_mem.mp h_cc_ev) with ⟨U₂, hU₂_nhd, hU₂_bound⟩
  rcases mem_nhds_iff.mp hU₂_nhd with ⟨V₂, hV₂_sub, hV₂_open, hV₂_mem⟩
  refine ⟨V₁ ∩ V₂ ∩ (chartAt H y₀).source ∩ (chartAt H α).source,
    ((hV₁_open.inter hV₂_open).inter (chartAt H y₀).open_source).inter
      (chartAt H α).open_source,
    ⟨⟨⟨hV₁_mem, hV₂_mem⟩, hy₀_y₀⟩, h_y₀_α⟩, ?_⟩
  refine ⟨C₂ * C₁, by positivity, ?_⟩
  intro b hb T
  obtain ⟨⟨⟨hb_V₁, hb_V₂⟩, hb_y₀_source⟩, hb_α_source⟩ := hb
  have h_clm_norm_lt : ‖(trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) y₀).continuousLinearMapAt ℝ b‖ < C₁ :=
    hU₁_bound b (hV₁_sub hb_V₁)
  have h_clm_norm_le : ‖(trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) y₀).continuousLinearMapAt ℝ b‖ ≤ C₁ :=
    le_of_lt h_clm_norm_lt
  have h_cc_norm_lt : ‖ccF b‖ < C₂ := hU₂_bound b (hV₂_sub hb_V₂)
  have h_cc_norm_le : ‖ccF b‖ ≤ C₂ := le_of_lt h_cc_norm_lt
  change ‖((trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) y₀).coordChangeL ℝ
    (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α) b :
    TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)‖ ≤ C₂ at h_cc_norm_le
  exact tensorRSChartFiberToModel_local_bound (I := I) r s α y₀ b
    hb_y₀_source hb_α_source C₁ C₂ (le_of_lt hC₂_pos) h_clm_norm_le h_cc_norm_le T

attribute [-instance] Bundle.continuousMultilinearMap.instNormedAddCommGroup
  Bundle.continuousMultilinearMap.instNormedSpace
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorRSChartFiberToModel_opNorm_isBounded_on_compact
    (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (α : M) {K : Set M} (hK : IsCompact K)
    (hKsub : K ⊆ (chartAt H α).source) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ K, ∀ T : TensorRSSpace r s I b,
      ‖((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b T :
          TensorRSModel r s ℝ E)‖ ≤ C * ‖T‖ := by
  classical
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
  have hKbase : K ⊆ (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet := by
    intro b hb
    have hb_tan : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) α]
      exact hKsub hb
    exact ⟨hb_tan, hb_tan⟩
  obtain ⟨C, hCpos, hC⟩ := Bundle.Trivialization.exists_opNorm_le_on_compact
    (F := TensorRSModel r s ℝ E) (E := fun b : M => TensorRSSpace r s I b)
    (e := trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α) hK hKbase
  refine ⟨C, hCpos, fun b hb T => ?_⟩
  calc ‖((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b T :
          TensorRSModel r s ℝ E)‖
      ≤ ‖(trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b‖ * ‖T‖ :=
        ContinuousLinearMap.le_opNorm _ T
    _ ≤ C * ‖T‖ := mul_le_mul_of_nonneg_right (hC b hb).1 (norm_nonneg T)

end DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds

end
