module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ComponentL2.TensorSection
public import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.FiberFromModel

@[expose] public section

open DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace HebeyBlock

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Coordinates.Tensor.Components

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

local instance offCentreFibreTensorRSRiemannianNormedAddCommGroup
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

attribute [-instance] Bundle.continuousMultilinearMap.instNormedAddCommGroup
  Bundle.continuousMultilinearMap.instNormedSpace
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem tensorFiberNorm_sq_le_chartAlphaComponents_on_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K : Set M} (hK : IsCompact K) (hKsub : K ⊆ (chartAt H α).source) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : SmoothCcTensor g r s), ∀ x ∈ K,
        ‖T.toSection x‖ ^ 2 ≤
          C *
            ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
              ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx x) ^ 2 := by
  classical
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
  obtain ⟨C₀, hC₀_pos, hC₀_bound⟩ :=
    tensorRSChartFiberFromModel_opNorm_isBounded_on_compact
      (I := I) (M := M) g r s α hK hKsub
  set B : ℝ :=
    Spectral.Tensor.Estimates.ComponentL2.midxPairCard (E := E) r s *
      (tensorChartBasisNormConstant (E := E) r s) ^ 2 with hB_def
  have hB_nn : 0 ≤ B := by
    rw [hB_def]
    exact mul_nonneg (Spectral.Tensor.Estimates.ComponentL2.midxPairCard_nonneg (E := E) r s)
      (sq_nonneg _)
  refine ⟨C₀ ^ 2 * B + 1, by positivity, ?_⟩
  intro T x hxK
  have hx_source : x ∈ (chartAt H α).source := hKsub hxK
  have hx_tan_α : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) α]; exact hx_source
  have hx_α_RS : x ∈ (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet := ⟨hx_tan_α, hx_tan_α⟩
  set v : TensorRSModel r s ℝ E :=
    tensorTrivProj (I := I) (M := M) g r s T α x with hv_def
  have hv_eq :
      v = (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ x
            (T.toSection x) := rfl
  have h_recover :
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).symmL ℝ x v =
        T.toSection x := by
    rw [hv_eq]
    exact Trivialization.symmL_continuousLinearMapAt
      (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α) hx_α_RS (T.toSection x)
  have h_opnorm : ‖T.toSection x‖ ≤ C₀ * ‖v‖ := by
    have h := hC₀_bound x hxK v
    rwa [h_recover] at h
  have h_alg :
      ‖v‖ ^ 2 ≤
        B *
          ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
            ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx x) ^ 2 := by
    have h_base :=
      Spectral.Tensor.Estimates.ComponentL2.tensorRSModel_norm_sq_le_sum_projection_sq (E := E) r s v
    have h_proj_eq : ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        tensorChartComponentProjection (E := E) r s Idx Jdx v =
          tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx x := by
      intro Idx Jdx
      rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentRaw_def, hv_def]
    calc ‖v‖ ^ 2
        ≤ Spectral.Tensor.Estimates.ComponentL2.midxPairCard (E := E) r s *
            (tensorChartBasisNormConstant (E := E) r s) ^ 2 *
            ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
              ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                (tensorChartComponentProjection (E := E) r s Idx Jdx v) ^ 2 := h_base
      _ = B *
            ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
              ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx x) ^ 2 := by
          simp only [hB_def, h_proj_eq]
  set RawSq : ℝ :=
    ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
      ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
        (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx x) ^ 2
    with hRawSq_def
  have hRawSq_nn : 0 ≤ RawSq := by
    rw [hRawSq_def]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h_sec_nn : 0 ≤ ‖T.toSection x‖ := norm_nonneg _
  have hC₀_nn : 0 ≤ C₀ := le_of_lt hC₀_pos
  have h_sq_op : ‖T.toSection x‖ ^ 2 ≤ (C₀ * ‖v‖) ^ 2 := by
    have hCv_nn : 0 ≤ C₀ * ‖v‖ := mul_nonneg hC₀_nn (norm_nonneg _)
    have := mul_le_mul h_opnorm h_opnorm h_sec_nn hCv_nn
    simpa [sq] using this
  have h_chain : ‖T.toSection x‖ ^ 2 ≤ C₀ ^ 2 * B * RawSq := by
    calc ‖T.toSection x‖ ^ 2
        ≤ (C₀ * ‖v‖) ^ 2 := h_sq_op
      _ = C₀ ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ C₀ ^ 2 * (B * RawSq) := by
          have h_alg' : ‖v‖ ^ 2 ≤ B * RawSq := by rw [hRawSq_def]; exact h_alg
          exact mul_le_mul_of_nonneg_left h_alg' (sq_nonneg C₀)
      _ = C₀ ^ 2 * B * RawSq := by ring
  have h_slack : C₀ ^ 2 * B * RawSq ≤ (C₀ ^ 2 * B + 1) * RawSq := by
    have h1 : C₀ ^ 2 * B * RawSq + 0 ≤ C₀ ^ 2 * B * RawSq + 1 * RawSq := by
      have : (0 : ℝ) ≤ 1 * RawSq := by simpa using hRawSq_nn
      linarith
    calc C₀ ^ 2 * B * RawSq
        = C₀ ^ 2 * B * RawSq + 0 := by ring
      _ ≤ C₀ ^ 2 * B * RawSq + 1 * RawSq := h1
      _ = (C₀ ^ 2 * B + 1) * RawSq := by ring
  exact h_chain.trans h_slack

end HebeyBlock
end Sobolev
end Analysis
end DifferentialGeometry

end
