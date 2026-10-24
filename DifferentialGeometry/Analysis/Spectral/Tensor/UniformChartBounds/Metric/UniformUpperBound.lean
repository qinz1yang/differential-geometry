import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Jacobian
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.JinvContinuity
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.InnerBridge
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.LowerAllUpperIndices
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Bundle.SectionRegularity
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import DifferentialGeometry.Analysis.InnerProductSpace.Matrix.UniformQuadraticForm

open DifferentialGeometry.TensorMetric
  (modelInnerAt)

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [InnerProductSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [InnerProductSpace ℝ E] [T2Space M] in
theorem g_inner_sqrt_uniform_upper_bound_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K_base : Set M} (hK_base : IsCompact K_base)
    (hK_sub : K_base ⊆ (chartAt H α).source) :
    ∃ K : ℝ, 0 < K ∧ ∀ b ∈ K_base, ∀ v : E,
      Real.sqrt (DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v) ≤ K * ‖v‖ := by
  classical
  have hK_sub_base : K_base ⊆ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [show ((trivializationAt E (TangentSpace I) α).baseSet : Set M) =
        (chartAt H α).source from
      trivializationAt_baseSet_eq_chartAt_source (I := I) (M := M) α]
    exact hK_sub
  obtain ⟨C, hC, hbound⟩ :=
    Matrix.exists_quadraticForm_upper_bound_on_compact
      (X := M) (n := Fin (Module.finrank ℝ E)) hK_base
      (fun b => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b)
      (fun i j =>
        (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn
          (I := I) g α i j).continuousOn.mono hK_sub_base)
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let eL : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := e.toContinuousLinearMap
  let D : ℝ := C * ‖eL‖ ^ 2
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    exact mul_nonneg hC (sq_nonneg _)
  refine ⟨Real.sqrt D + 1, ?_, ?_⟩
  · have hsqrt_nonneg : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
    linarith
  intro b hb v
  let ξ : Fin (Module.finrank ℝ E) → ℝ :=
    fun i => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr v i
  have hrepr :
      (∑ i : Fin (Module.finrank ℝ E),
        ξ i • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) = v := by
    simpa [ξ] using
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr v
  have hmap : e v =
      ∑ i : Fin (Module.finrank ℝ E), ξ i • EuclideanSpace.single i (1 : ℝ) := by
    calc e v = e (∑ i : Fin (Module.finrank ℝ E),
        ξ i • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) := by
          rw [hrepr]
      _ = ∑ i : Fin (Module.finrank ℝ E),
          ξ i • e (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) := by
          simp
      _ = ∑ i : Fin (Module.finrank ℝ E), ξ i • EuclideanSpace.single i (1 : ℝ) := by
          simp [e, DifferentialGeometry.Tensor.Coordinates.chartModelBasis_apply]
  have hofLp_sum :
      (∑ i : Fin (Module.finrank ℝ E),
        ξ i • EuclideanSpace.single i (1 : ℝ)).ofLp =
        ∑ i : Fin (Module.finrank ℝ E),
          ξ i • (EuclideanSpace.single i (1 : ℝ)).ofLp := by
    change (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ))
      (∑ i : Fin (Module.finrank ℝ E),
        ξ i • EuclideanSpace.single i (1 : ℝ)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  have hsingle_sum : ∀ i : Fin (Module.finrank ℝ E),
      (∑ j : Fin (Module.finrank ℝ E),
        ξ j • (EuclideanSpace.single j (1 : ℝ)).ofLp) i = ξ i := by
    intro i
    rw [Fintype.sum_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Pi.smul_apply, PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro j _ hji
      rw [Pi.smul_apply, PiLp.ofLp_single, Pi.single_eq_of_ne' hji, smul_zero]
  have hcoord :
      (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) = ‖e v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rw [hmap, hofLp_sum]
    exact (Finset.sum_congr rfl fun i _ => by rw [hsingle_sum i]).symm
  have hq : DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i j *
            ξ i * ξ j := by
    rw [DifferentialGeometry.Tensor.Coordinates.chartGramBilin_apply]
    rfl
  have hle_q : DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v ≤
      D * ‖v‖ ^ 2 := by
    rw [hq]
    have hbq := hbound b hb ξ
    rw [hcoord] at hbq
    have hsqrt_norm : ‖e v‖ ^ 2 ≤ ‖eL‖ ^ 2 * ‖v‖ ^ 2 := by
      calc ‖e v‖ ^ 2 ≤ (‖eL‖ * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (eL.le_opNorm v) 2
        _ = ‖eL‖ ^ 2 * ‖v‖ ^ 2 := by ring
    calc (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i j *
              ξ i * ξ j)
        ≤ C * ‖e v‖ ^ 2 := hbq
      _ ≤ C * (‖eL‖ ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsqrt_norm hC
      _ = D * ‖v‖ ^ 2 := by
          dsimp [D]
          ring
  have hsqrt_le :
      Real.sqrt (DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v) ≤
        Real.sqrt D * ‖v‖ := by
    calc Real.sqrt (DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v)
        ≤ Real.sqrt (D * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hle_q
      _ = Real.sqrt D * ‖v‖ := by
          rw [Real.sqrt_mul hD_nonneg, Real.sqrt_sq (norm_nonneg _)]
  have hstep : Real.sqrt D * ‖v‖ ≤ (Real.sqrt D + 1) * ‖v‖ := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
    nlinarith [norm_nonneg v]
  exact hsqrt_le.trans hstep

omit [InnerProductSpace ℝ E] [T2Space M] in
theorem g_inner_chartJinv_sqrt_uniform_upper_bound_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K_base : Set M} (hK_base : IsCompact K_base)
    (hK_sub : K_base ⊆ (chartAt H α).source) :
    ∃ K : ℝ, 0 < K ∧ ∀ b ∈ K_base, ∀ v : E,
      Real.sqrt (modelInnerAt (I := I) (M := M) g b
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b v)
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b v)) ≤ K * ‖v‖ := by
  obtain ⟨K, hK_pos, h⟩ :=
    g_inner_sqrt_uniform_upper_bound_on_compact
      (I := I) (M := M) g α hK_base hK_sub
  refine ⟨K, hK_pos, ?_⟩
  intro b hb v
  rw [← DifferentialGeometry.Tensor.Coordinates.chartGramBilin_eq_innerJinv (I := I) (M := M) g α b v v]
  exact h b hb v

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
