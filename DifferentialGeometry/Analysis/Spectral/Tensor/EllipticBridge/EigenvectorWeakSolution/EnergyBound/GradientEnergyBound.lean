module

public import DifferentialGeometry.Analysis.Integration.L2.CovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.WeakPartials
public import DifferentialGeometry.Analysis.InnerProductSpace.QuadraticForm
import all DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.L2Approximation

@[expose] public section

open DifferentialGeometry.Analysis.Spectral
noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Analysis.Spectral in
private lemma tensorResolventL2_eigenbasisVec_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    tensorResolventL2 (I := I) (M := M) g r s
        (tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i) =
      i.fst.val • tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i :=
  (mem_tensorResolventEigenspace_iff (I := I) (M := M) g r s i.fst.val
      (tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i)).mp
    (tensorResolventEigenbasisVec_mem (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M)
        g r s) i)

open DifferentialGeometry.Analysis.Spectral in
lemma norm_tensorResolventEigenbasisVec_eq_one
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i‖ = 1 :=
  (tensorResolventEigenbasisVec_orthonormal (I := I) (M := M)
    (g := g) (r := r) (s := s)
    (tensorResolventL2_isCompactOperator (I := I) (M := M)
      g r s)).norm_eq_one i

open DifferentialGeometry.Analysis.Spectral in
theorem eigenvectorResolvent_h1NormSq_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖eigenvectorResolvent (I := I) (M := M) g r s i‖ ^ 2 =
      i.fst.val *
        ‖tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i‖ ^ 2 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set φ := tensorResolventEigenbasisVec (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i
    with hφ
  set Rφ := tensorResolvent (I := I) (M := M) g r s φ with hRφ
  have h_eig :
      eigenvectorResolvent (I := I) (M := M) g r s i = Rφ := by
    rw [eigenvectorResolvent, hRφ, hφ]
  rw [h_eig]
  have hT : (TensorH1ComplToTensorL2 (I := I) (M := M) g r s).comp
      (tensorResolvent (I := I) (M := M) g r s) φ = i.fst.val • φ := by
    rw [ContinuousLinearMap.comp_apply, ← tensorResolventL2_apply (I := I) (M := M) g r s φ]
    exact tensorResolventL2_eigenbasisVec_eq
      (I := I) (M := M) g r s i
  have hR : inner ℝ Rφ Rφ =
      inner ℝ ((TensorH1ComplToTensorL2 (I := I) (M := M) g r s).comp
        (tensorResolvent (I := I) (M := M) g r s) φ) φ := by
    rw [ContinuousLinearMap.comp_apply]
    simpa [hRφ] using
      tensorResolvent_inner_eq_lpFunctional (I := I) (M := M) g r s φ Rφ
  have hmain :=
    DifferentialGeometry.Analysis.norm_sq_eq_eigenvalue_mul_norm_sq_of_inner_self_eq
      (R := tensorResolvent (I := I) (M := M) g r s)
      (T := (TensorH1ComplToTensorL2 (I := I) (M := M) g r s).comp
        (tensorResolvent (I := I) (M := M) g r s))
      (φ := φ) (μ := i.fst.val) hR hT
  simpa [hRφ] using hmain

open DifferentialGeometry.Analysis.Spectral in
theorem eigenvectorResolvent_h1Norm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖eigenvectorResolvent (I := I) (M := M) g r s i‖ ≤
      Real.sqrt i.fst.val *
        ‖tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i‖ := by
  have h_sq := eigenvectorResolvent_h1NormSq_eq
    (I := I) (M := M) g r s i
  have hμ_pos : 0 < i.fst.val :=
    (tensorResolvent_eigenvalue_mem_unit_interval (I := I) (M := M) g r s
      (tensorResolventEigenbasisVec_mem (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i)
      (by
        intro h_zero
        have h_norm := norm_tensorResolventEigenbasisVec_eq_one
          (I := I) (M := M) g r s i
        rw [h_zero, norm_zero] at h_norm
        exact one_ne_zero h_norm.symm)).1
  have hμ_nn : 0 ≤ i.fst.val := le_of_lt hμ_pos
  have h_rhs_nn :
      0 ≤ Real.sqrt i.fst.val *
        ‖tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have h_rhs_sq :
      (Real.sqrt i.fst.val *
          ‖tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖) ^ 2 =
        i.fst.val *
          ‖tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hμ_nn]
  have h_le_sq :
      ‖eigenvectorResolvent (I := I) (M := M) g r s i‖ ^ 2 ≤
        (Real.sqrt i.fst.val *
          ‖tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖) ^ 2 := by
    rw [h_rhs_sq]; exact le_of_eq h_sq
  exact (abs_le_of_sq_le_sq' h_le_sq h_rhs_nn).2

open DifferentialGeometry.Analysis.Spectral in
theorem tensorCovGradL2Compl_eigenvectorResolvent_l2Norm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖tensorCovGradL2Compl (I := I) (M := M) g r s
        (eigenvectorResolvent (I := I) (M := M) g r s i)‖ ≤
      Real.sqrt i.fst.val *
        ‖tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i‖ := by
  have h_grad :
      ‖tensorCovGradL2Compl (I := I) (M := M) g r s
          (eigenvectorResolvent (I := I) (M := M) g r s i)‖ ≤
        ‖eigenvectorResolvent (I := I) (M := M) g r s i‖ :=
    tensorCovGradL2Compl_apply_norm_le (I := I) (M := M) g r s
      (eigenvectorResolvent (I := I) (M := M) g r s i)
  exact h_grad.trans
    (eigenvectorResolvent_h1Norm_le (I := I) (M := M) g r s i)

private lemma eigenvectorChartPartialCLM_norm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E))
    (x : TensorH1Compl g r s) :
    ‖eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k x‖ ≤
      ‖eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k‖ * ‖x‖ :=
  (eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k).le_opNorm x

open DifferentialGeometry.Analysis.Spectral in
theorem eigenvectorChartWeakPartial_eLpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : TensorEigenIdx (I := I) (M := M) g r s),
      eLpNorm (eigenvectorChartWeakPartial (I := I) (M := M)
            g r s i α P₀ k) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal
            (C * Real.sqrt ((i.fst.val)⁻¹)) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine ⟨‖eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k‖,
    norm_nonneg (eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k),
    fun i => ?_⟩
  have hμ_pos : 0 < i.fst.val :=
    (tensorResolvent_eigenvalue_mem_unit_interval (I := I) (M := M) g r s
      (tensorResolventEigenbasisVec_mem (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i)
      (by
        intro h_zero
        have h_norm := norm_tensorResolventEigenbasisVec_eq_one
          (I := I) (M := M) g r s i
        rw [h_zero, norm_zero] at h_norm
        exact one_ne_zero h_norm.symm)).1
  have h_eLp_eq :
      eLpNorm (eigenvectorChartWeakPartial (I := I) (M := M)
            g r s i α P₀ k) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)) =
        eLpNorm ((eigenvectorChartPartialLp (I := I) (M := M)
            g r s i α P₀ k :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
            EuclN → ℝ) 2 (chartLebesgueMeasure (I := I) (M := M) α) := rfl
  have h_eLp_ne_top :
      eLpNorm ((eigenvectorChartPartialLp (I := I) (M := M)
            g r s i α P₀ k :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
            EuclN → ℝ) 2 (chartLebesgueMeasure (I := I) (M := M) α) ≠ ⊤ :=
    Lp.eLpNorm_ne_top _
  have h_eLp_ofReal :
      eLpNorm ((eigenvectorChartPartialLp (I := I) (M := M)
            g r s i α P₀ k :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
            EuclN → ℝ) 2 (chartLebesgueMeasure (I := I) (M := M) α) =
        ENNReal.ofReal
          ‖eigenvectorChartPartialLp (I := I) (M := M)
            g r s i α P₀ k‖ := by
    rw [Lp.norm_def (eigenvectorChartPartialLp (I := I) (M := M)
      g r s i α P₀ k), ENNReal.ofReal_toReal h_eLp_ne_top]
  have h_lp_bound :
      ‖eigenvectorChartPartialLp (I := I) (M := M)
          g r s i α P₀ k‖ ≤
        ‖eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k‖ *
            Real.sqrt (i.fst.val)⁻¹ *
          ‖tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
    rw [eigenvectorChartPartialLp, norm_smul]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ_pos)]
    calc (i.fst.val)⁻¹ *
            ‖eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k
              (eigenvectorResolvent (I := I) (M := M)
                g r s i)‖
          ≤ (i.fst.val)⁻¹ *
              (‖eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k‖ *
                ‖eigenvectorResolvent (I := I) (M := M)
                  g r s i‖) :=
            mul_le_mul_of_nonneg_left
              (eigenvectorChartPartialCLM_norm_le (I := I) (M := M)
                g r s α P₀ k
                (eigenvectorResolvent (I := I) (M := M)
                  g r s i))
              (le_of_lt (inv_pos.mpr hμ_pos))
      _ ≤ (i.fst.val)⁻¹ *
            (‖eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k‖ *
              (Real.sqrt i.fst.val *
                ‖tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator
                    (I := I) (M := M) g r s) i‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (eigenvectorResolvent_h1Norm_le (I := I) (M := M)
                  g r s i)
                (norm_nonneg (eigenvectorChartPartialCLM (I := I) (M := M)
                  g r s α P₀ k)))
              (le_of_lt (inv_pos.mpr hμ_pos))
      _ = ‖eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k‖ *
            ((i.fst.val)⁻¹ * Real.sqrt i.fst.val) *
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
            ring
      _ = ‖eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k‖ *
            Real.sqrt (i.fst.val)⁻¹ *
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
            have hsqrt : (i.fst.val)⁻¹ * Real.sqrt i.fst.val =
                Real.sqrt (i.fst.val)⁻¹ := by
              have h_sqrt_pos : 0 < Real.sqrt i.fst.val :=
                Real.sqrt_pos.mpr hμ_pos
              have h_sqrt_ne : Real.sqrt i.fst.val ≠ 0 := ne_of_gt h_sqrt_pos
              have hμ_ne : i.fst.val ≠ 0 := ne_of_gt hμ_pos
              have h_mul_self : Real.sqrt i.fst.val * Real.sqrt i.fst.val =
                  i.fst.val :=
                Real.mul_self_sqrt (le_of_lt hμ_pos)
              rw [Real.sqrt_inv]
              field_simp
              linarith [h_mul_self]
            rw [hsqrt]
  have h_factor_nn :
      0 ≤ ‖eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k‖ *
        Real.sqrt (i.fst.val)⁻¹ :=
    mul_nonneg
      (norm_nonneg (eigenvectorChartPartialCLM (I := I) (M := M)
        g r s α P₀ k))
      (Real.sqrt_nonneg _)
  calc eLpNorm (eigenvectorChartWeakPartial (I := I) (M := M)
            g r s i α P₀ k) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α))
        = ENNReal.ofReal
            ‖eigenvectorChartPartialLp (I := I) (M := M)
              g r s i α P₀ k‖ := by
          rw [h_eLp_eq, h_eLp_ofReal]
    _ ≤ ENNReal.ofReal
          (‖eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k‖ *
              Real.sqrt (i.fst.val)⁻¹ *
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) :=
          ENNReal.ofReal_le_ofReal h_lp_bound
    _ = ENNReal.ofReal
          (‖eigenvectorChartPartialCLM (I := I) (M := M) g r s α P₀ k‖ *
            Real.sqrt (i.fst.val)⁻¹) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
          rw [ENNReal.ofReal_mul h_factor_nn]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
