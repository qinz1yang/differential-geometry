module

public import Mathlib.Analysis.Complex.OperatorNorm
public import DifferentialGeometry.Analysis.InnerProductSpace.RetainedCoordinateOrthogonalGraph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped ContDiff

namespace DifferentialGeometry.Analysis

abbrev realAxis : Submodule ℝ ℂ := ℝ ∙ (1 : ℂ)

theorem finrank_realAxis : Module.finrank ℝ realAxis = Module.finrank ℝ ℝ := by
  rw [finrank_span_singleton one_ne_zero, Module.finrank_self]

theorem ofRealCLM_mem_realAxis (c : ℝ) : Complex.ofRealCLM c ∈ realAxis := by
  refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
  simp

theorem row_orthogonal_graph_realAxis (w₀ : realAxisᗮ) (R : ℝ) (x : ℂ) :
    InjOn (fun t : realAxis =>
      Complex.reCLM (x + orthogonalCoordinateSum realAxis (t, w₀))) (ball 0 R) ∧
    ∀ t ∈ ball (0 : realAxis) R, ∀ w ∈ LinearMap.range
        (fderiv ℝ (fun s : realAxis =>
          x + orthogonalCoordinateSum realAxis (s, (fun _ => w₀) s)) t :
            realAxis →ₗ[ℝ] ℂ),
      (1 / (2 * 1) - 0) * ‖w‖ ≤ (1 + 0) * ‖Complex.reCLM w‖ := by
  have hπT : Complex.reCLM.comp Complex.ofRealCLM = ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp
  have hν : ‖realAxisᗮ.starProjection.comp Complex.ofRealCLM‖ ≤ 0 := by
    refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun c => ?_
    rw [ContinuousLinearMap.comp_apply,
      Submodule.starProjection_orthogonal_apply_eq_zero (ofRealCLM_mem_realAxis c)]
    simp
  have hD : ‖Complex.ofRealCLM - Complex.ofRealCLM.comp (ContinuousLinearMap.id ℝ ℝ)‖ ≤ 0 := by
    simp
  obtain ⟨h1, -, -, -, h5⟩ := row_orthogonal_graph Complex.reCLM
    Complex.reCLM_norm.le Complex.ofRealCLM hπT Complex.ofRealCLM_norm.le Complex.ofRealCLM
    (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) (by ext; simp)
    (ContinuousLinearMap.norm_id_le.trans (by norm_num)) hD realAxis finrank_realAxis
    hν le_rfl le_rfl le_rfl (by norm_num) (a := 0) (R := R) (by norm_num) (fun _ => w₀)
    contDiffOn_const (fun t _ => by simp) x
  exact ⟨h1, h5⟩

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

theorem im_eq_zero_of_mem_realAxis {t : ℂ} (ht : t ∈ realAxis) : t.im = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ht
  rw [← hc]
  simp

end DifferentialGeometry.Analysis
