import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension
import DifferentialGeometry.Analysis.Calculus.Inverse.VectorParameterizedInverse
import DifferentialGeometry.Analysis.Spectral.FiniteDimensional.EigenpairDerivative
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import DifferentialGeometry.Analysis.Spectral.FiniteDimensional.SmoothBilinearEigenpair

noncomputable section
open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace DifferentialGeometry.Analysis

theorem exists_smooth_eigenpair_near_simple
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : P → E →L[ℝ] E) {U : Set P} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    {p₀ : P} (hp₀ : p₀ ∈ U) (hself : IsSelfAdjoint (A p₀))
    (μ₀ : ℝ) (w₀ : E) (hw₀ : ‖w₀‖ = 1) (heigen : A p₀ w₀ = μ₀ • w₀)
    (hsimple : Module.End.eigenspace (A p₀).toLinearMap μ₀ = Submodule.span ℝ {w₀}) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      ∃ (μ : P → ℝ) (w : P → E), ContDiffOn ℝ ∞ μ V ∧ ContDiffOn ℝ ∞ w V ∧
        μ p₀ = μ₀ ∧ w p₀ = w₀ ∧ ∀ p ∈ V, ‖w p‖ = 1 ∧ A p (w p) = μ p • w p := by
  obtain ⟨V, hV, hpV, hVU, μ, w, hμ, hw, hμ0, hw0, hAll⟩ :=
    exists_smooth_bilinear_normalized_eigenpair A (fun _ => innerSL ℝ) hU hA
      contDiffOn_const hp₀
      (fun u v => by rw [innerSL_apply_apply, innerSL_apply_apply]; exact (real_inner_comm u v).symm)
      (fun u v => by rw [innerSL_apply_apply, innerSL_apply_apply]; exact hself.isSymmetric u v)
      μ₀ w₀ (by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hw₀]; norm_num) heigen hsimple
  refine ⟨V, hV, hpV, hVU, μ, w, hμ, hw, hμ0, hw0, ?_⟩
  intro p hp
  obtain ⟨hB, hEq⟩ := hAll p hp
  refine ⟨?_, hEq⟩
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at hB
  nlinarith [norm_nonneg (w p)]

end DifferentialGeometry.Analysis
