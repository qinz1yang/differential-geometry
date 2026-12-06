module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Flat.Basic
public import DifferentialGeometry.Analysis.InnerProductSpace.Complexification

public section

section

set_option autoImplicit false

open scoped TensorProduct

namespace LinearMap

variable {R A M N : Type*} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

theorem ker_baseChange [Module.Flat R A] (f : M →ₗ[R] N) :
    ker (f.baseChange A) = (ker f).baseChange A := by
  have h : Function.Exact ((ker f).subtype.baseChange A) (f.baseChange A) :=
    Module.Flat.lTensor_exact A (exact_subtype_ker_map f)
  exact exact_iff.mp h

end LinearMap

namespace Module.End

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module.Flat R A]

theorem eigenspace_baseChange (f : Module.End R M) (r : R) :
    eigenspace (f.baseChange A) (algebraMap R A r) = (eigenspace f r).baseChange A := by
  rw [eigenspace_def, eigenspace_def, ← LinearMap.ker_baseChange]
  congr 1
  simp only [LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_one,
    algebraMap_smul]

end Module.End

end

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace LinearMap.IsSymmetric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem iSup_eigenspace_complexify {A : H →L[ℝ] H}
    (hA : A.toLinearMap.IsSymmetric) (S : Set ℂ) :
    (⨆ μ ∈ S, Module.End.eigenspace A.complexify.toLinearMap μ) =
      (⨆ r : ℝ, ⨆ (_ : (r : ℂ) ∈ S), Module.End.eigenspace A.toLinearMap r).baseChange ℂ := by
  simp only [Submodule.baseChange_iSup]
  apply le_antisymm
  · apply iSup_le
    intro μ
    apply iSup_le
    intro hμ
    by_cases hbot : Module.End.eigenspace A.complexify.toLinearMap μ = ⊥
    · rw [hbot]
      exact bot_le
    · obtain ⟨r, rfl⟩ := RCLike.conj_eq_iff_real.mp
        (hA.complexify.conj_eigenvalue_eq_self hbot)
      change Module.End.eigenspace (A.toLinearMap.baseChange ℂ) (algebraMap ℝ ℂ r) ≤ _
      rw [Module.End.eigenspace_baseChange]
      exact le_iSup_of_le r (le_iSup_of_le hμ le_rfl)
  · apply iSup_le
    intro r
    apply iSup_le
    intro hr
    rw [← Module.End.eigenspace_baseChange]
    exact le_iSup_of_le (r : ℂ) (le_iSup_of_le hr le_rfl)

theorem iSup_eigenspace_ball_complexify {A : H →L[ℝ] H}
    (hA : A.toLinearMap.IsSymmetric) (c r : ℝ) :
    (⨆ μ ∈ Metric.ball (c : ℂ) r, Module.End.eigenspace A.complexify.toLinearMap μ) =
      (⨆ μ ∈ Metric.ball c r, Module.End.eigenspace A.toLinearMap μ).baseChange ℂ := by
  rw [hA.iSup_eigenspace_complexify]
  congr 1
  apply iSup_congr
  intro μ
  have hmem : (μ : ℂ) ∈ Metric.ball (c : ℂ) r ↔ μ ∈ Metric.ball c r := by
    simp only [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  simp only [hmem]

theorem starProjection_eigenspace_ball_complexify [FiniteDimensional ℝ H]
    {A : H →L[ℝ] H} (hA : A.toLinearMap.IsSymmetric) (c r : ℝ) :
    (⨆ μ ∈ Metric.ball c r, Module.End.eigenspace A.toLinearMap μ).starProjection.complexify =
      (⨆ μ ∈ Metric.ball (c : ℂ) r,
        Module.End.eigenspace A.complexify.toLinearMap μ).starProjection := by
  rw [hA.iSup_eigenspace_ball_complexify, Submodule.complexify_starProjection]

end LinearMap.IsSymmetric
