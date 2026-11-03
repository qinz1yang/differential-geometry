module

public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.Instances.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private def mderivR (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) : E →L[ℝ] ℝ :=
  mfderiv I 𝓘(ℝ, ℝ) f x

theorem hasMFDerivAt_mul_of_tsupport {β ψ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hβU : tsupport β ⊆ U) (hβ : ContMDiff I 𝓘(ℝ, ℝ) ∞ β)
    (hψ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ψ U) {z : M} (hz0 : z ∈ U → ψ z = 0) :
    HasMFDerivAt I 𝓘(ℝ, ℝ) (fun u => β u * ψ u) z (β z • mfderiv I 𝓘(ℝ, ℝ) ψ z) := by
  change HasMFDerivAt I 𝓘(ℝ, ℝ) (fun u => β u * ψ u) z (β z • mderivR I ψ z)
  by_cases hzU : z ∈ U
  · have hψd : MDifferentiableAt I 𝓘(ℝ, ℝ) ψ z :=
      ((hψ z hzU).contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp)
    have hβd : MDifferentiableAt I 𝓘(ℝ, ℝ) β z := (hβ z).mdifferentiableAt (by simp)
    have h := hβd.hasMFDerivAt.mul hψd.hasMFDerivAt
    refine h.congr_mfderiv ?_
    ext w
    rw [hz0 hzU]
    change β z * mderivR I ψ z w + 0 * mderivR I β z w =
      β z * mderivR I ψ z w
    ring
  · have hz : z ∉ tsupport β := fun h => hzU (hβU h)
    have hev : (fun u => β u * ψ u) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with u hu
      simp only [Pi.zero_apply] at hu
      simp [hu]
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
    exact (hasMFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev

theorem hasMFDerivAt_finset_sum_mul_of_eq_zero {J : Type*} [Fintype J]
    (beta psi : J → M → ℝ) (U : J → Set M)
    (hU : ∀ j, IsOpen (U j)) (hbetaU : ∀ j, tsupport (beta j) ⊆ U j)
    (hbeta : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (beta j))
    (hpsi : ∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (psi j) (U j))
    {z : M} (hz0 : ∀ j, z ∈ U j → psi j z = 0) :
    HasMFDerivAt I 𝓘(ℝ, ℝ) (fun u => ∑ j, beta j u * psi j u) z
      (∑ j, beta j z • mfderiv I 𝓘(ℝ, ℝ) (psi j) z) := by
  have h := HasMFDerivAt.sum (t := Finset.univ) (f := fun j u => beta j u * psi j u)
    (fun j _ => hasMFDerivAt_mul_of_tsupport (I := I) (hU j) (hbetaU j) (hbeta j) (hpsi j) (hz0 j))
  have hfun : (fun u => ∑ j, beta j u * psi j u) =
      ∑ j, (fun u => beta j u * psi j u) := by
    ext u
    simp [Finset.sum_apply]
  rw [hfun]
  change HasMFDerivAt I 𝓘(ℝ, ℝ) (∑ j, (fun u => beta j u * psi j u)) z
    (∑ j, beta j z • mderivR I (psi j) z)
  exact h

end DifferentialGeometry.Analysis
