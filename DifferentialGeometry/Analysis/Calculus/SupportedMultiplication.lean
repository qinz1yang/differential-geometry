module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem hasMFDerivAt_mul_of_tsupport {β ψ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hβU : tsupport β ⊆ U) (hβ : ContMDiff I 𝓘(ℝ, ℝ) ∞ β)
    (hψ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ψ U) {z : M} (hz0 : z ∈ U → ψ z = 0) :
    HasMFDerivAt I 𝓘(ℝ, ℝ) (fun u => β u * ψ u) z (β z • mfderiv I 𝓘(ℝ, ℝ) ψ z) := by
  by_cases hzU : z ∈ U
  · have hψd : MDifferentiableAt I 𝓘(ℝ, ℝ) ψ z :=
      ((hψ z hzU).contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp)
    have hβd : MDifferentiableAt I 𝓘(ℝ, ℝ) β z := (hβ z).mdifferentiableAt (by simp)
    have h := hβd.hasMFDerivAt.mul hψd.hasMFDerivAt
    refine h.congr_mfderiv ?_
    change (β z • ((NormedSpace.fromTangentSpace (ψ z)).toContinuousLinearMap ∘L
        mfderiv I 𝓘(ℝ, ℝ) ψ z) +
      ψ z • ((NormedSpace.fromTangentSpace (β z)).toContinuousLinearMap ∘L
        mfderiv I 𝓘(ℝ, ℝ) β z) =
      β z • ((NormedSpace.fromTangentSpace (ψ z)).toContinuousLinearMap ∘L
        mfderiv I 𝓘(ℝ, ℝ) ψ z))
    have hzero : ψ z • ((NormedSpace.fromTangentSpace (β z)).toContinuousLinearMap ∘L
        mfderiv I 𝓘(ℝ, ℝ) β z) = 0 := by
      rw [hz0 hzU, zero_smul]
    rw [hzero, add_zero]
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
    (∑ j, beta j z • mfderiv I 𝓘(ℝ, ℝ) (psi j) z)
  exact h

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

theorem contMDiff_mul_of_tsupport {β ψ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hβU : tsupport β ⊆ U) (hβ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ β)
    (hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ ψ U) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun u => β u * ψ u := by
  refine contMDiff_of_tsupport fun x hx => ?_
  have hxU : x ∈ U := hβU (tsupport_mul_subset_left hx)
  exact (hβ x).mul ((hψ x hxU).contMDiffAt (hU.mem_nhds hxU))

end

section

variable {X : Type*} [TopologicalSpace X]

theorem sum_mul_sub_nonpos {J : Type*} [Fintype J] {K : Set X} (β ψ : J → X → ℝ)
    (U : J → Set X) (hβU : ∀ j, tsupport (β j) ⊆ U j) (hβnn : ∀ j u, 0 ≤ β j u)
    (hψK : ∀ j, ∀ c ∈ U j, c ∈ K → ψ j c ≤ 0) {G : X → ℝ} (hGnn : ∀ u, 0 ≤ G u) {c : X}
    (hc : c ∈ K) : ∑ j, β j c * ψ j c - G c ≤ 0 := by
  have : ∑ j, β j c * ψ j c ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hj : β j c = 0
    · rw [hj, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hβnn j c)
        (hψK j c (hβU j (subset_tsupport _ hj)) hc)
  linarith [hGnn c]

theorem sum_mul_sub_neg {J : Type*} [Fintype J] {K : Set X} (β ψ : J → X → ℝ)
    (U : J → Set X) (hβU : ∀ j, tsupport (β j) ⊆ U j) (hβnn : ∀ j u, 0 ≤ β j u)
    (hψK : ∀ j, ∀ c ∈ U j, c ∈ K → ψ j c ≤ 0) {G : X → ℝ} (hGnn : ∀ u, 0 ≤ G u) {c : X}
    (hc : c ∈ K) (hneg : (∃ j, 0 < β j c ∧ ψ j c < 0) ∨ 0 < G c) :
    ∑ j, β j c * ψ j c - G c < 0 := by
  classical
  have hle : ∀ j, β j c * ψ j c ≤ 0 := by
    intro j
    by_cases hj : β j c = 0
    · rw [hj, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hβnn j c)
        (hψK j c (hβU j (subset_tsupport _ hj)) hc)
  rcases hneg with ⟨j₀, hβ₀, hψ₀⟩ | hG
  · have hlt : β j₀ c * ψ j₀ c < 0 := mul_neg_of_pos_of_neg hβ₀ hψ₀
    have : ∑ j, β j c * ψ j c < 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have : ∑ j ∈ Finset.univ.erase j₀, β j c * ψ j c ≤ 0 :=
        Finset.sum_nonpos fun j _ => hle j
      linarith
    linarith [hGnn c]
  · have : ∑ j, β j c * ψ j c ≤ 0 := Finset.sum_nonpos fun j _ => hle j
    linarith

theorem sum_mul_sub_eq_zero {J : Type*} [Fintype J] (β ψ : J → X → ℝ) (U : J → Set X)
    (hβU : ∀ j, tsupport (β j) ⊆ U j) {G : X → ℝ} {c : X} (hψ0 : ∀ j, c ∈ U j → ψ j c = 0)
    (hG0 : G c = 0) : ∑ j, β j c * ψ j c - G c = 0 := by
  rw [hG0, sub_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : β j c = 0
  · rw [hj, zero_mul]
  · rw [hψ0 j (hβU j (subset_tsupport _ hj)), mul_zero]

end

end DifferentialGeometry.Analysis
