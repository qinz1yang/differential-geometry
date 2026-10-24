import DifferentialGeometry.Topology.Morse.Defs
import DifferentialGeometry.Topology.Morse.Rearrangement.MonotoneShift
import DifferentialGeometry.Topology.Morse.Strip.Foundations.RelativePerturbation

set_option autoImplicit false

open Set Filter Function

namespace DifferentialGeometry.Topology.Morse

open scoped Manifold ContDiff _root_.Topology

noncomputable section

variable {n : ℕ}

theorem hessian_add_sum_sq {F : (Fin n → ℝ) → ℝ} {g : ℝ → ℝ} (i₀ : Fin n) (w : Fin n → ℝ)
    (t : ℝ) (hg : ContDiff ℝ ∞ g) (hgt : deriv g t = 0) (hg2 : deriv (deriv g) t ≠ 0)
    (hw : ∀ j, j ≠ i₀ → w j ≠ 0)
    (hF : F =ᶠ[𝓝 (t • Pi.single i₀ (1 : ℝ))]
      fun y => g (y i₀) + ∑ j, (if j = i₀ then 0 else w j * y j ^ 2)) :
    fderiv ℝ F (t • Pi.single i₀ (1 : ℝ)) = 0 ∧
      (QuadraticMap.associated (R := ℝ)
        (DifferentialGeometry.Topology.Morse.chartHessianAt F (t • Pi.single i₀ (1 : ℝ)))).SeparatingLeft ∧
      sigNeg (DifferentialGeometry.Topology.Morse.chartHessianAt F (t • Pi.single i₀ (1 : ℝ))) =
        {j | j ≠ i₀ ∧ w j < 0}.ncard + (if deriv (deriv g) t < 0 then 1 else 0) := by
  classical
  set x₀ : Fin n → ℝ := t • Pi.single i₀ (1 : ℝ) with hx₀def
  have hx₀i : x₀ i₀ = t := by simp [x₀]
  have hx₀j : ∀ j, j ≠ i₀ → x₀ j = 0 := by
    intro j hj
    simp [x₀, hj]
  set G : (Fin n → ℝ) → ℝ :=
    fun y => g (y i₀) + ∑ j, (if j = i₀ then 0 else w j * y j ^ 2) with hGdef
  set W : Fin n → ℝ := fun j => if j = i₀ then deriv (deriv g) t else 2 * w j with hWdef
  let D : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) := fun y =>
    deriv g (y i₀) • ContinuousLinearMap.proj i₀ +
      ∑ j, (if j = i₀ then 0 else 2 * w j * y j) • ContinuousLinearMap.proj j
  have hterm : ∀ (j : Fin n) (y : Fin n → ℝ),
      HasFDerivAt (fun y : Fin n → ℝ => if j = i₀ then 0 else w j * y j ^ 2)
        ((if j = i₀ then 0 else 2 * w j * y j) • (ContinuousLinearMap.proj j :
          (Fin n → ℝ) →L[ℝ] ℝ)) y := by
    intro j y
    by_cases hj : j = i₀
    · simp only [hj, ite_true, zero_smul]
      exact hasFDerivAt_const _ _
    · simp only [hj, ite_false]
      have h1 := ((hasFDerivAt_apply (𝕜 := ℝ) j y).pow 2).const_mul (w j)
      convert h1 using 1
      ext v
      simp
      ring
  have hgd : ∀ s, HasDerivAt g (deriv g s) s := fun s =>
    ((hg.differentiable (by simp)) s).hasDerivAt
  have hG1 : ∀ y : Fin n → ℝ, HasFDerivAt (fun y : Fin n → ℝ => g (y i₀))
      (deriv g (y i₀) • (ContinuousLinearMap.proj i₀ : (Fin n → ℝ) →L[ℝ] ℝ)) y := fun y =>
    (hgd (y i₀)).comp_hasFDerivAt (f := fun y : Fin n → ℝ => y i₀) y (hasFDerivAt_apply i₀ y)
  have hGd : ∀ y, HasFDerivAt G (D y) y := by
    intro y
    have hs := HasFDerivAt.sum (u := Finset.univ) (x := y) (fun j _ => hterm j y)
    have := (hG1 y).add hs
    convert this using 1
    ext z
    simp [G, Finset.sum_apply]
  have hD : fderiv ℝ G = D := funext fun y => (hGd y).fderiv
  have hdg : ContDiff ℝ ∞ (deriv g) := by
    have := hg.iterate_deriv 1
    simpa using this
  have hgdd : HasDerivAt (deriv g) (deriv (deriv g) t) t :=
    ((hdg.differentiable (by simp)) t).hasDerivAt
  have hA : HasFDerivAt (fun y : Fin n → ℝ => deriv g (y i₀))
      (deriv (deriv g) t • (ContinuousLinearMap.proj i₀ : (Fin n → ℝ) →L[ℝ] ℝ)) x₀ := by
    have hgdd' : HasDerivAt (deriv g) (deriv (deriv g) t) (x₀ i₀) := by
      rw [hx₀i]
      exact hgdd
    exact hgdd'.comp_hasFDerivAt (f := fun y : Fin n → ℝ => y i₀) x₀ (hasFDerivAt_apply i₀ x₀)
  have hB : ∀ j : Fin n, HasFDerivAt (fun y : Fin n → ℝ => if j = i₀ then 0 else 2 * w j * y j)
      ((if j = i₀ then 0 else 2 * w j) • (ContinuousLinearMap.proj j :
        (Fin n → ℝ) →L[ℝ] ℝ)) x₀ := by
    intro j
    by_cases hj : j = i₀
    · simp only [hj, ite_true, zero_smul]
      exact hasFDerivAt_const _ _
    · simp only [hj, ite_false]
      have h1 := (hasFDerivAt_apply (𝕜 := ℝ) j x₀).const_mul (2 * w j)
      convert h1 using 1
  have hD2 : HasFDerivAt D
      ((deriv (deriv g) t • (ContinuousLinearMap.proj i₀ : (Fin n → ℝ) →L[ℝ] ℝ)).smulRight
          (ContinuousLinearMap.proj i₀ : (Fin n → ℝ) →L[ℝ] ℝ) +
        ∑ j, ((if j = i₀ then 0 else 2 * w j) • (ContinuousLinearMap.proj j :
          (Fin n → ℝ) →L[ℝ] ℝ)).smulRight (ContinuousLinearMap.proj j :
            (Fin n → ℝ) →L[ℝ] ℝ)) x₀ := by
    have h1 := hA.smul_const (ContinuousLinearMap.proj i₀ : (Fin n → ℝ) →L[ℝ] ℝ)
    have h2 := HasFDerivAt.sum (u := Finset.univ) (x := x₀)
      (fun j _ => (hB j).smul_const (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ))
    have := h1.add h2
    convert this using 1
    funext y
    simp [D, Finset.sum_apply]
  have hH : ∀ u v : Fin n → ℝ, fderiv ℝ (fderiv ℝ G) x₀ u v = ∑ j, W j * u j * v j := by
    intro u v
    rw [hD, hD2.fderiv]
    simp only [add_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hsplit : ∀ j, W j * u j * v j =
        (if j = i₀ then deriv (deriv g) t * u j * v j else 0) +
          (if j = i₀ then 0 else 2 * w j) * u j * v j := by
      intro j
      by_cases hj : j = i₀ <;> simp [W, hj]
    rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i₀]
    simp only [Finset.mem_univ, ite_true]
  have hGc : ContDiffAt ℝ 2 G x₀ := by
    have h1 : ContDiff ℝ 2 (fun y : Fin n → ℝ => g (y i₀)) :=
      (hg.of_le (by simp)).comp (contDiff_apply ℝ ℝ i₀)
    have h2 : ContDiff ℝ 2 (fun y : Fin n → ℝ => ∑ j, (if j = i₀ then 0 else w j * y j ^ 2)) := by
      apply ContDiff.sum
      intro j _
      by_cases hj : j = i₀
      · simp only [hj, ite_true]
        exact contDiff_const
      · simp only [hj, ite_false]
        exact contDiff_const.mul ((contDiff_apply ℝ ℝ j).pow 2)
    exact (h1.add h2).contDiffAt
  have hHess : DifferentialGeometry.Topology.Morse.chartHessianAt G x₀ = QuadraticMap.weightedSumSquares ℝ W := by
    ext v
    rw [MonotoneShift.chartHessianAt_apply, hH, QuadraticMap.weightedSumSquares_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_eq_mul]
    ring
  have hFH : DifferentialGeometry.Topology.Morse.chartHessianAt F x₀ = DifferentialGeometry.Topology.Morse.chartHessianAt G x₀ := MorseExistence.chartHessianAt_congr hF
  refine ⟨?_, ?_, ?_⟩
  · rw [hF.fderiv_eq, hD]
    ext z
    simp only [D, hx₀i, hgt, zero_smul, zero_add, sum_apply,
      smul_apply, zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = i₀
    · simp [hj]
    · simp [hj, hx₀j j hj]
  · rw [hFH, MorseExistence.separatingLeft_assoc_iff hGc]
    intro v hv
    funext j
    have h := hv (Pi.single j 1)
    rw [hH] at h
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h
    have hWj : W j ≠ 0 := by
      by_cases hj : j = i₀
      · simp only [W, hj, ite_true]
        exact hg2
      · simp only [W, hj, ite_false]
        exact mul_ne_zero two_ne_zero (hw j hj)
    simpa using (mul_eq_zero.mp h).resolve_left hWj
  · rw [hFH, hHess, QuadraticForm.sigNeg_weightedSumSquares]
    by_cases hneg : deriv (deriv g) t < 0
    · simp only [hneg, ite_true]
      have hset : {i | W i < 0} = insert i₀ {j | j ≠ i₀ ∧ w j < 0} := by
        ext j
        by_cases hj : j = i₀
        · simp [W, hj, hneg]
        · have h2w : (2 * w j < 0 ↔ w j < 0) := by
            constructor <;> intro h <;> linarith
          simp [W, hj, h2w]
      rw [hset, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _)]
    · simp only [hneg, ite_false, add_zero]
      congr 1
      ext j
      by_cases hj : j = i₀
      · simp [W, hj, hneg]
      · have h2w : (2 * w j < 0 ↔ w j < 0) := by
          constructor <;> intro h <;> linarith
        simp [W, hj, h2w]

end

end DifferentialGeometry.Topology.Morse
