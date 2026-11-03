module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis.Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_uniform_iteratedFDeriv_bound_on_compact
    {Ω : Set E} (hΩ : IsOpen Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (m : ℕ) {ι : Type*} [Finite ι] {c : ι → E → ℝ}
    (hc : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (c i) Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ j ≤ m, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (c i) x‖ ≤ C := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  by_cases hKne : K.Nonempty
  · have hmax : ∀ i, ∀ j ≤ m, ∃ M : ℝ, 0 ≤ M ∧
        ∀ x ∈ K, ‖iteratedFDeriv ℝ j (c i) x‖ ≤ M := by
      intro i j hj
      have hwithin_cont : ContinuousOn (fun x : E => iteratedFDerivWithin ℝ j (c i) Ω x) Ω :=
        (hc i).continuousOn_iteratedFDerivWithin (by
          exact_mod_cast (le_top : (j : ℕ∞) ≤ (⊤ : ℕ∞))) hΩ.uniqueDiffOn
      have h_eq_on : ∀ x ∈ Ω,
          ‖iteratedFDerivWithin ℝ j (c i) Ω x‖ = ‖iteratedFDeriv ℝ j (c i) x‖ :=
        fun x hx => by rw [iteratedFDerivWithin_of_isOpen j hΩ hx]
      have hcont_norm_Ω : ContinuousOn (fun x : E => ‖iteratedFDeriv ℝ j (c i) x‖) Ω :=
        hwithin_cont.norm.congr (fun x hx => (h_eq_on x hx).symm)
      have hcont_norm_K : ContinuousOn (fun x : E => ‖iteratedFDeriv ℝ j (c i) x‖) K :=
        hcont_norm_Ω.mono hKΩ
      obtain ⟨x₀, hx₀K, hx₀max⟩ := hK.exists_isMaxOn hKne hcont_norm_K
      refine ⟨‖iteratedFDeriv ℝ j (c i) x₀‖, norm_nonneg _, ?_⟩
      intro x hx
      exact hx₀max hx
    choose M hM_nn hM_bd using hmax
    let Ci : ι → ℝ := fun i => (Finset.range (m + 1)).sup' (by simp) fun j =>
      if hj : j ≤ m then M i j hj else 0
    let C : ℝ := ∑ i, Ci i
    have hCi_nn : ∀ i, 0 ≤ Ci i := by
      intro i
      dsimp [Ci]
      refine Finset.le_sup'_of_le _ (by simp : (0 : ℕ) ∈ Finset.range (m + 1)) ?_
      simp only [Nat.zero_le, dite_eq_left]
      exact hM_nn i 0 (Nat.zero_le m)
    have hC_nn : 0 ≤ C := by
      dsimp [C]
      exact Finset.sum_nonneg (fun i _ => hCi_nn i)
    refine ⟨C, hC_nn, ?_⟩
    intro i j hj x hx
    refine (hM_bd i j hj x hx).trans ?_
    have hmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have h_le_Ci : M i j hj ≤ Ci i := by
      dsimp [Ci]
      refine Finset.le_sup'_of_le _ hmem ?_
      simp only [hj, dite_eq_left, le_refl]
    refine h_le_Ci.trans ?_
    dsimp [C]
    exact Finset.single_le_sum (f := Ci) (fun i' _ => hCi_nn i') (Finset.mem_univ i)
  · refine ⟨0, le_refl _, ?_⟩
    intro i j hj x hx
    exact absurd ⟨x, hx⟩ hKne

theorem exists_uniform_iteratedFDeriv_bound_of_hasCompactSupport
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_compact : HasCompactSupport η)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ j ≤ m, ‖iteratedFDeriv ℝ j η x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_uniform_iteratedFDeriv_bound_on_compact (Ω := univ) isOpen_univ
      hη_compact (subset_univ (tsupport η)) m
      (ι := Unit) (c := fun _ => η) (fun _ => hη.contDiffOn)
  refine ⟨C, hC, fun x j hj => ?_⟩
  by_cases hx : x ∈ tsupport η
  · exact hbound () j hj x hx
  · have hxoff : x ∉ Function.support (iteratedFDeriv ℝ j η) := by
      intro hmem
      exact hx ((support_iteratedFDeriv_subset (𝕜 := ℝ) (n := j)) hmem)
    rw [Function.notMem_support.mp hxoff]
    simpa using hC

end DifferentialGeometry.Analysis.Calculus
