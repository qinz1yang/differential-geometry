module

public import DifferentialGeometry.Analysis.ODE.Flow.IntegralCurveTransport

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter

open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.ODE

theorem comp_flow_eq_of_mfderiv_eq_zero
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {G : M → F} {R : Set M}
    (hG : ∀ x ∈ R, MDifferentiableAt I 𝓘(ℝ, F) G x)
    {r : ℕ} (Z : Fin r → (x : M) → TangentSpace I x)
    (Φ : Fin r → ℝ → M → M)
    (hΦ0 : ∀ j x, Φ j 0 x = x)
    (hΦ : ∀ j x, IsMIntegralCurve (fun t => Φ j t x) (Z j)) :
    ∀ (t : ℕ → ℝ) (x : M),
      (∀ s : ℕ → ℝ, (∀ j : Fin r, s j ∈ uIcc 0 (t j)) →
        (List.finRange r).foldl (fun x j => Φ j (s j) x) x ∈ R) →
      (∀ j : Fin r, t j ≠ 0 → ∀ z ∈ R,
        mfderiv I 𝓘(ℝ, F) G z (Z j z) = 0) →
      G ((List.finRange r).foldl (fun x j => Φ j (t j) x) x) = G x := by
  induction r with
  | zero =>
      rename_i Z Φ hΦ0 hΦ
      intro t x hreg htan
      simp
  | succ r ih =>
      rename_i Z Φ hΦ0 hΦ
      intro t x hreg htan
      have hdec : ∀ t' : ℕ → ℝ,
          (List.finRange (r + 1)).foldl (fun x j => Φ j (t' j) x) x =
            Φ (Fin.last r) (t' r) ((List.finRange r).foldl
              (fun x j => Φ (Fin.castSucc j) (t' j) x) x) := by
        intro t'
        rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
        simp
      have hcongr : ∀ t' t'' : ℕ → ℝ, (∀ j, j < r → t' j = t'' j) →
          (List.finRange r).foldl (fun x j => Φ (Fin.castSucc j) (t' j) x) x =
          (List.finRange r).foldl (fun x j => Φ (Fin.castSucc j) (t'' j) x) x := by
        intro t' t'' h
        apply List.foldl_ext
        intro a j _
        rw [h j j.isLt]
      set z := (List.finRange r).foldl (fun x j => Φ (Fin.castSucc j) (t j) x) x with hz
      have hIH : G z = G x := by
        apply ih (fun j => Z (Fin.castSucc j)) (fun j => Φ (Fin.castSucc j))
          (fun j y => hΦ0 (Fin.castSucc j) y) (fun j y => hΦ (Fin.castSucc j) y) t x
        · intro s' hs'
          have h1 := hreg (Function.update s' r 0) (by
            intro j
            by_cases hj : (j : ℕ) = r
            · have hjn : j = Fin.last r := Fin.ext hj
              subst hjn
              simp
            · rw [Function.update_of_ne hj]
              exact hs' ⟨j, by omega⟩)
          rw [hdec, Function.update_self, hΦ0] at h1
          rwa [hcongr (Function.update s' r 0) s'
            (fun j hj => Function.update_of_ne (ne_of_lt hj) _ _)] at h1
        · intro j hj z hz
          exact htan (Fin.castSucc j) (by simpa using hj) z hz
      rw [hdec, ← hz, ← hIH]
      by_cases ht : t r = 0
      · rw [ht, hΦ0]
      have htanL := htan (Fin.last r) (by simpa using ht)
      set c : ℝ → M := fun u => Φ (Fin.last r) u z with hc
      have hcR : ∀ u ∈ uIcc 0 (t r), c u ∈ R := by
        intro u hu
        have h1 := hreg (Function.update t r u) (by
          intro j
          by_cases hj : (j : ℕ) = r
          · have hjn : j = Fin.last r := Fin.ext hj
            subst hjn
            simpa using hu
          · rw [Function.update_of_ne hj]; exact right_mem_uIcc)
        rw [hdec, Function.update_self, hcongr (Function.update t r u) t
          (fun j hj => Function.update_of_ne (ne_of_lt hj) _ _)] at h1
        exact h1
      have hderiv : ∀ u ∈ uIcc 0 (t r), HasDerivAt (G ∘ c) 0 u := by
        intro u hu
        have hGd := (hG _ (hcR u hu)).hasMFDerivAt
        have hcomp := hGd.comp u (hΦ (Fin.last r) z u)
        have h2 := hasMFDerivAt_iff_hasFDerivAt.mp hcomp
        rw [hasDerivAt_iff_hasFDerivAt]
        refine h2.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro w
        have h0 := htanL _ (hcR u hu)
        change mfderiv I 𝓘(ℝ, F) G (c u) ((show ℝ from w) • Z (Fin.last r) (c u)) =
          (ContinuousLinearMap.toSpanSingleton ℝ (0 : F)) w
        rw [map_smul, h0, smul_zero]
        exact (smul_zero (show ℝ from w)).symm
      have hconst : ∀ u ∈ Icc (0 ⊓ t r) (0 ⊔ t r), (G ∘ c) u = (G ∘ c) (0 ⊓ t r) := by
        apply constant_of_has_deriv_right_zero
        · intro u hu; exact (hderiv u hu).continuousAt.continuousWithinAt
        · intro u hu; exact (hderiv u (Ico_subset_Icc_self hu)).hasDerivWithinAt
      have h0 := hconst 0 left_mem_uIcc
      have h1 := hconst (t r) right_mem_uIcc
      have h3 : (G ∘ c) (t r) = (G ∘ c) 0 := h1.trans h0.symm
      simpa [hc, hΦ0] using h3

theorem comp_curveAt_eq_of_mfderiv_eq_zero
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {G : M → F} {R : Set M}
    (hG : ∀ x ∈ R, MDifferentiableAt I 𝓘(ℝ, F) G x)
    {r : ℕ} (Z : Fin r → (x : M) → TangentSpace I x)
    (hcomplete : ∀ j x, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (Z j)) :
    ∀ (t : ℕ → ℝ) (x : M),
      (∀ s : ℕ → ℝ, (∀ j : Fin r, s j ∈ uIcc 0 (t j)) →
        (List.finRange r).foldl
          (fun x j => curveAt (Z j) (hcomplete j) x (s j)) x ∈ R) →
      (∀ j : Fin r, t j ≠ 0 → ∀ z ∈ R,
        mfderiv I 𝓘(ℝ, F) G z (Z j z) = 0) →
      G ((List.finRange r).foldl
        (fun x j => curveAt (Z j) (hcomplete j) x (t j)) x) = G x := by
  intro t x hreg htan
  exact comp_flow_eq_of_mfderiv_eq_zero (G := G) hG Z
    (fun j t y => curveAt (Z j) (hcomplete j) y t)
    (fun j y => curveAt_zero (Z j) (hcomplete j) y)
    (fun j y => curveAt_integralCurve (Z j) (hcomplete j) y) t x hreg htan

end DifferentialGeometry.Analysis.ODE
