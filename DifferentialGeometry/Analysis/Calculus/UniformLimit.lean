module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology NNReal ContDiff

namespace DifferentialGeometry.Analysis.Calculus

theorem exists_contDiff_of_uniform_cauchy_iteratedFDeriv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : ℕ → E → F} (m : ℕ) (hg : ∀ n, ContDiff ℝ m (g n))
    (h0 : ∀ ε > 0, ∃ N, ∀ n n', N ≤ n → N ≤ n' → ∀ x, ‖g n x - g n' x‖ ≤ ε)
    (h : ∀ j ≤ m, ∀ ε > 0, ∃ N, ∀ n n', N ≤ n → N ≤ n' → ∀ x,
      ‖iteratedFDeriv ℝ j (g n) x - iteratedFDeriv ℝ j (g n') x‖ ≤ ε) :
    ∃ u : E → F, TendstoUniformly g u atTop ∧ ContDiff ℝ m u ∧
      ∀ j ≤ m, TendstoUniformly (fun n x => iteratedFDeriv ℝ j (g n) x)
        (fun x => iteratedFDeriv ℝ j u x) atTop := by
  classical
  have cauchy_at_zero : ∀ x : E, CauchySeq (fun n => g n x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h0 (ε / 2) (half_pos hε)
    exact ⟨N, fun n hn n' hn' => by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hN n n' hn hn' x) (by linarith)⟩
  let u : E → F := fun x =>
    Classical.choose (cauchySeq_tendsto_of_complete (cauchy_at_zero x))
  have hu_tendsto : ∀ x : E, Tendsto (fun n => g n x) atTop (𝓝 (u x)) :=
    fun x => Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchy_at_zero x))
  have hu_uniform : TendstoUniformly g u atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h0 (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
    set Lx := u x with hLx
    have hlim : Tendsto (fun n' => ‖g n x - g n' x‖) atTop (𝓝 ‖g n x - Lx‖) :=
      (continuous_norm.tendsto _).comp
        (tendsto_const_nhds.sub (hu_tendsto x))
    have hev : ∀ᶠ n' in atTop, ‖g n x - g n' x‖ ≤ ε / 2 :=
      Filter.eventually_atTop.mpr ⟨N, fun n' hn' => hN n n' hn hn' x⟩
    have hle : ‖g n x - Lx‖ ≤ ε / 2 := le_of_tendsto hlim hev
    rw [dist_eq_norm, norm_sub_rev]
    linarith
  have cauchy_iter : ∀ (j : ℕ), j ≤ m → ∀ x : E,
      CauchySeq (fun n => iteratedFDeriv ℝ j (g n) x) := by
    intro j hj x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h j hj (ε / 2) (half_pos hε)
    exact ⟨N, fun n hn n' hn' => by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hN n n' hn hn' x) (by linarith)⟩
  let D : ∀ (j : ℕ), j ≤ m → E → ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F :=
    fun j hj x => Classical.choose (cauchySeq_tendsto_of_complete (cauchy_iter j hj x))
  have hD_tendsto : ∀ (j : ℕ) (hj : j ≤ m) (x : E),
      Tendsto (fun n => iteratedFDeriv ℝ j (g n) x) atTop (𝓝 (D j hj x)) :=
    fun j hj x => Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchy_iter j hj x))
  have hD_uniform : ∀ (j : ℕ) (hj : j ≤ m),
      TendstoUniformly (fun n x => iteratedFDeriv ℝ j (g n) x) (D j hj) atTop := by
    intro j hj
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h j hj (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
    set Lx := D j hj x with hLx
    have hlim : Tendsto (fun n' => ‖iteratedFDeriv ℝ j (g n) x -
        iteratedFDeriv ℝ j (g n') x‖) atTop
        (𝓝 ‖iteratedFDeriv ℝ j (g n) x - Lx‖) :=
      (continuous_norm.tendsto _).comp
        (tendsto_const_nhds.sub (hD_tendsto j hj x))
    have hev : ∀ᶠ n' in atTop, ‖iteratedFDeriv ℝ j (g n) x -
        iteratedFDeriv ℝ j (g n') x‖ ≤ ε / 2 :=
      Filter.eventually_atTop.mpr ⟨N, fun n' hn' => hN n n' hn hn' x⟩
    have hle : ‖iteratedFDeriv ℝ j (g n) x - Lx‖ ≤ ε / 2 :=
      le_of_tendsto hlim hev
    rw [dist_eq_norm, norm_sub_rev]
    linarith
  have hD_continuous : ∀ (j : ℕ) (hj : j ≤ m), Continuous (D j hj) := by
    intro j hj
    have h_each_cont : ∀ n, Continuous (fun x => iteratedFDeriv ℝ j (g n) x) :=
      fun n => (hg n).continuous_iteratedFDeriv (by exact_mod_cast hj)
    exact (hD_uniform j hj).continuous
      ((Filter.Eventually.of_forall h_each_cont).frequently)
  have hD_diff_at : ∀ (j : ℕ) (hj_succ : j + 1 ≤ m), ∀ x : E,
      HasFDerivAt (D j (le_of_lt hj_succ))
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F)
          (D (j + 1) hj_succ x)) x := by
    intro j hj_succ x
    set LC := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F with hLC
    have hg_diff_at : ∀ n y, DifferentiableAt ℝ
        (fun z => iteratedFDeriv ℝ j (g n) z) y := fun n y =>
      ((hg n).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_of_succ_le hj_succ)).differentiableAt
    have h_fderiv_eq : ∀ n y, fderiv ℝ (iteratedFDeriv ℝ j (g n)) y =
        LC (iteratedFDeriv ℝ (j + 1) (g n) y) := fun n y => rfl
    have h_tendsto_LC :
        TendstoUniformly (fun n y => LC (iteratedFDeriv ℝ (j + 1) (g n) y))
          (fun y => LC (D (j + 1) hj_succ y)) atTop := by
      have h_isom : Isometry LC := LC.isometry
      have h_uniform := hD_uniform (j + 1) hj_succ
      have h_comp := h_isom.uniformContinuous.comp_tendstoUniformly h_uniform
      change @TendstoUniformly E (E →L[ℝ] E [×j]→L[ℝ] F) ℕ
        ContinuousLinearMap.uniformSpace
        (fun n y => LC (iteratedFDeriv ℝ (j + 1) (g n) y))
        (fun y => LC (D (j + 1) hj_succ y)) Filter.atTop
      simpa only [Function.comp_def] using h_comp
    have h_tendsto_fderiv :
        TendstoUniformly (fun n y => fderiv ℝ (iteratedFDeriv ℝ j (g n)) y)
          (fun y => LC (D (j + 1) hj_succ y)) atTop := by
      have hEq : (fun n y => fderiv ℝ (iteratedFDeriv ℝ j (g n)) y) =ᶠ[Filter.atTop]
          (fun n y => LC (iteratedFDeriv ℝ (j + 1) (g n) y)) :=
        Filter.Eventually.of_forall (fun n => funext (fun y => h_fderiv_eq n y))
      change @TendstoUniformly E (E →L[ℝ] E [×j]→L[ℝ] F) ℕ
        ContinuousLinearMap.uniformSpace
        (fun n y => fderiv ℝ (iteratedFDeriv ℝ j (g n)) y)
        (fun y => LC (D (j + 1) hj_succ y)) Filter.atTop
      exact (tendstoUniformly_congr hEq).mpr h_tendsto_LC
    refine hasFDerivAt_of_tendstoUniformly
      (f := fun n y => iteratedFDeriv ℝ j (g n) y) h_tendsto_fderiv ?_ ?_ x
    · intro n y'
      exact (hg_diff_at n y').hasFDerivAt
    · intro y'
      exact hD_tendsto j (le_of_lt hj_succ) y'
  have h_iter_eq_D : ∀ (j : ℕ) (hj : j ≤ m), ∀ x : E,
      iteratedFDeriv ℝ j u x = D j hj x := by
    intro j hj
    induction j with
    | zero =>
        intro x
        apply ContinuousMultilinearMap.ext
        intro m_tup
        rw [iteratedFDeriv_zero_apply]
        have h_tendsto_eval : Tendsto
            (fun n => iteratedFDeriv ℝ 0 (g n) x m_tup) atTop (𝓝 (D 0 hj x m_tup)) := by
          let eval0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F →L[ℝ] F :=
            ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F m_tup
          exact (eval0.continuous.tendsto _).comp (hD_tendsto 0 hj x)
        have h_eq_g : ∀ n, iteratedFDeriv ℝ 0 (g n) x m_tup = g n x :=
          fun n => iteratedFDeriv_zero_apply m_tup
        simp_rw [h_eq_g] at h_tendsto_eval
        exact tendsto_nhds_unique (hu_tendsto x) h_tendsto_eval
    | succ k ih =>
        intro x
        have hk_lt : k + 1 ≤ m := hj
        have hk_le : k ≤ m := le_of_lt (Nat.lt_of_succ_le hk_lt)
        have ih' : ∀ y, iteratedFDeriv ℝ k u y = D k hk_le y := ih hk_le
        set LC := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F
        have h_D_diff := hD_diff_at k hk_lt x
        have h_fn_eq : (fun y => iteratedFDeriv ℝ k u y) = D k hk_le :=
          funext ih'
        have h_iter_diff : HasFDerivAt (fun y => iteratedFDeriv ℝ k u y)
            (LC (D (k + 1) hk_lt x)) x := by
          rw [h_fn_eq]
          exact h_D_diff
        have h_fderiv : fderiv ℝ (fun y => iteratedFDeriv ℝ k u y) x =
            LC (D (k + 1) hk_lt x) := h_iter_diff.fderiv
        have h_fderiv_iter :
            fderiv ℝ (fun y => iteratedFDeriv ℝ k u y) x =
              LC (iteratedFDeriv ℝ (k + 1) u x) := rfl
        have h_LC_eq : LC (iteratedFDeriv ℝ (k + 1) u x) = LC (D (k + 1) hk_lt x) := by
          rw [← h_fderiv_iter]
          exact h_fderiv
        exact LC.injective h_LC_eq
  refine ⟨u, hu_uniform, ?_, ?_⟩
  · rw [contDiff_nat_iff_continuous_differentiable]
    refine ⟨?_, ?_⟩
    · intro j hj
      have h_fn_eq : (fun x => iteratedFDeriv ℝ j u x) = D j hj :=
        funext (h_iter_eq_D j hj)
      rw [h_fn_eq]
      exact hD_continuous j hj
    · intro j hj_lt
      have hj_succ : j + 1 ≤ m := hj_lt
      have h_fn_eq : (fun z => iteratedFDeriv ℝ j u z) = D j (le_of_lt hj_lt) :=
        funext (h_iter_eq_D j (le_of_lt hj_lt))
      rw [h_fn_eq]
      exact (hD_diff_at j hj_succ · |>.differentiableAt)
  · intro j hj
    have hiter : (fun x => iteratedFDeriv ℝ j u x) = D j hj :=
      funext (h_iter_eq_D j hj)
    rw [hiter]
    exact hD_uniform j hj

end DifferentialGeometry.Analysis.Calculus
