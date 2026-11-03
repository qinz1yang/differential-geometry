module

public import DifferentialGeometry.Analysis.ODE.Flow.LinearODE.GlobalExistence
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.ODE

open DifferentialGeometry.Analysis.ODE.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma hasDerivWithinAt_Ici_of_Icc
    {y : ℝ → E} {y' : E} {a b τ : ℝ}
    (h : HasDerivWithinAt y y' (Icc a b) τ) (hτ : τ ∈ Ico a b) :
    HasDerivWithinAt y y' (Ici τ) τ := by
  apply h.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Ioo (a - 1) b, Ioo_mem_nhds (by linarith [hτ.1]) hτ.2, ?_⟩
  intro s hs
  exact ⟨hτ.1.trans hs.2, le_of_lt hs.1.2⟩

lemma hasDerivWithinAt_Iic_of_Icc
    {y : ℝ → E} {y' : E} {a b τ : ℝ}
    (h : HasDerivWithinAt y y' (Icc a b) τ) (hτ : τ ∈ Ioc a b) :
    HasDerivWithinAt y y' (Iic τ) τ := by
  apply h.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Ioo a (b + 1), Ioo_mem_nhds hτ.1 (by linarith [hτ.2]), ?_⟩
  intro s hs
  exact ⟨le_of_lt hs.1.1, hs.2.trans hτ.2⟩

theorem linearODE_solution_norm_le_exp
    {A : ℝ → E →L[ℝ] E} {t₀ T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖A t‖ ≤ M)
    {δ : E} {y : ℝ → E} (hy₀ : y t₀ = δ)
    (hy : ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      HasDerivWithinAt y (A t (y t)) (Icc (t₀ - T) (t₀ + T)) t) :
    ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖y t‖ ≤ Real.exp (M * T) * ‖δ‖ := by
  intro t ht
  rcases le_or_gt t₀ t with htge | htlt
  · have hsub_R : Icc t₀ (t₀ + T) ⊆ Icc (t₀ - T) (t₀ + T) :=
      Icc_subset_Icc_left (by linarith)
    have hy_contR : ContinuousOn y (Icc t₀ (t₀ + T)) :=
      fun τ hτ => (hy τ (hsub_R hτ)).continuousWithinAt.mono hsub_R
    have hy_dR : ∀ τ ∈ Ico t₀ (t₀ + T),
        HasDerivWithinAt y (A τ (y τ)) (Ici τ) τ := by
      intro τ hτ
      have hτ_in : τ ∈ Icc (t₀ - T) (t₀ + T) := hsub_R ⟨hτ.1, le_of_lt hτ.2⟩
      exact hasDerivWithinAt_Ici_of_Icc (hy τ hτ_in) ⟨hτ_in.1, hτ.2⟩
    have hbound : ∀ τ ∈ Ico t₀ (t₀ + T), ‖A τ (y τ)‖ ≤ M * ‖y τ‖ + 0 := by
      intro τ hτ
      have hτ_in : τ ∈ Icc (t₀ - T) (t₀ + T) := hsub_R ⟨hτ.1, le_of_lt hτ.2⟩
      calc ‖A τ (y τ)‖ ≤ ‖A τ‖ * ‖y τ‖ := (A τ).le_opNorm _
        _ ≤ M * ‖y τ‖ := by
          have := hA_bd τ hτ_in
          gcongr
        _ = M * ‖y τ‖ + 0 := by ring
    have hinit : ‖y t₀‖ ≤ ‖δ‖ := by rw [hy₀]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := y) (f' := fun τ => A τ (y τ))
      (δ := ‖δ‖) (K := M) (ε := 0)
      hy_contR hy_dR hinit hbound
    have hht_R : t ∈ Icc t₀ (t₀ + T) := ⟨htge, ht.2⟩
    have hgr_t := hgr t hht_R
    rw [gronwallBound_ε0] at hgr_t
    have hexp_mono : Real.exp (M * (t - t₀)) ≤ Real.exp (M * T) := by
      apply Real.exp_le_exp.mpr
      have : t - t₀ ≤ T := by linarith [ht.2]
      nlinarith [hM, this]
    calc ‖y t‖ ≤ ‖δ‖ * Real.exp (M * (t - t₀)) := hgr_t
      _ ≤ ‖δ‖ * Real.exp (M * T) := by
        exact mul_le_mul_of_nonneg_left hexp_mono (norm_nonneg _)
      _ = Real.exp (M * T) * ‖δ‖ := by ring
  · have hsub_L : Icc (t₀ - T) t₀ ⊆ Icc (t₀ - T) (t₀ + T) :=
      Icc_subset_Icc_right (by linarith)
    have hy_contL : ContinuousOn y (Icc (t₀ - T) t₀) :=
      fun τ hτ => (hy τ (hsub_L hτ)).continuousWithinAt.mono hsub_L
    have hy_dL : ∀ τ ∈ Ioc (t₀ - T) t₀,
        HasDerivWithinAt y (A τ (y τ)) (Iic τ) τ := by
      intro τ hτ
      have hτ_in : τ ∈ Icc (t₀ - T) (t₀ + T) := hsub_L ⟨le_of_lt hτ.1, hτ.2⟩
      exact hasDerivWithinAt_Iic_of_Icc (hy τ hτ_in) ⟨hτ.1, by linarith [hτ.2]⟩
    let φ : ℝ → ℝ := fun s => 2 * t₀ - s
    let z : ℝ → E := y ∘ φ
    have hφ_cont : Continuous φ := by
      change Continuous (fun s : ℝ => 2 * t₀ - s)
      fun_prop
    have hz_cont : ContinuousOn z (Icc t₀ (t₀ + T)) := by
      apply hy_contL.comp hφ_cont.continuousOn
      intro s hs
      have h1 : t₀ ≤ s := hs.1
      have h2 : s ≤ t₀ + T := hs.2
      refine ⟨?_, ?_⟩
      · change t₀ - T ≤ 2 * t₀ - s
        linarith
      · change 2 * t₀ - s ≤ t₀
        linarith
    have hz_d : ∀ τ ∈ Ico t₀ (t₀ + T),
        HasDerivWithinAt z (-(A (2 * t₀ - τ)) (y (2 * t₀ - τ))) (Ici τ) τ := by
      intro τ hτ
      have hreflect_τ : 2 * t₀ - τ ∈ Ioc (t₀ - T) t₀ :=
        ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hy_d_τ := hy_dL (2 * t₀ - τ) hreflect_τ
      have hφ : HasDerivWithinAt φ (-1 : ℝ) (Ici τ) τ := by
        have h1 : HasDerivAt φ (-1 : ℝ) τ := by
          have h2 : HasDerivAt (fun s : ℝ => 2 * t₀ - s) (-1 : ℝ) τ :=
            (hasDerivAt_id' τ).const_sub (2 * t₀)
          exact h2
        exact h1.hasDerivWithinAt
      have hmaps : MapsTo φ (Ici τ) (Iic (2 * t₀ - τ)) := by
        intro s hs
        have hs_le : τ ≤ s := hs
        change 2 * t₀ - s ≤ 2 * t₀ - τ
        linarith
      have hcomp := HasDerivWithinAt.scomp (g₁ := y)
        (h := φ) τ hy_d_τ hφ hmaps
      change HasDerivWithinAt z _ (Ici τ) τ
      convert hcomp using 1
      module
    have hbound : ∀ τ ∈ Ico t₀ (t₀ + T),
        ‖-(A (2 * t₀ - τ)) (y (2 * t₀ - τ))‖ ≤ M * ‖z τ‖ + 0 := by
      intro τ hτ
      have hreflect : 2 * t₀ - τ ∈ Icc (t₀ - T) (t₀ + T) := by
        refine ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      rw [norm_neg]
      change ‖A (2 * t₀ - τ) (y (2 * t₀ - τ))‖ ≤ M * ‖z τ‖ + 0
      calc ‖A (2 * t₀ - τ) (y (2 * t₀ - τ))‖
          ≤ ‖A (2 * t₀ - τ)‖ * ‖y (2 * t₀ - τ)‖ := (A (2 * t₀ - τ)).le_opNorm _
        _ ≤ M * ‖z τ‖ := by
          have := hA_bd (2 * t₀ - τ) hreflect
          change _ * _ ≤ M * ‖y (2 * t₀ - τ)‖
          gcongr
        _ = M * ‖z τ‖ + 0 := by ring
    have hzinit : ‖z t₀‖ ≤ ‖δ‖ := by
      change ‖y (2 * t₀ - t₀)‖ ≤ ‖δ‖
      have h0 : 2 * t₀ - t₀ = t₀ := by ring
      rw [h0, hy₀]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := z) (f' := fun τ => -(A (2 * t₀ - τ)) (y (2 * t₀ - τ)))
      (δ := ‖δ‖) (K := M) (ε := 0)
      hz_cont hz_d hzinit hbound
    set τ' := 2 * t₀ - t with hτ'_def
    have hτ'_in : τ' ∈ Icc t₀ (t₀ + T) := ⟨by linarith [htlt.le], by linarith [ht.1]⟩
    have hgr_τ' := hgr τ' hτ'_in
    rw [gronwallBound_ε0] at hgr_τ'
    have hexp_mono : Real.exp (M * (τ' - t₀)) ≤ Real.exp (M * T) := by
      apply Real.exp_le_exp.mpr
      have : τ' - t₀ ≤ T := by change 2 * t₀ - t - t₀ ≤ T; linarith [ht.1]
      nlinarith [hM, this]
    have hz_eq : z τ' = y t := by
      change y (2 * t₀ - τ') = y t
      have : 2 * t₀ - τ' = t := by change 2 * t₀ - (2 * t₀ - t) = t; ring
      rw [this]
    rw [hz_eq] at hgr_τ'
    calc ‖y t‖ ≤ ‖δ‖ * Real.exp (M * (τ' - t₀)) := hgr_τ'
      _ ≤ ‖δ‖ * Real.exp (M * T) := by
        exact mul_le_mul_of_nonneg_left hexp_mono (norm_nonneg _)
      _ = Real.exp (M * T) * ‖δ‖ := by ring

theorem linearODE_eqOn_of_initial_eq
    {A : ℝ → E →L[ℝ] E} {t₀ T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖A t‖ ≤ M)
    {y₁ y₂ : ℝ → E} (h₀ : y₁ t₀ = y₂ t₀)
    (h₁ : ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      HasDerivWithinAt y₁ (A t (y₁ t)) (Icc (t₀ - T) (t₀ + T)) t)
    (h₂ : ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      HasDerivWithinAt y₂ (A t (y₂ t)) (Icc (t₀ - T) (t₀ + T)) t) :
    EqOn y₁ y₂ (Icc (t₀ - T) (t₀ + T)) := by
  let z : ℝ → E := fun t => y₁ t - y₂ t
  have hz₀ : z t₀ = 0 := by
    simp only [z, h₀, sub_self]
  have hz : ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      HasDerivWithinAt z (A t (z t)) (Icc (t₀ - T) (t₀ + T)) t := by
    intro t ht
    have h := (h₁ t ht).sub (h₂ t ht)
    have h' : HasDerivWithinAt (fun s : ℝ => y₁ s - y₂ s)
        (A t (y₁ t) - A t (y₂ t)) (Icc (t₀ - T) (t₀ + T)) t := h
    simpa only [z, map_sub] using h'
  intro t ht
  have hbound := linearODE_solution_norm_le_exp hT hM hA_bd (δ := 0) (y := z) hz₀ hz t ht
  rw [norm_zero, mul_zero] at hbound
  have hz_zero : z t = 0 := norm_le_zero_iff.mp hbound
  simpa only [z] using sub_eq_zero.mp hz_zero

theorem linearODE_solutionOperator [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {t₀ T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (hA : ContinuousOn A (Icc (t₀ - T) (t₀ + T)))
    (hAb : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖A t‖ ≤ M) :
    ∃ S : E → ℝ → E,
      (∀ δ, S δ t₀ = δ ∧ ∀ t ∈ Icc (t₀ - T) (t₀ + T),
        HasDerivWithinAt (S δ) (A t (S δ t)) (Icc (t₀ - T) (t₀ + T)) t) ∧
      (∀ δ t, t ∈ Icc (t₀ - T) (t₀ + T) → ‖S δ t‖ ≤ Real.exp (M * T) * ‖δ‖) ∧
      (∀ δ y, y t₀ = δ →
        (∀ t ∈ Icc (t₀ - T) (t₀ + T),
          HasDerivWithinAt y (A t (y t)) (Icc (t₀ - T) (t₀ + T)) t) →
        ∀ t ∈ Icc (t₀ - T) (t₀ + T), y t = S δ t) ∧
      (∀ (c₁ c₂ : ℝ) δ₁ δ₂ t, S (c₁ • δ₁ + c₂ • δ₂) t = c₁ • S δ₁ t + c₂ • S δ₂ t) ∧
      ∀ t ∈ Icc (t₀ - T) (t₀ + T), ∃ L : E →L[ℝ] E, ∀ δ, L δ = S δ t := by
  classical
  let a : ℝ := t₀ - T - 1
  let b : ℝ := t₀ + T + 1
  have ha : a < t₀ := by dsimp only [a]; linarith
  have hb : t₀ < b := by dsimp only [b]; linarith
  have hmem : t₀ ∈ Ioo a b := ⟨ha, hb⟩
  let Aext : ℝ → E →L[ℝ] E := fun t => A (max (t₀ - T) (min (t₀ + T) t))
  have hproj_cont : Continuous (fun t : ℝ => max (t₀ - T) (min (t₀ + T) t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hproj_mem : ∀ t : ℝ, max (t₀ - T) (min (t₀ + T) t) ∈ Icc (t₀ - T) (t₀ + T) := by
    intro t
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hAext_cont : Continuous Aext :=
    hA.comp_continuous hproj_cont hproj_mem
  have hAbig : ContinuousOn (Function.uncurry (fun (_ : Unit) (t : ℝ) => Aext t))
      (univ ×ˢ Ioo a b) := by
    have hcomp : ContinuousOn (fun p : Unit × ℝ => Aext p.2) (univ ×ˢ Ioo a b) :=
      hAext_cont.comp_continuousOn continuous_snd.continuousOn
    change ContinuousOn (fun p : Unit × ℝ => Aext p.2) (univ ×ˢ Ioo a b)
    exact hcomp
  have hAext_eq : ∀ t ∈ Icc (t₀ - T) (t₀ + T), Aext t = A t := by
    intro t ht
    simp only [Aext, min_eq_right ht.2, max_eq_right ht.1]
  let S : E → ℝ → E := fun δ t =>
    if t ∈ Icc (t₀ - T) (t₀ + T) then
      linearODESolution (fun (_ : Unit) (s : ℝ) => Aext s) a b t₀ (fun _ => δ) () t
    else 0
  have hS_eq (δ : E) :
      ∀ t ∈ Icc (t₀ - T) (t₀ + T), S δ t =
        linearODESolution (fun (_ : Unit) (s : ℝ) => Aext s) a b t₀ (fun _ => δ) () t := by
    intro t ht
    simp only [S]
    rw [ite_eq_left ht]
  have ht₀_mem : t₀ ∈ Icc (t₀ - T) (t₀ + T) := ⟨by linarith, by linarith⟩
  have hS₀ (δ : E) : S δ t₀ = δ := by
    rw [hS_eq δ t₀ ht₀_mem, linearODESolution_initial]
  have hS_deriv (δ : E) :
      ∀ t ∈ Icc (t₀ - T) (t₀ + T),
        HasDerivWithinAt (S δ) (A t (S δ t)) (Icc (t₀ - T) (t₀ + T)) t := by
    intro t ht
    have ht_open : t ∈ Ioo a b := by
      constructor
      · dsimp only [a]
        linarith [ht.1]
      · dsimp only [b]
        linarith [ht.2]
    have hd : HasDerivAt
        (linearODESolution (fun (_ : Unit) (s : ℝ) => Aext s) a b t₀ (fun _ => δ) ())
        (Aext t (linearODESolution (fun (_ : Unit) (s : ℝ) => Aext s) a b t₀ (fun _ => δ) () t)) t :=
      linearODESolution_hasDerivAt hmem hAbig (mem_univ ()) ht_open
    have hdW := hd.hasDerivWithinAt.congr
      (fun s hs => hS_eq δ s hs) (hS_eq δ t ht)
    have hderiv_eq : Aext t
        (linearODESolution (fun (_ : Unit) (s : ℝ) => Aext s) a b t₀ (fun _ => δ) () t) =
        A t (S δ t) := by
      rw [hAext_eq t ht, ← hS_eq δ t ht]
    exact hderiv_eq ▸ hdW
  have hlinear : ∀ (c₁ c₂ : ℝ) (δ₁ δ₂ : E) (t : ℝ),
      S (c₁ • δ₁ + c₂ • δ₂) t = c₁ • S δ₁ t + c₂ • S δ₂ t := by
    intro c₁ c₂ δ₁ δ₂ t
    by_cases ht : t ∈ Icc (t₀ - T) (t₀ + T)
    · have hlin : EqOn (S (c₁ • δ₁ + c₂ • δ₂))
          (fun t => c₁ • S δ₁ t + c₂ • S δ₂ t) (Icc (t₀ - T) (t₀ + T)) := by
        apply linearODE_eqOn_of_initial_eq hT.le hM hAb
        · rw [hS₀ (c₁ • δ₁ + c₂ • δ₂), hS₀ δ₁, hS₀ δ₂]
        · exact hS_deriv (c₁ • δ₁ + c₂ • δ₂)
        · intro s hs
          have h := ((hS_deriv δ₁ s hs).const_smul c₁).add
            ((hS_deriv δ₂ s hs).const_smul c₂)
          have h' : HasDerivWithinAt (fun u => c₁ • S δ₁ u + c₂ • S δ₂ u)
              (c₁ • A s (S δ₁ s) + c₂ • A s (S δ₂ s))
              (Icc (t₀ - T) (t₀ + T)) s := h
          simpa only [map_add, map_smul] using h'
      exact hlin ht
    · simp only [S, ht, ite_false, smul_zero, add_zero]
  refine ⟨S, ?_, ?_, ?_, hlinear, ?_⟩
  · intro δ
    exact ⟨hS₀ δ, hS_deriv δ⟩
  · intro δ t ht
    exact linearODE_solution_norm_le_exp hT.le hM hAb (hS₀ δ) (hS_deriv δ) t ht
  · intro δ y hy₀ hy t ht
    exact (linearODE_eqOn_of_initial_eq hT.le hM hAb (hy₀.trans (hS₀ δ).symm)
      hy (hS_deriv δ)) ht
  · intro t ht
    let L : E →ₗ[ℝ] E :=
    { toFun := fun δ => S δ t
      map_add' := fun δ₁ δ₂ => by
        have h := hlinear 1 1 δ₁ δ₂ t
        simpa only [one_smul] using h
      map_smul' := fun c δ => by
        have h := hlinear c 0 δ δ t
        simpa only [zero_smul, smul_zero, add_zero, RingHom.id_apply] using h }
    refine ⟨L.mkContinuous (Real.exp (M * T)) (fun δ => ?_), fun δ => rfl⟩
    exact linearODE_solution_norm_le_exp hT.le hM hAb (hS₀ δ) (hS_deriv δ) t ht

end DifferentialGeometry.Analysis.ODE
