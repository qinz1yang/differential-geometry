import DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Variational
import DifferentialGeometry.Analysis.ODE.Linear.SolutionOperator

noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section IccToIciIic

variable {y : ℝ → E} {y' : E} {a b τ : ℝ}

omit [CompleteSpace E] in
lemma hasDerivWithinAt_Ici_of_Icc
    (h : HasDerivWithinAt y y' (Icc a b) τ) (hτ : τ ∈ Ico a b) :
    HasDerivWithinAt y y' (Ici τ) τ := by
  apply h.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Ioo (a - 1) b, Ioo_mem_nhds (by linarith [hτ.1]) hτ.2, ?_⟩
  intro s hs
  refine ⟨hτ.1.trans hs.2, le_of_lt hs.1.2⟩

omit [CompleteSpace E] in
lemma hasDerivWithinAt_Iic_of_Icc
    (h : HasDerivWithinAt y y' (Icc a b) τ) (hτ : τ ∈ Ioc a b) :
    HasDerivWithinAt y y' (Iic τ) τ := by
  apply h.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Ioo a (b + 1), Ioo_mem_nhds hτ.1 (by linarith [hτ.2]), ?_⟩
  intro s hs
  refine ⟨le_of_lt hs.1.1, hs.2.trans hτ.2⟩

end IccToIciIic

section UniformExistence

variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}

theorem exists_isVariationalSolutionOn_Icc_of_short
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    (δ : E) :
    ∃ y : ℝ → E, IsVariationalSolutionOn f α δ t₀ y (Icc (t₀ - T) (t₀ + T)) := by
  have _hMT : M * T < 1 := hMT
  obtain ⟨S, hS⟩ := DifferentialGeometry.Analysis.ODE.linearODE_solutionOperator
    (A := fun t => fderiv ℝ (f t) (α t)) hT hM hA_cont hA_bd
  exact ⟨S δ, hS.1 δ⟩

end UniformExistence

section GronwallBound

variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}

omit [CompleteSpace E] in
theorem IsVariationalSolutionOn.norm_le_exp_of_mem_Icc
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {δ : E} {y : ℝ → E}
    (hy : IsVariationalSolutionOn f α δ t₀ y (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M) :
    ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖y t‖ ≤ ‖δ‖ * exp (M * T) := by
  intro t ht
  have h := DifferentialGeometry.Analysis.ODE.linearODE_solution_norm_le_exp
    (A := fun t => fderiv ℝ (f t) (α t)) hT hM hA_bd hy.1 hy.2 t ht
  simpa only [mul_comm] using h

end GronwallBound

section LinearMap

variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}

omit [CompleteSpace E] in
theorem IsVariationalSolutionOn.unique_Icc
    {T : ℝ} (hT : 0 < T)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    {δ : E} {y₁ y₂ : ℝ → E}
    (h₁ : IsVariationalSolutionOn f α δ t₀ y₁ (Icc (t₀ - T) (t₀ + T)))
    (h₂ : IsVariationalSolutionOn f α δ t₀ y₂ (Icc (t₀ - T) (t₀ + T))) :
    EqOn y₁ y₂ (Icc (t₀ - T) (t₀ + T)) := by
  obtain ⟨M, hM_nn, hMbd⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (α τ)‖ ≤ M := by
    have hcont_norm : ContinuousOn (fun τ => ‖fderiv ℝ (f τ) (α τ)‖)
        (Icc (t₀ - T) (t₀ + T)) :=
      continuous_norm.comp_continuousOn hA_cont
    have hcpt : IsCompact (Icc (t₀ - T) (t₀ + T)) := isCompact_Icc
    have hne : (Icc (t₀ - T) (t₀ + T)).Nonempty := ⟨t₀, ⟨by linarith, by linarith⟩⟩
    rcases hcpt.exists_isMaxOn hne hcont_norm with ⟨τ₁, _, hτ₁_max⟩
    exact ⟨‖fderiv ℝ (f τ₁) (α τ₁)‖, norm_nonneg _, fun τ hτ => hτ₁_max hτ⟩
  exact DifferentialGeometry.Analysis.ODE.linearODE_eqOn_of_initial_eq
    (A := fun t => fderiv ℝ (f t) (α t)) (le_of_lt hT) hM_nn hMbd
    (h₁.1.trans h₂.1.symm) h₁.2 h₂.2

def variationalSolutionFun
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M) :
    E → ℝ → E :=
  fun δ => (exists_isVariationalSolutionOn_Icc_of_short hT hM hMT hA_cont hA_bd δ).choose

lemma variationalSolutionFun_isSolution
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M) (δ : E) :
    IsVariationalSolutionOn f α δ t₀
      (variationalSolutionFun hT hM hMT hA_cont hA_bd δ)
      (Icc (t₀ - T) (t₀ + T)) :=
  (exists_isVariationalSolutionOn_Icc_of_short hT hM hMT hA_cont hA_bd δ).choose_spec

lemma variationalSolutionFun_linear
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    (c₁ c₂ : ℝ) (δ₁ δ₂ : E) {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    variationalSolutionFun hT hM hMT hA_cont hA_bd (c₁ • δ₁ + c₂ • δ₂) t
      = c₁ • variationalSolutionFun hT hM hMT hA_cont hA_bd δ₁ t
        + c₂ • variationalSolutionFun hT hM hMT hA_cont hA_bd δ₂ t := by
  set vSolution := variationalSolutionFun hT hM hMT hA_cont hA_bd with hvSolution
  set y₁ := vSolution δ₁ with hy₁
  set y₂ := vSolution δ₂ with hy₂
  set y₁₂ := vSolution (c₁ • δ₁ + c₂ • δ₂) with hy₁₂
  have h₁ : IsVariationalSolutionOn f α δ₁ t₀ y₁ (Icc (t₀ - T) (t₀ + T)) :=
    variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd δ₁
  have h₂ : IsVariationalSolutionOn f α δ₂ t₀ y₂ (Icc (t₀ - T) (t₀ + T)) :=
    variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd δ₂
  have h₁₂_alt : IsVariationalSolutionOn f α (c₁ • δ₁ + c₂ • δ₂) t₀
      (fun s => c₁ • y₁ s + c₂ • y₂ s) (Icc (t₀ - T) (t₀ + T)) :=
    h₁.linear_combination (c₁ := c₁) (c₂ := c₂) h₂
  have h₁₂ : IsVariationalSolutionOn f α (c₁ • δ₁ + c₂ • δ₂) t₀ y₁₂
      (Icc (t₀ - T) (t₀ + T)) :=
    variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd (c₁ • δ₁ + c₂ • δ₂)
  exact (IsVariationalSolutionOn.unique_Icc hT hA_cont h₁₂ h₁₂_alt) ht

lemma variationalSolutionFun_norm_le
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    (δ : E) {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    ‖variationalSolutionFun hT hM hMT hA_cont hA_bd δ t‖ ≤ exp (M * T) * ‖δ‖ := by
  have hsol := variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd δ
  exact DifferentialGeometry.Analysis.ODE.linearODE_solution_norm_le_exp
    (A := fun t => fderiv ℝ (f t) (α t)) (le_of_lt hT) hM hA_bd hsol.1 hsol.2 t ht

def variationalLinearMapAt
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    E →L[ℝ] E := by
  let L : E →ₗ[ℝ] E :=
  { toFun := fun δ => variationalSolutionFun hT hM hMT hA_cont hA_bd δ t,
    map_add' := fun δ₁ δ₂ => by
      have h := variationalSolutionFun_linear hT hM hMT hA_cont hA_bd 1 1 δ₁ δ₂ ht
      simpa using h,
    map_smul' := fun c δ => by
      have h0 :
          variationalSolutionFun hT hM hMT hA_cont hA_bd ((0 : ℝ) • δ + (0 : ℝ) • δ) t
            = (0 : ℝ) • variationalSolutionFun hT hM hMT hA_cont hA_bd δ t
              + (0 : ℝ) • variationalSolutionFun hT hM hMT hA_cont hA_bd δ t :=
        variationalSolutionFun_linear hT hM hMT hA_cont hA_bd 0 0 δ δ ht
      have h := variationalSolutionFun_linear hT hM hMT hA_cont hA_bd c 0 δ δ ht
      have h_lhs_eq : c • δ + (0 : ℝ) • δ = c • δ := by simp
      have h_rhs_eq : c • variationalSolutionFun hT hM hMT hA_cont hA_bd δ t
            + (0 : ℝ) • variationalSolutionFun hT hM hMT hA_cont hA_bd δ t
          = c • variationalSolutionFun hT hM hMT hA_cont hA_bd δ t := by simp
      rw [h_lhs_eq] at h
      rw [h_rhs_eq] at h
      exact h }
  refine L.mkContinuous (exp (M * T)) (fun δ => ?_)
  exact variationalSolutionFun_norm_le hT hM hMT hA_cont hA_bd δ ht

@[simp]
lemma variationalLinearMapAt_apply
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) (δ : E) :
    variationalLinearMapAt hT hM hMT hA_cont hA_bd ht δ
      = variationalSolutionFun hT hM hMT hA_cont hA_bd δ t := rfl

end LinearMap

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
