module

public import DifferentialGeometry.Analysis.ODE.Flow.LinearODE.GlobalExistence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
end

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Interval Topology

namespace DifferentialGeometry.Analysis.ODE

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem semigroup_commute_generator
    {T : ℝ → X →L[ℝ] X} {L : X →L[ℝ] X}
    (hT0 : T 0 = 1)
    (hTadd : ∀ s t : ℝ, T (s + t) = (T s).comp (T t))
    (hderiv : ∀ t x, HasDerivAt (fun s : ℝ => T s x) (L (T t x)) t)
    (a : ℝ) (y : X) : T a (L y) = L (T a y) := by
  have h0 : HasDerivAt (fun s : ℝ => T s y) (L y) 0 := by
    have h := hderiv 0 y
    rw [hT0] at h
    simpa using h
  have h1 : HasDerivAt (fun s : ℝ => T a (T s y)) (T a (L y)) 0 := by
    have h := (T a).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0
    exact h
  have h2 : HasDerivAt (fun s : ℝ => T s (T a y)) (L (T a y)) 0 := by
    have h := hderiv 0 (T a y)
    rw [hT0] at h
    simpa using h
  have heq : (fun s : ℝ => T a (T s y)) = fun s : ℝ => T s (T a y) := by
    funext s
    calc
      T a (T s y) = T (a + s) y := by rw [hTadd a s]; rfl
      _ = T (s + a) y := by rw [add_comm]
      _ = T s (T a y) := by rw [hTadd s a]; rfl
  rw [heq] at h1
  exact h1.unique h2

omit [CompleteSpace X] in
private theorem hasDerivAt_semigroup_orbit_comp
    {T : ℝ → X →L[ℝ] X} {L : X →L[ℝ] X}
    (hT0 : T 0 = 1)
    (hTadd : ∀ s t : ℝ, T (s + t) = (T s).comp (T t))
    (hderiv : ∀ t x, HasDerivAt (fun s : ℝ => T s x) (L (T t x)) t)
    {C t : ℝ} (hC : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖T s‖ ≤ C)
    {u : ℝ → X} {u' : X} {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) t)
    (hu : HasDerivAt u u' s) :
    HasDerivAt (fun r : ℝ => T (t - r) (u r))
      (T (t - s) u' - L (T (t - s) (u s))) s := by
  have hCnonneg : 0 ≤ C :=
    (norm_nonneg _).trans (hC 0 ⟨le_rfl, le_of_lt (lt_trans hs.1 hs.2)⟩)
  have hA : HasDerivAt (fun r : ℝ => T (t - r) (u r - u s)) (T (t - s) u') s := by
    have hmain : HasDerivAt (fun r : ℝ => T (t - s) (u r - u s)) (T (t - s) u') s :=
      (T (t - s)).hasFDerivAt.comp_hasDerivAt s (hu.sub_const (u s))
    have hrem : (fun r : ℝ =>
        T (t - r) (u r - u s) - T (t - s) (u r - u s)) =o[𝓝 s]
        (fun r : ℝ => r - s) := by
      rw [isLittleO_iff]
      intro ε hε
      set M : ℝ := C + ‖T (t - s)‖ + 1
      have hMpos : 0 < M := by
        have : 0 ≤ ‖T (t - s)‖ := norm_nonneg _
        simp only [M]
        linarith
      have hεM : 0 < ε / (2 * M) := by positivity
      have hε2 : 0 < ε / 2 := by positivity
      have hnear : ∀ᶠ r in 𝓝 s, r ∈ Set.Ioo (0 : ℝ) t :=
        Ioo_mem_nhds hs.1 hs.2
      have hTcont : Tendsto (fun r : ℝ => T (t - r) u') (𝓝 s) (𝓝 (T (t - s) u')) := by
        have h1 : Tendsto (fun r : ℝ => t - r) (𝓝 s) (𝓝 (t - s)) :=
          (continuous_const.sub continuous_id).tendsto s
        exact (hderiv (t - s) u').continuousAt.tendsto.comp h1
      have hev1 : ∀ᶠ r in 𝓝 s, ‖(T (t - r) - T (t - s)) u'‖ ≤ ε / 2 := by
        have h3 : Tendsto (fun r : ℝ => (T (t - r) - T (t - s)) u')
            (𝓝 s) (𝓝 0) := by
          have h := hTcont.sub_const (T (t - s) u')
          simpa only [sub_apply, sub_self] using h
        rw [Metric.tendsto_nhds] at h3
        filter_upwards [h3 (ε / 2) hε2] with r hr
        rw [dist_zero_right] at hr
        exact le_of_lt hr
      have hev2 : ∀ᶠ r in 𝓝 s,
          ‖u r - u s - (r - s) • u'‖ ≤ (ε / (2 * M)) * ‖r - s‖ := by
        have h4 : (fun r : ℝ => u r - u s - (r - s) • u') =o[𝓝 s]
            (fun r : ℝ => r - s) := hu.isLittleO
        rw [isLittleO_iff] at h4
        exact h4 hεM
      filter_upwards [hnear, hev1, hev2] with r hr hr1 hr2
      have hC' : ‖T (t - r)‖ ≤ C := hC (t - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hnorm : ‖T (t - r) - T (t - s)‖ ≤ M := by
        calc
          ‖T (t - r) - T (t - s)‖ ≤ ‖T (t - r)‖ + ‖T (t - s)‖ := norm_sub_le _ _
          _ ≤ C + ‖T (t - s)‖ := by gcongr
          _ ≤ M := by simp only [M]; linarith
      have hdecomp : (T (t - r)) (u r - u s) - (T (t - s)) (u r - u s) =
          (r - s) • ((T (t - r)) u' - (T (t - s)) u') +
            ((T (t - r)) (u r - u s - (r - s) • u') -
              (T (t - s)) (u r - u s - (r - s) • u')) := by
        have hv : u r - u s = (r - s) • u' + (u r - u s - (r - s) • u') := by
          abel
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_add, map_smul, smul_sub]
        abel
      have hr1' : ‖(T (t - r)) u' - (T (t - s)) u'‖ ≤ ε / 2 := by
        simpa only [sub_apply] using hr1
      rw [hdecomp]
      calc
        ‖(r - s) • ((T (t - r)) u' - (T (t - s)) u') +
            ((T (t - r)) (u r - u s - (r - s) • u') -
              (T (t - s)) (u r - u s - (r - s) • u'))‖
            ≤ ‖(r - s) • ((T (t - r)) u' - (T (t - s)) u')‖ +
              ‖(T (t - r)) (u r - u s - (r - s) • u') -
                (T (t - s)) (u r - u s - (r - s) • u')‖ :=
          norm_add_le _ _
        _ ≤ |r - s| * (ε / 2) + M * ((ε / (2 * M)) * ‖r - s‖) := by
          apply add_le_add
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hr1' (abs_nonneg _)
          · calc
              ‖(T (t - r)) (u r - u s - (r - s) • u') -
                  (T (t - s)) (u r - u s - (r - s) • u')‖
                  = ‖(T (t - r) - T (t - s))
                      (u r - u s - (r - s) • u')‖ := by rw [sub_apply]
              _ ≤ ‖T (t - r) - T (t - s)‖ *
                    ‖u r - u s - (r - s) • u'‖ :=
                (T (t - r) - T (t - s)).le_opNorm _
              _ ≤ M * ((ε / (2 * M)) * ‖r - s‖) := by gcongr
        _ = ε * ‖r - s‖ := by
          rw [Real.norm_eq_abs]
          field_simp [hMpos.ne']
          ring
    have hg : HasDerivAt (fun r : ℝ =>
        T (t - r) (u r - u s) - T (t - s) (u r - u s)) 0 s := by
      rw [hasDerivAt_iff_isLittleO]
      simpa using hrem
    have hsum := hmain.add hg
    convert hsum using 1
    · funext r
      rw [Pi.add_apply]
      abel
    · simp
  have hB : HasDerivAt (fun r : ℝ => T (t - r) (u s)) (-(L (T (t - s) (u s)))) s := by
    have harg : HasDerivAt (fun r : ℝ => t - r) (-1) s := by
      have h := (hasDerivAt_const s t).sub (hasDerivAt_id s)
      convert h using 1
      · funext r
        rfl
      · norm_num
    have h := (hderiv (t - s) (u s)).scomp s harg
    have h' : HasDerivAt (fun r : ℝ => T (t - r) (u s))
        ((-1 : ℝ) • L (T (t - s) (u s))) s := h
    simpa using h'
  have hw : (fun r : ℝ => T (t - r) (u r)) =
      fun r : ℝ => T (t - r) (u r - u s) + T (t - r) (u s) := by
    funext r
    rw [← map_add, sub_add_cancel]
  rw [hw]
  have hsum := hA.add hB
  convert hsum using 1
  rw [(semigroup_commute_generator hT0 hTadd hderiv (t - s) (u s)).symm]
  abel


theorem duhamel_representation
    (T : ℝ → X →L[ℝ] X) (L : X →L[ℝ] X)
    (hT0 : T 0 = 1)
    (hTadd : ∀ s t : ℝ, T (s + t) = (T s).comp (T t))
    (hderiv : ∀ t x, HasDerivAt (fun s : ℝ => T s x) (L (T t x)) t)
    {u u' : ℝ → X} {t : ℝ} (ht : 0 ≤ t)
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 t))
    (hu' : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt u (u' s) s)
    (hu0 : u 0 = 0)
    (hint : IntervalIntegrable (fun s : ℝ => T (t - s) (u' s - L (u s)))
      volume 0 t) :
    u t = ∫ s in (0 : ℝ)..t, T (t - s) (u' s - L (u s)) := by
  rcases eq_or_lt_of_le ht with h | htpos
  · subst h
    rw [hu0]
    simp
  have hpoint : ∀ x : X, ∃ C : ℝ, ∀ s : Set.Icc (0 : ℝ) t, ‖T (s : ℝ) x‖ ≤ C := by
    intro x
    have hcont : ContinuousOn (fun s : ℝ => T s x) (Set.Icc 0 t) :=
      fun s hs => (hderiv s x).continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
      hcont
    exact ⟨C, fun s => hC s s.2⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (ι := Set.Icc (0 : ℝ) t)
    (g := fun s : Set.Icc (0 : ℝ) t => T (s : ℝ)) hpoint
  have hC' : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖T s‖ ≤ C := fun s hs => hC ⟨s, hs⟩
  let w : ℝ → X := fun s => T (t - s) (u s)
  have hw_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt w (T (t - s) (u' s - L (u s))) s := by
    intro s hs
    have h := hasDerivAt_semigroup_orbit_comp (T := T) (L := L) hT0 hTadd hderiv
      hC' hs (hu' s hs)
    have h' : HasDerivAt w (T (t - s) (u' s) - L (T (t - s) (u s))) s := h
    convert h' using 1
    rw [map_sub, semigroup_commute_generator hT0 hTadd hderiv]
  have hu_zero_lim : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) := by
    have hc := hu.continuousOn.continuousWithinAt
      (show (0 : ℝ) ∈ Set.Icc 0 t from ⟨le_rfl, htpos.le⟩)
    refine hc.mono_left ?_
    rw [nhdsWithin_Icc_eq_nhdsGE htpos]
    exact nhdsWithin_mono _ Set.Ioi_subset_Ici_self
  have hu_t_lim : Tendsto u (𝓝[<] t) (𝓝 (u t)) := by
    have hc := hu.continuousOn.continuousWithinAt
      (show t ∈ Set.Icc (0 : ℝ) t from ⟨htpos.le, le_rfl⟩)
    refine hc.mono_left ?_
    rw [nhdsWithin_Icc_eq_nhdsLE htpos]
    exact nhdsWithin_mono _ Set.Iio_subset_Iic_self
  have hw_zero : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖w r‖ ≤ C * ‖u r‖ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htpos)] with r hr hrt
      have hr' : 0 < r := hr
      have hrt' : r < t := hrt
      dsimp only [w]
      calc
        ‖T (t - r) (u r)‖ ≤ ‖T (t - r)‖ * ‖u r‖ := (T (t - r)).le_opNorm _
        _ ≤ C * ‖u r‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact hC' (t - r) ⟨by linarith, by linarith⟩
    have hupper : Tendsto (fun r : ℝ => C * ‖u r‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hu_zero_lim.norm.const_mul C
      simpa only [hu0, norm_zero, mul_zero] using h
    exact squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) hnorm hupper
  have hw_t : Tendsto w (𝓝[<] t) (𝓝 (u t)) := by
    have hsplit : w =ᶠ[𝓝[<] t]
        fun r => T (t - r) (u r - u t) + T (t - r) (u t) :=
      Eventually.of_forall fun r => by
        dsimp only [w]
        rw [← map_add, sub_add_cancel]
    rw [tendsto_congr' hsplit]
    have h1 : Tendsto (fun r : ℝ => T (t - r) (u r - u t)) (𝓝[<] t) (𝓝 0) := by
      have hbase : Tendsto (fun r : ℝ => u r - u t) (𝓝[<] t) (𝓝 0) := by
        simpa only [sub_self] using hu_t_lim.sub_const (u t)
      have hnorm : ∀ᶠ r in 𝓝[<] t, ‖T (t - r) (u r - u t)‖ ≤ C * ‖u r - u t‖ := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds htpos)] with r hr hrt
        have hr' : r < t := hr
        have hrt' : 0 < r := hrt
        calc
          ‖T (t - r) (u r - u t)‖ ≤ ‖T (t - r)‖ * ‖u r - u t‖ :=
            (T (t - r)).le_opNorm _
          _ ≤ C * ‖u r - u t‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            exact hC' (t - r) ⟨by linarith, by linarith⟩
      have hupper : Tendsto (fun r : ℝ => C * ‖u r - u t‖) (𝓝[<] t) (𝓝 0) := by
        have h := hbase.norm.const_mul C
        simpa only [norm_zero, mul_zero] using h
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) hnorm hupper
    have h2 : Tendsto (fun r : ℝ => T (t - r) (u t)) (𝓝[<] t) (𝓝 (u t)) := by
      have harg : Tendsto (fun r : ℝ => t - r) (𝓝[<] t) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · have h : Tendsto (fun r : ℝ => t - r) (𝓝[<] t) (𝓝 0) := by
            have hc : ContinuousAt (fun r : ℝ => t - r) t := by fun_prop
            simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
          simpa only [Set.mem_ofPred_eq] using h
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact sub_pos.mpr (show r < t from hr)
      have horbit : Tendsto (fun s : ℝ => T s (u t)) (𝓝[>] (0 : ℝ)) (𝓝 (u t)) := by
        have h := (hderiv 0 (u t)).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rw [hT0] at h
        simpa using h
      have h' : Tendsto (fun r : ℝ => T (t - r) (u t)) (𝓝[<] t) (𝓝 (u t)) :=
        horbit.comp harg
      exact h'
    have hsum := h1.add h2
    simpa only [Pi.add_apply, zero_add] using hsum
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    htpos hw_deriv (by simpa only [w] using hint) hw_zero hw_t
  rw [sub_zero] at hftc
  exact hftc.symm

end DifferentialGeometry.Analysis.ODE
end
