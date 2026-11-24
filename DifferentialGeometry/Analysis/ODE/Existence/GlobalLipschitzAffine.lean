module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import DifferentialGeometry.Analysis.Calculus.Retraction.Ball
public import DifferentialGeometry.Analysis.ODE.Existence.ForwardVariationalFromZero

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

open Set Function Filter Metric Real
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem forward_solution_of_lipschitzWith_affine_bound
    {f : ℝ → E → E} {T : ℝ} (hT : 0 < T) {K : ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith K (f t))
    (hcont : ∀ x : E, ContinuousOn (fun t => f t x) (Icc (0 : ℝ) T))
    (haff : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : E, ‖f t x‖ ≤ C + (K : ℝ) * ‖x‖)
    (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ContinuousOn γ (Icc (0 : ℝ) T) ∧
      ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt γ (f t (γ t)) (Ici (0 : ℝ)) t := by
  set ρ : ℝ := gronwallBound ‖x₀‖ (K : ℝ) C T with hρ_def
  have hx₀_nn : (0 : ℝ) ≤ ‖x₀‖ := norm_nonneg _
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have hρ_nn : 0 ≤ ρ := by
    have hmono := gronwallBound_mono (δ := ‖x₀‖) (K := (K : ℝ)) (ε := C) hx₀_nn hC hK_nn
    have hle := hmono (show (0 : ℝ) ≤ T from le_of_lt hT)
    rw [gronwallBound_x0] at hle
    exact le_trans hx₀_nn hle
  have hret_lip : LipschitzWith 2 (ballRetraction (X := E) ρ) :=
    lipschitzWith_ballRetraction hρ_nn
  have hret_norm_le : ∀ x : E, ‖ballRetraction (X := E) ρ x‖ ≤ ‖x‖ := by
    intro x
    rw [ballRetraction, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (le_min zero_le_one (div_nonneg hρ_nn (norm_nonneg x)))]
    calc min 1 (ρ / ‖x‖) * ‖x‖ ≤ 1 * ‖x‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  have hret_ball : ∀ x : E, ‖ballRetraction (X := E) ρ x‖ ≤ ρ :=
    fun x => ballRetraction_mem_closedBall hρ_nn x
  set g : ℝ → E → E := fun t x => f t (ballRetraction (X := E) ρ x) with hg_def
  set Kret : ℝ≥0 := K * 2 with hKret_def
  set L : ℝ := C + (K : ℝ) * ρ with hL_def
  have hL_nn : 0 ≤ L := by
    have : 0 ≤ (K : ℝ) * ρ := mul_nonneg hK_nn hρ_nn
    rw [hL_def]; linarith
  have hg_lip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith Kret (g t) := by
    intro t ht
    have := (hlip t ht).comp hret_lip
    change LipschitzWith (K * 2) (f t ∘ ballRetraction (X := E) ρ)
    exact this
  have hg_norm_all : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : E, ‖g t x‖ ≤ L := by
    intro t ht x
    have h1 : ‖f t (ballRetraction (X := E) ρ x)‖ ≤
        C + (K : ℝ) * ‖ballRetraction (X := E) ρ x‖ := haff t ht _
    have h2 : (K : ℝ) * ‖ballRetraction (X := E) ρ x‖ ≤ (K : ℝ) * ρ :=
      mul_le_mul_of_nonneg_left (hret_ball x) hK_nn
    rw [hg_def]; rw [hL_def]; linarith
  have hg_aff : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : E, ‖g t x‖ ≤ C + (K : ℝ) * ‖x‖ := by
    intro t ht x
    have h1 : ‖f t (ballRetraction (X := E) ρ x)‖ ≤
        C + (K : ℝ) * ‖ballRetraction (X := E) ρ x‖ := haff t ht _
    have h2 : (K : ℝ) * ‖ballRetraction (X := E) ρ x‖ ≤ (K : ℝ) * ‖x‖ :=
      mul_le_mul_of_nonneg_left (hret_norm_le x) hK_nn
    rw [hg_def]; linarith
  have hg_cont : ∀ x : E, ContinuousOn (fun t => g t x) (Icc (0 : ℝ) T) := by
    intro x; rw [hg_def]; exact hcont (ballRetraction (X := E) ρ x)
  set LN : ℝ≥0 := ⟨L, hL_nn⟩ with hLN_def
  set aN : ℝ≥0 := ⟨L * T, mul_nonneg hL_nn (le_of_lt hT)⟩ with haN_def
  have hg_lip_ball : ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzOnWith Kret (g t) (closedBall x₀ aN) :=
    fun t ht => (hg_lip t ht).lipschitzOnWith (s := closedBall x₀ aN)
  have hg_cont_ball : ∀ x ∈ closedBall x₀ aN, ContinuousOn (g · x) (Icc (0 : ℝ) T) :=
    fun x _ => hg_cont x
  have hg_norm_ball : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall x₀ aN, ‖g t x‖ ≤ LN :=
    fun t ht x _ => hg_norm_all t ht x
  have hmul : (LN : ℝ) * T ≤ (aN : ℝ) - 0 := by
    change L * T ≤ L * T - 0
    rw [sub_zero]
  have hx_mem : x₀ ∈ closedBall x₀ (0 : ℝ≥0) := by
    rw [mem_closedBall, dist_self]; exact le_rfl
  obtain ⟨γ, hγ0, hγcont, hγderiv_g⟩ :=
    forward_picard_solution_from_zero (f := g) (x₀ := x₀) (a := aN) (r := (0 : ℝ≥0))
      (L := LN) (K := Kret) (δ := T) hT hg_lip_ball hg_cont_ball hg_norm_ball hmul hx_mem
  have hγderiv_Ici : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt γ (g t (γ t)) (Ici t) t :=
    fun t ht => hasDerivWithinAt_Ici_of_Ici_zero (hγderiv_g t ht) ht.1
  have hγ_apriori : ∀ t ∈ Icc (0 : ℝ) T, ‖γ t‖ ≤ ρ := by
    have hbound : ∀ x ∈ Ico (0 : ℝ) T, ‖g x (γ x)‖ ≤ (K : ℝ) * ‖γ x‖ + C := by
      intro x hx
      have := hg_aff x ⟨hx.1, le_of_lt hx.2⟩ (γ x)
      linarith
    have ha : ‖γ 0‖ ≤ ‖x₀‖ := by rw [hγ0]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := γ) (f' := fun x => g x (γ x)) (δ := ‖x₀‖) (K := (K : ℝ)) (ε := C)
      hγcont hγderiv_Ici ha hbound
    intro t ht
    have hgr_t := hgr t ht
    have hmono := gronwallBound_mono (δ := ‖x₀‖) (K := (K : ℝ)) (ε := C) hx₀_nn hC hK_nn
    have h_le : gronwallBound ‖x₀‖ (K : ℝ) C (t - 0) ≤ gronwallBound ‖x₀‖ (K : ℝ) C T := by
      apply hmono; have : t ≤ T := ht.2; linarith
    rw [hρ_def]; exact le_trans hgr_t h_le
  refine ⟨γ, hγ0, hγcont, ?_⟩
  intro t ht
  have hγt_ball : ‖γ t‖ ≤ ρ := hγ_apriori t ⟨ht.1, le_of_lt ht.2⟩
  have hretγ : ballRetraction (X := E) ρ (γ t) = γ t :=
    ballRetraction_eq_self_of_mem hγt_ball
  have hgeq : g t (γ t) = f t (γ t) := by
    change f t (ballRetraction (X := E) ρ (γ t)) = f t (γ t)
    rw [hretγ]
  have := hγderiv_g t ht
  rwa [hgeq] at this

end DifferentialGeometry.Analysis.ODE

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_hasDerivAt_on_Ioo_of_lipschitz
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) {T : ℝ} (hT : 0 < T) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt γ (v (γ t)) t := by
  have hC : 0 ≤ ‖v 0‖ := norm_nonneg _
  have hbound : ∀ y : E, ‖v y‖ ≤ ‖v 0‖ + (K : ℝ) * ‖y‖ := by
    intro y
    have h := hv.dist_le_mul y 0
    calc
      ‖v y‖ = ‖v y - v 0 + v 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖v y - v 0‖ + ‖v 0‖ := norm_add_le _ _
      _ ≤ (K : ℝ) * ‖y‖ + ‖v 0‖ := by
        gcongr
        simpa [dist_eq_norm] using h
      _ = ‖v 0‖ + (K : ℝ) * ‖y‖ := by ring
  obtain ⟨γf, hγf0, _hγfcont, hγfderiv⟩ :=
    forward_solution_of_lipschitzWith_affine_bound (f := fun _ : ℝ => v) hT
      (K := K) (C := ‖v 0‖) hC (fun _ _ => hv) (fun _ => continuous_const.continuousOn)
      (fun _ _ y => hbound y) x
  have hvneg : LipschitzWith K (fun y : E => -v y) := by
    refine LipschitzWith.of_dist_le_mul (fun a b => ?_)
    have h : dist (-v a) (-v b) = dist (v a) (v b) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : -v a - -v b = -(v a - v b) := by abel
      rw [hsub, norm_neg]
    rw [h]
    exact hv.dist_le_mul a b
  have hboundneg : ∀ y : E, ‖-v y‖ ≤ ‖v 0‖ + (K : ℝ) * ‖y‖ := by
    intro y
    simpa only [norm_neg] using hbound y
  obtain ⟨γb, hγb0, _hγbcont, hγbderiv⟩ :=
    forward_solution_of_lipschitzWith_affine_bound (f := fun _ : ℝ => fun y : E => -v y) hT
      (K := K) (C := ‖v 0‖) hC (fun _ _ => hvneg) (fun _ => continuous_const.continuousOn)
      (fun _ _ y => hboundneg y) x
  let γ : ℝ → E := fun t => if 0 ≤ t then γf t else γb (-t)
  refine ⟨γ, ?_, ?_⟩
  · simp [γ, hγf0]
  · intro t ht
    rcases lt_trichotomy t 0 with htneg | htzero | htpos
    · have hnegpos : 0 < -t := by linarith
      have hmem : -t ∈ Ico (0 : ℝ) T := ⟨le_of_lt hnegpos, by linarith [ht.1]⟩
      have hbase : HasDerivAt γb (-v (γb (-t))) (-t) :=
        (hγbderiv (-t) hmem).hasDerivAt (Ici_mem_nhds hnegpos)
      have hcomp := HasDerivAt.scomp (x := t) hbase (hasDerivAt_neg' t)
      have hfun : γ =ᶠ[𝓝 t] (γb ∘ fun s : ℝ => -s) :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds htneg) (fun s hs => by
          change (if 0 ≤ s then γf s else γb (-s)) = γb (-s)
          rw [ite_eq_right (not_le.mpr hs)])
      have hval : γ t = (γb ∘ fun s : ℝ => -s) t := by
        change (if 0 ≤ t then γf t else γb (-t)) = γb (-t)
        rw [ite_eq_right (not_le.mpr htneg)]
      have hcomp' : HasDerivAt (γb ∘ fun s : ℝ => -s) (v (γ t)) t := by
        simpa [Function.comp_apply, hval] using hcomp
      exact hcomp'.congr_of_eventuallyEq hfun
    · subst htzero
      have ht0 : (0 : ℝ) ∈ Ico (0 : ℝ) T := ⟨le_rfl, hT⟩
      have hright : HasDerivWithinAt γ (v (γ 0)) (Ici (0 : ℝ)) 0 := by
        have h : HasDerivWithinAt γ (v (γf 0)) (Ici (0 : ℝ)) 0 :=
          (hγfderiv 0 ht0).congr_of_eventuallyEq
            (Filter.eventually_of_mem self_mem_nhdsWithin (fun s hs => by
              dsimp only [γ]
              rw [ite_eq_left (show 0 ≤ s from hs)]))
            (by
              dsimp only [γ]
              rw [ite_eq_left le_rfl])
        simpa [γ, hγf0] using h
      have hleft : HasDerivWithinAt γ (v (γ 0)) (Iic (0 : ℝ)) 0 := by
        have hbase : HasDerivWithinAt γb (-v (γb 0)) (Ici (0 : ℝ)) 0 :=
          hγbderiv 0 ht0
        have hneg : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Iic (0 : ℝ)) 0 :=
          (hasDerivAt_neg' 0).hasDerivWithinAt
        have hcomp := HasDerivWithinAt.scomp_of_eq (x := 0) (y := 0) hbase hneg
          (fun s hs => by simpa using hs) (by norm_num)
        have hfun : γ =ᶠ[𝓝[Iic (0 : ℝ)] 0] (γb ∘ fun s : ℝ => -s) :=
          Filter.eventually_of_mem self_mem_nhdsWithin (fun s hs => by
            by_cases hs0 : s = 0
            · subst hs0
              change (if 0 ≤ (0 : ℝ) then γf 0 else γb (-0)) = γb (-0)
              rw [ite_eq_left le_rfl, hγf0]
              simpa using hγb0.symm
            · have hslt : s < 0 := lt_of_le_of_ne hs hs0
              change (if 0 ≤ s then γf s else γb (-s)) = γb (-s)
              rw [ite_eq_right (not_le.mpr hslt)])
        have hval : γ 0 = (γb ∘ fun s : ℝ => -s) 0 := by
          change (if 0 ≤ (0 : ℝ) then γf 0 else γb (-0)) = γb (-0)
          rw [ite_eq_left le_rfl, hγf0]
          simpa using hγb0.symm
        have hcomp' : HasDerivWithinAt (γb ∘ fun s : ℝ => -s) (v (γ 0)) (Iic (0 : ℝ)) 0 := by
          simpa [Function.comp_apply, hval] using hcomp
        exact hcomp'.congr_of_eventuallyEq hfun hval
      have hderiv : HasDerivAt γ (v (γ 0)) 0 := by
        rw [← hasDerivWithinAt_univ]
        simpa only [Ici_union_Iic] using hright.union hleft
      simpa using hderiv
    · have hmem : t ∈ Ico (0 : ℝ) T := ⟨le_of_lt htpos, ht.2⟩
      have hbase : HasDerivAt γf (v (γf t)) t :=
        (hγfderiv t hmem).hasDerivAt (Ici_mem_nhds htpos)
      have hfun : γ =ᶠ[𝓝 t] γf :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds htpos) (fun s hs => by
          change (if 0 ≤ s then γf s else γb (-s)) = γf s
          rw [ite_eq_left (le_of_lt hs)])
      have hγt : γ t = γf t := hfun.eq_of_nhds
      simpa [hγt] using hbase.congr_of_eventuallyEq hfun

theorem exists_globalIntegralCurve_of_lipschitz
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (v (γ t)) t := by
  classical
  have hchoice : ∀ n : ℕ, ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1),
        HasDerivAt γ (v (γ t)) t := by
    intro n
    exact exists_hasDerivAt_on_Ioo_of_lipschitz hv x (by positivity)
  choose γ hγ0 hγderiv using hchoice
  let N : ℝ → ℕ := fun t => Nat.floor |t|
  let γg : ℝ → E := fun t => γ (N t) t
  refine ⟨γg, ?_, ?_⟩
  · simp [γg, N, hγ0]
  · intro t
    let n : ℕ := N t
    have htn : |t| < (n : ℝ) + 1 := by
      simpa only [n, N] using Nat.lt_floor_add_one |t|
    have htn' : t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      rw [mem_Ioo]
      exact abs_lt.mp htn
    refine (hγderiv n t htn').congr_of_eventuallyEq ?_
    have hball : Metric.ball t (((n : ℝ) + 1 - |t|) / 2) ∈ 𝓝 t := by
      apply Metric.ball_mem_nhds
      linarith
    filter_upwards [hball] with s hs
    have hsabs : |s| < (n : ℝ) + 1 := by
      have hd : |s - t| < ((n : ℝ) + 1 - |t|) / 2 := by
        simpa [Real.dist_eq] using hs
      have htri : |s| ≤ |t| + |s - t| := by
        calc
          |s| = |t + (s - t)| := by ring_nf
          _ ≤ |t| + |s - t| := abs_add_le _ _
      linarith
    let m : ℕ := N s
    have hsm : |s| < (m : ℝ) + 1 := by
      simpa only [m, N] using Nat.lt_floor_add_one |s|
    let k : ℕ := min m n
    have hk : |s| < (k : ℝ) + 1 := by
      rcases le_total m n with hmn | hnm
      · have hkeq : k = m := min_eq_left hmn
        simpa only [hkeq] using hsm
      · have hkeq : k = n := min_eq_right hnm
        simpa only [hkeq] using hsabs
    have hzero : (0 : ℝ) ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
      rw [mem_Ioo]
      constructor <;> linarith
    have hsIoo : s ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1) := by
      rw [mem_Ioo]
      exact (abs_lt.mp hk)
    have hmIoo : ∀ u ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1),
        HasDerivAt (γ m) (v (γ m u)) u := by
      intro u hu
      apply hγderiv m u
      rw [mem_Ioo] at hu ⊢
      have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast min_le_left m n
      constructor <;> linarith [hu.1, hu.2]
    have hnIoo : ∀ u ∈ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1),
        HasDerivAt (γ n) (v (γ n u)) u := by
      intro u hu
      apply hγderiv n u
      rw [mem_Ioo] at hu ⊢
      have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast min_le_right m n
      constructor <;> linarith [hu.1, hu.2]
    have heq : EqOn (γ m) (γ n) (Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1)) :=
      ODE_solution_unique_of_mem_Ioo
        (v := fun _ : ℝ => v) (K := K) (s := fun _ => Set.univ)
        (fun _ _ => hv.lipschitzOnWith) hzero
        (fun u hu => ⟨hmIoo u hu, Set.mem_univ _⟩)
        (fun u hu => ⟨hnIoo u hu, Set.mem_univ _⟩)
        (by simp only [hγ0])
    simpa only [γg, m] using heq hsIoo

end DifferentialGeometry.Analysis.ODE

end
