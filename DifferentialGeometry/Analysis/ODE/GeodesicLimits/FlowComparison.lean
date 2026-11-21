module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Analysis.ODE.Flow.C1Regularity.ContDiffOnOne
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Basic

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped NNReal

namespace DifferentialGeometry.Analysis.ODE.GeodesicLimits

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem dist_le_gronwallBound_forward_Icc {v : ℝ → X → X} {S : Set X} {K : ℝ≥0}
    (hv : ∀ t, LipschitzOnWith K (v t) S) {f g f' g' : ℝ → X} {a b t₀ εf εg δ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (f_bound : ∀ t ∈ Icc a b, dist (f' t) (v t (f t)) ≤ εf)
    (g_bound : ∀ t ∈ Icc a b, dist (g' t) (v t (g t)) ≤ εg)
    (hfS : ∀ t ∈ Icc a b, f t ∈ S) (hgS : ∀ t ∈ Icc a b, g t ∈ S)
    (h0 : dist (f t₀) (g t₀) ≤ δ) :
    ∀ t ∈ Icc t₀ b, dist (f t) (g t) ≤ gronwallBound δ K (εf + εg) (t - t₀) := by
  have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
  have hsubIco : ∀ s ∈ Ico t₀ b, s ∈ Ico a b := fun s hs => ⟨ht₀.1.trans hs.1, hs.2⟩
  exact dist_le_of_approx_trajectories_ODE_of_mem (v := v) (s := fun _ => S) (K := K)
    (fun s _ => hv s) (fun s hs => (hf s (hsub hs)).continuousWithinAt.mono hsub)
    (fun s hs => (hf s (Ico_subset_Icc_self (hsubIco s hs))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem (hsubIco s hs)))
    (fun s hs => f_bound s (Ico_subset_Icc_self (hsubIco s hs)))
    (fun s hs => hfS s (Ico_subset_Icc_self (hsubIco s hs)))
    (fun s hs => (hg s (hsub hs)).continuousWithinAt.mono hsub)
    (fun s hs => (hg s (Ico_subset_Icc_self (hsubIco s hs))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem (hsubIco s hs)))
    (fun s hs => g_bound s (Ico_subset_Icc_self (hsubIco s hs)))
    (fun s hs => hgS s (Ico_subset_Icc_self (hsubIco s hs))) h0

theorem dist_le_gronwallBound_of_approx_trajectories_Icc {v : ℝ → X → X} {S : Set X} {K : ℝ≥0}
    (hv : ∀ t, LipschitzOnWith K (v t) S) {f g f' g' : ℝ → X} {a b t₀ εf εg δ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (f_bound : ∀ t ∈ Icc a b, dist (f' t) (v t (f t)) ≤ εf)
    (g_bound : ∀ t ∈ Icc a b, dist (g' t) (v t (g t)) ≤ εg)
    (hfS : ∀ t ∈ Icc a b, f t ∈ S) (hgS : ∀ t ∈ Icc a b, g t ∈ S)
    (h0 : dist (f t₀) (g t₀) ≤ δ) :
    ∀ t ∈ Icc a b, dist (f t) (g t) ≤ gronwallBound δ K (εf + εg) |t - t₀| := by
  intro t ht
  rcases le_total t₀ t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact dist_le_gronwallBound_forward_Icc hv ht₀ hf hg f_bound g_bound hfS hgS h0 t ⟨h, ht.2⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    have hneg : ∀ {φ φ' : ℝ → X}, (∀ s ∈ Icc a b, HasDerivWithinAt φ (φ' s) (Icc a b) s) →
        ∀ s ∈ Icc (-b) (-a), HasDerivWithinAt (fun u => φ (-u)) (-φ' (-s)) (Icc (-b) (-a)) s := by
      intro φ φ' hφ s hs
      have hs' : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hmaps : MapsTo (fun u : ℝ => -u) (Icc (-b) (-a)) (Icc a b) :=
        fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have h1 := (hφ (-s) hs').scomp s ((hasDerivAt_neg s).hasDerivWithinAt) hmaps
      simp only [neg_one_smul] at h1
      exact h1
    have hvneg : ∀ t, LipschitzOnWith K (fun z => -v (-t) z) S := fun t =>
      LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [dist_neg_neg]; exact (hv (-t)).dist_le_mul x hx y hy
    have hmem : ∀ s ∈ Icc (-b) (-a), -s ∈ Icc a b :=
      fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hres := dist_le_gronwallBound_forward_Icc (v := fun s z => -v (-s) z) (S := S) (K := K)
      (f := fun u => f (-u)) (g := fun u => g (-u))
      (f' := fun s => -f' (-s)) (g' := fun s => -g' (-s))
      (a := -b) (b := -a) (t₀ := -t₀) hvneg ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
      (hneg hf) (hneg hg)
      (fun s hs => by rw [dist_neg_neg]; exact f_bound _ (hmem s hs))
      (fun s hs => by rw [dist_neg_neg]; exact g_bound _ (hmem s hs))
      (fun s hs => hfS _ (hmem s hs)) (fun s hs => hgS _ (hmem s hs))
      (by simpa using h0) (-t) ⟨by linarith, by linarith [ht.1]⟩
    simpa [sub_eq_add_neg, add_comm] using hres

end DifferentialGeometry.Analysis.ODE.GeodesicLimits
end
end

section

set_option autoImplicit false

noncomputable section

open Set Function Filter Metric
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis.ODE.GeodesicLimits

open DifferentialGeometry.Analysis.ODE.Flow

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem _root_.DifferentialGeometry.Analysis.ODE.Flow.IsLocalFlow.congr_field
    {f g : ℝ → F → F} {t₀ : ℝ} {x₀ : F} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : F × ℝ → F}
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hfg : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc tmin tmax, f t (Φ (x, t)) = g t (Φ (x, t))) :
    IsLocalFlow g t₀ x₀ r tmin tmax Φ where
  minTime_le_initial := hΦ.minTime_le_initial
  initial_le_maxTime := hΦ.initial_le_maxTime
  apply_initial := hΦ.apply_initial
  hasDerivWithinAt := fun x hx t ht => by
    rw [← hfg x hx t ht]
    exact hΦ.hasDerivWithinAt x hx t ht
  continuousOn := hΦ.continuousOn
  exists_lipschitz := hΦ.exists_lipschitz

theorem _root_.DifferentialGeometry.Analysis.ODE.Flow.IsLocalFlow.mono_time
    {f : ℝ → F → F} {t₀ : ℝ} {x₀ : F} {r : ℝ≥0} {tmin tmax tmin' tmax' : ℝ} {Φ : F × ℝ → F}
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ) (hmin : tmin ≤ tmin') (hmin' : tmin' ≤ t₀)
    (hmax' : t₀ ≤ tmax') (hmax : tmax' ≤ tmax) :
    IsLocalFlow f t₀ x₀ r tmin' tmax' Φ where
  minTime_le_initial := hmin'
  initial_le_maxTime := hmax'
  apply_initial := hΦ.apply_initial
  hasDerivWithinAt := fun x hx t ht =>
    (hΦ.hasDerivWithinAt x hx t (Icc_subset_Icc hmin hmax ht)).mono (Icc_subset_Icc hmin hmax)
  continuousOn := hΦ.continuousOn.mono (prod_mono subset_rfl (Icc_subset_Icc hmin hmax))
  exists_lipschitz := by
    obtain ⟨L, hL⟩ := hΦ.exists_lipschitz
    exact ⟨L, fun t ht => hL t (Icc_subset_Icc hmin hmax ht)⟩

theorem contDiff_smul_of_tsupport_subset {n : WithTop ℕ∞} {Ω : Set F} (hΩ : IsOpen Ω)
    {χ : F → ℝ} (hχ : ContDiff ℝ n χ) (hχΩ : tsupport χ ⊆ Ω) {V : F → F}
    (hV : ContDiffOn ℝ n V Ω) : ContDiff ℝ n (fun z => χ z • V z) :=
  contDiffOn_univ.mp
    (DifferentialGeometry.Analysis.contDiffOn_cutoff_smul (S := univ) hΩ hχ hχΩ
      (by simpa only [univ_inter] using hV))

theorem exists_isLocalFlow_mapsTo_of_norm_le [CompleteSpace F] {w : F → F} {z₀ : F}
    {a r A M : ℝ≥0} {T : ℝ} (hT : 0 ≤ T) (hw : ∀ z, ‖w z‖ ≤ A)
    (hlip : LipschitzOnWith M w (closedBall z₀ a)) (hAT : (A : ℝ) * T ≤ a - r) :
    ∃ Φ : F × ℝ → F, IsLocalFlow (fun _ z => w z) 0 z₀ r (-T) T Φ ∧
      ∀ x ∈ closedBall z₀ r, ∀ t ∈ Icc (-T) T, Φ (x, t) ∈ closedBall z₀ a := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  have hpl : IsPicardLindelof (fun _ z => w z) (tmin := -T) (tmax := T) ⟨0, h0⟩ z₀ a r A M := by
    refine IsPicardLindelof.of_time_independent (fun z _ => hw z) hlip ?_
    have hmax : max (T - ((⟨0, h0⟩ : Icc (-T) T) : ℝ)) (((⟨0, h0⟩ : Icc (-T) T) : ℝ) - -T) = T := by
      simp
    rw [hmax]
    exact hAT
  obtain ⟨α, hα, L', hL'⟩ := hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  refine ⟨uncurry α, ?_, ?_⟩
  · refine
      { minTime_le_initial := by linarith
        initial_le_maxTime := hT
        apply_initial := fun x hx => (hα x hx).1
        hasDerivWithinAt := fun x hx t ht => (hα x hx).2 t ht
        continuousOn := ?_
        exists_lipschitz := ⟨L', hL'⟩ }
    exact continuousOn_prod_of_continuousOn_lipschitzOnWith _ L'
      (fun x hx => HasDerivWithinAt.continuousOn (hα x hx).2) hL'
  · intro x hx t ht
    have hmv := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := α x) (fun s hs => (hα x hx).2 s hs) (fun s _ => hw _) h0 ht
    have hinit : α x 0 = x := (hα x hx).1
    rw [hinit, sub_zero, Real.norm_eq_abs] at hmv
    have habs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have hAt : (A : ℝ) * |t| ≤ A * T := mul_le_mul_of_nonneg_left habs A.coe_nonneg
    rw [mem_closedBall] at hx ⊢
    have htri := dist_triangle (α x t) x z₀
    rw [dist_eq_norm (α x t) x] at htri
    change ‖α x t - x‖ ≤ (A : ℝ) * |t| at hmv
    simp only [uncurry_apply_pair]
    linarith

theorem exists_hasFDerivAt_flow_coprod [CompleteSpace F] {w : F → F} (hw : ContDiff ℝ 1 w)
    {z₀ : F} {r : ℝ≥0} {T : ℝ} {Φ : F × ℝ → F}
    (hΦ : IsLocalFlow (fun _ z => w z) 0 z₀ r (-T) T Φ) {M : ℝ} (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA : ∀ x ∈ closedBall z₀ r, ∀ t ∈ Icc (-T) T, ‖fderiv ℝ w (Φ (x, t))‖ ≤ M)
    {x : F} (hx : x ∈ ball z₀ r) {t : ℝ} (ht : t ∈ Ioo (-T) T) :
    ∃ L : F →L[ℝ] F,
      HasFDerivAt Φ (L.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (w (Φ (x, t))))) (x, t) ∧
      ∀ δ : F, ∃ y : ℝ → F,
        IsVariationalSolutionOn (fun _ z => w z) (fun s => Φ (x, s)) δ 0 y (Icc (-T) T) ∧
          y t = L δ := by
  have hT : 0 < T := by linarith [ht.1, ht.2]
  have hxr : dist x z₀ < r := mem_ball.mp hx
  set r' : ℝ≥0 := ⟨(r : ℝ) - dist x z₀, by linarith⟩ with hr'_def
  have hr'pos : 0 < r' := by
    change (0 : ℝ) < (r : ℝ) - dist x z₀
    linarith
  have hΦx : IsLocalFlow (fun _ z => w z) 0 x r' (-T) T Φ :=
    hΦ.restrict_center_of_norm_le (x₁ := x) (r' := r') (by
      change dist x z₀ + ((r : ℝ) - dist x z₀) ≤ r
      linarith)
  have hC1 : ContDiffOn ℝ 1 (uncurry fun (_ : ℝ) (z : F) => w z) univ :=
    (hw.comp contDiff_snd).contDiffOn
  have hsub : Icc (0 - T) (0 + T) ⊆ Icc (-T) T := by
    rw [zero_sub, zero_add]
  have hball : ∀ y ∈ closedBall x (r' : ℝ), y ∈ closedBall z₀ (r : ℝ) := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    have h1 : dist y x ≤ (r : ℝ) - dist x z₀ := hy
    linarith [dist_triangle y x z₀]
  have hx' : x ∈ closedBall z₀ (r : ℝ) := hball x (mem_closedBall_self hr'pos.le)
  have hAx : ∀ τ ∈ Icc (0 - T) (0 + T),
      ‖fderiv ℝ ((fun (_ : ℝ) (z : F) => w z) τ) (Φ ⟨x, τ⟩)‖ ≤ M :=
    fun τ hτ => hA x hx' τ (hsub hτ)
  have ht' : t ∈ Ioo (0 - T) (0 + T) := by
    rw [zero_sub, zero_add]
    exact ht
  have h := hasFDerivAt_flow_jointly_of_isLocalFlow hΦx hC1 hT hM hMT hsub hAx hr'pos ht'
  refine ⟨_, h, fun δ => ⟨variationalSolutionFun (f := fun _ z => w z)
    (α := fun s => Φ (x, s)) (t₀ := 0) hT hM hMT
    ((hΦx.continuousOn_fderiv_along_orbit hC1 x
      (Metric.mem_closedBall_self (le_of_lt (by exact_mod_cast hr'pos)))).mono hsub) hAx δ,
    ?_, rfl⟩⟩
  have hsol := variationalSolutionFun_isSolution (f := fun _ z => w z)
    (α := fun s => Φ (x, s)) (t₀ := 0) hT hM hMT
    ((hΦx.continuousOn_fderiv_along_orbit hC1 x
      (Metric.mem_closedBall_self (le_of_lt (by exact_mod_cast hr'pos)))).mono hsub) hAx δ
  exact hsol.mono (by rw [zero_sub, zero_add])

theorem contDiffAt_flow_of_mem [CompleteSpace F] {w : F → F} (hw : ContDiff ℝ 1 w)
    {z₀ : F} {r : ℝ≥0} {T : ℝ} {Φ : F × ℝ → F}
    (hΦ : IsLocalFlow (fun _ z => w z) 0 z₀ r (-T) T Φ) {M : ℝ} (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA : ∀ x ∈ closedBall z₀ r, ∀ t ∈ Icc (-T) T, ‖fderiv ℝ w (Φ (x, t))‖ ≤ M)
    {x : F} (hx : x ∈ ball z₀ ((r : ℝ) / 2)) {t : ℝ} (ht : t ∈ Ioo (-(T / 2)) (T / 2)) :
    ContDiffAt ℝ 1 Φ (x, t) := by
  have hT : 0 < T := by linarith [ht.1, ht.2]
  have hr : (0 : ℝ) < r := by
    have := mem_ball.mp hx
    linarith [dist_nonneg (x := x) (y := z₀)]
  have hC1 : ContDiffOn ℝ 1 (uncurry fun (_ : ℝ) (z : F) => w z) univ :=
    (hw.comp contDiff_snd).contDiffOn
  have hsub : Icc (0 - T) (0 + T) ⊆ Icc (-T) T := by
    rw [zero_sub, zero_add]
  have hMT' : M * (3 * T / 4) < 1 := by
    have : M * (3 * T / 4) ≤ M * T := mul_le_mul_of_nonneg_left (by linarith) hM
    linarith
  have hon := contDiffOn_flow_of_isLocalFlow hΦ hC1 (T_out := T) (T_mid := 3 * T / 4)
    (T := T / 2) (by linarith) (by linarith) (by linarith) hM hMT' hsub
    (ρ_out := r) (ρ_mid := 3 * r / 4) (ρ := r / 2) (r' := r / 4)
    (by
      change (0 : ℝ) < (r : ℝ) / 4
      linarith)
    (by
      change (r : ℝ) / 2 < 3 * (r : ℝ) / 4
      linarith)
    (by
      change 3 * (r : ℝ) / 4 < r
      linarith)
    (by
      change 3 * (r : ℝ) / 4 + (r : ℝ) / 4 ≤ r
      linarith)
    le_rfl
    (fun y hy τ hτ => hA y hy τ (hsub hτ))
  have hopen : IsOpen (ball z₀ (((r / 2 : ℝ≥0)) : ℝ) ×ˢ Ioo (0 - T / 2) (0 + T / 2)) :=
    isOpen_ball.prod isOpen_Ioo
  refine hon.contDiffAt (hopen.mem_nhds ⟨?_, ?_⟩)
  · change x ∈ ball z₀ ((r : ℝ) / 2)
    exact hx
  · rw [zero_sub, zero_add]
    exact ht

end DifferentialGeometry.Analysis.ODE.GeodesicLimits
end
end

set_option autoImplicit false

noncomputable section

open Set Function Filter Metric
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis.ODE.GeodesicLimits

open DifferentialGeometry.Analysis.ODE.Flow

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem gronwallBound_zero_le_mul_exp {K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    gronwallBound 0 K ε x ≤ ε * x * Real.exp (K * x) := by
  rcases eq_or_lt_of_le hK with hK0 | hKpos
  · rw [← hK0, gronwallBound_K0]
    simp
  · exact Flow.gronwallBound_zero_le hKpos hε hx

theorem norm_flow_sub_le {w₁ w₂ : F → F} {z₀ : F} {r : ℝ≥0} {T : ℝ} {Φ₁ Φ₂ : F × ℝ → F}
    (h₁ : IsLocalFlow (fun _ z => w₁ z) 0 z₀ r (-T) T Φ₁)
    (h₂ : IsLocalFlow (fun _ z => w₂ z) 0 z₀ r (-T) T Φ₂) {S : Set F} {M : ℝ≥0} {η : ℝ}
    (hlip : LipschitzOnWith M w₂ S) (hη : ∀ z ∈ S, ‖w₁ z - w₂ z‖ ≤ η)
    (h₁S : ∀ x ∈ closedBall z₀ r, ∀ t ∈ Icc (-T) T, Φ₁ (x, t) ∈ S)
    (h₂S : ∀ x ∈ closedBall z₀ r, ∀ t ∈ Icc (-T) T, Φ₂ (x, t) ∈ S)
    {x : F} (hx : x ∈ closedBall z₀ r) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    ‖Φ₁ (x, t) - Φ₂ (x, t)‖ ≤ η * |t| * Real.exp (M * |t|) := by
  have ht₀ : (0 : ℝ) ∈ Icc (-T) T := h₁.t₀_mem_Icc
  have hη0 : 0 ≤ η := le_trans (norm_nonneg _) (hη _ (h₁S x hx 0 ht₀))
  have hg := dist_le_gronwallBound_of_approx_trajectories_Icc (v := fun _ => w₂) (S := S) (K := M)
    (fun _ => hlip) (f := fun s => Φ₁ (x, s)) (g := fun s => Φ₂ (x, s))
    (f' := fun s => w₁ (Φ₁ (x, s))) (g' := fun s => w₂ (Φ₂ (x, s))) (εf := η) (εg := 0)
    (δ := 0) ht₀ (fun s hs => h₁.hasDerivWithinAt x hx s hs)
    (fun s hs => h₂.hasDerivWithinAt x hx s hs)
    (fun s hs => by
      rw [dist_eq_norm]
      exact hη _ (h₁S x hx s hs))
    (fun s _ => by simp)
    (fun s hs => h₁S x hx s hs) (fun s hs => h₂S x hx s hs)
    (by rw [h₁.apply_initial x hx, h₂.apply_initial x hx, dist_self]) t ht
  rw [add_zero, sub_zero, dist_eq_norm] at hg
  exact hg.trans (gronwallBound_zero_le_mul_exp M.coe_nonneg hη0 (abs_nonneg t))

theorem norm_sub_le_of_linear_odes {A₁ A₂ : ℝ → F →L[ℝ] F} {y₁ y₂ : ℝ → F} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) {M : ℝ≥0} {ε B : ℝ}
    (hy₁ : ∀ t ∈ Icc a b, HasDerivWithinAt y₁ (A₁ t (y₁ t)) (Icc a b) t)
    (hy₂ : ∀ t ∈ Icc a b, HasDerivWithinAt y₂ (A₂ t (y₂ t)) (Icc a b) t)
    (hA₂ : ∀ t ∈ Icc a b, ‖A₂ t‖ ≤ M) (hA : ∀ t ∈ Icc a b, ‖A₁ t - A₂ t‖ ≤ ε)
    (hB : ∀ t ∈ Icc a b, ‖y₁ t‖ ≤ B) (h0 : y₁ t₀ = y₂ t₀) :
    ∀ t ∈ Icc a b, ‖y₁ t - y₂ t‖ ≤ ε * B * |t - t₀| * Real.exp (M * |t - t₀|) := by
  classical
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) (hA t₀ ht₀)
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB t₀ ht₀)
  set v : ℝ → F → F := fun t y => (if t ∈ Icc a b then A₂ t else 0) y with hv_def
  have hv : ∀ t, LipschitzOnWith M (v t) univ := by
    intro t
    refine LipschitzOnWith.of_dist_le_mul fun y _ z _ => ?_
    rw [dist_eq_norm, dist_eq_norm]
    simp only [hv_def]
    rw [← map_sub]
    split_ifs with ht
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hA₂ t ht) (norm_nonneg _))
    · simp only [_root_.zero_apply, norm_zero]
      positivity
  intro t ht
  have hg := dist_le_gronwallBound_of_approx_trajectories_Icc (v := v) (S := univ) (K := M)
    hv (f := y₁) (g := y₂) (f' := fun s => A₁ s (y₁ s)) (g' := fun s => A₂ s (y₂ s))
    (εf := ε * B) (εg := 0) (δ := 0) ht₀ hy₁ hy₂
    (fun s hs => by
      simp only [hv_def, hs, ↓reduceIte]
      rw [dist_eq_norm, ← _root_.sub_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hA s hs) (hB s hs) (norm_nonneg _) hε0))
    (fun s hs => by simp only [hv_def, hs, ↓reduceIte, dist_self, le_refl])
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (by rw [h0, dist_self]) t ht
  rw [add_zero, dist_eq_norm] at hg
  refine hg.trans ?_
  have h := gronwallBound_zero_le_mul_exp M.coe_nonneg (mul_nonneg hε0 hB0)
    (abs_nonneg (t - t₀))
  exact h

theorem norm_fderiv_flow_sub_le [CompleteSpace F] {w₁ w₂ : F → F} (hw₁ : ContDiff ℝ 1 w₁)
    (hw₂ : ContDiff ℝ 1 w₂) {z₀ : F} {r : ℝ≥0} {T : ℝ} {Φ₁ Φ₂ : F × ℝ → F}
    (h₁ : IsLocalFlow (fun _ z => w₁ z) 0 z₀ r (-T) T Φ₁)
    (h₂ : IsLocalFlow (fun _ z => w₂ z) 0 z₀ r (-T) T Φ₂) {M : ℝ≥0} (hMT : M * T < 1)
    (hA₁ : ∀ x ∈ closedBall z₀ r, ∀ t ∈ Icc (-T) T, ‖fderiv ℝ w₁ (Φ₁ (x, t))‖ ≤ M)
    (hA₂ : ∀ x ∈ closedBall z₀ r, ∀ t ∈ Icc (-T) T, ‖fderiv ℝ w₂ (Φ₂ (x, t))‖ ≤ M)
    {x : F} (hx : x ∈ ball z₀ r) {ε : ℝ}
    (hε : ∀ s ∈ Icc (-T) T, ‖fderiv ℝ w₁ (Φ₁ (x, s)) - fderiv ℝ w₂ (Φ₂ (x, s))‖ ≤ ε)
    {t : ℝ} (ht : t ∈ Ioo (-T) T) :
    ‖fderiv ℝ Φ₁ (x, t) - fderiv ℝ Φ₂ (x, t)‖ ≤
      ε * Real.exp (M * T) * (T * Real.exp (M * T)) + ‖w₁ (Φ₁ (x, t)) - w₂ (Φ₂ (x, t))‖ := by
  have hT : 0 < T := by linarith [ht.1, ht.2]
  have ht₀ : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have htI : t ∈ Icc (-T) T := Ioo_subset_Icc_self ht
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) (hε 0 ht₀)
  have hx' : x ∈ closedBall z₀ (r : ℝ) := ball_subset_closedBall hx
  obtain ⟨L₁, hL₁, hy₁⟩ := exists_hasFDerivAt_flow_coprod hw₁ h₁ M.coe_nonneg hMT hA₁ hx ht
  obtain ⟨L₂, hL₂, hy₂⟩ := exists_hasFDerivAt_flow_coprod hw₂ h₂ M.coe_nonneg hMT hA₂ hx ht
  rw [hL₁.fderiv, hL₂.fderiv]
  have hE : 0 ≤ Real.exp (M * T) := (Real.exp_pos _).le
  have hC0 : 0 ≤ ε * Real.exp (M * T) * (T * Real.exp (M * T)) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hC0 (norm_nonneg _)) fun p => ?_
  rw [_root_.sub_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  have hsplit : L₁ p.1 + p.2 • w₁ (Φ₁ (x, t)) - (L₂ p.1 + p.2 • w₂ (Φ₂ (x, t))) =
      (L₁ p.1 - L₂ p.1) + p.2 • (w₁ (Φ₁ (x, t)) - w₂ (Φ₂ (x, t))) := by
    rw [smul_sub]; abel
  rw [hsplit]
  obtain ⟨y₁, hy₁sol, hy₁t⟩ := hy₁ p.1
  obtain ⟨y₂, hy₂sol, hy₂t⟩ := hy₂ p.1
  have hB : ∀ s ∈ Icc (-T) T, ‖y₁ s‖ ≤ Real.exp (M * T) * ‖p.1‖ := by
    intro s hs
    have hsol' : IsVariationalSolutionOn (fun _ z => w₁ z) (fun s => Φ₁ (x, s)) p.1 0 y₁
        (Icc (0 - T) (0 + T)) := by
      rw [zero_sub, zero_add]
      exact hy₁sol
    have h := IsVariationalSolutionOn.norm_le_exp_of_mem_Icc hT.le M.coe_nonneg hsol'
      (fun τ hτ => hA₁ x hx' τ (by rw [zero_sub, zero_add] at hτ; exact hτ)) s
      (by rw [zero_sub, zero_add]; exact hs)
    rw [mul_comm]
    exact h
  have hlin := norm_sub_le_of_linear_odes (A₁ := fun s => fderiv ℝ w₁ (Φ₁ (x, s)))
    (A₂ := fun s => fderiv ℝ w₂ (Φ₂ (x, s))) ht₀ (M := M) (ε := ε)
    (B := Real.exp (M * T) * ‖p.1‖) hy₁sol.2 hy₂sol.2 (fun s hs => hA₂ x hx' s hs) hε hB
    (by rw [hy₁sol.1, hy₂sol.1]) t htI
  rw [sub_zero, hy₁t, hy₂t] at hlin
  have habs : |t| ≤ T := abs_le.mpr ⟨htI.1, htI.2⟩
  have hexp : Real.exp (M * |t|) ≤ Real.exp (M * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs M.coe_nonneg)
  have hvar : ‖L₁ p.1 - L₂ p.1‖ ≤ ε * Real.exp (M * T) * (T * Real.exp (M * T)) * ‖p‖ := by
    refine hlin.trans ?_
    have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    calc ε * (Real.exp (M * T) * ‖p.1‖) * |t| * Real.exp (M * |t|)
        ≤ ε * (Real.exp (M * T) * ‖p‖) * T * Real.exp (M * T) := by gcongr
      _ = ε * Real.exp (M * T) * (T * Real.exp (M * T)) * ‖p‖ := by ring
  have hfield : ‖p.2 • (w₁ (Φ₁ (x, t)) - w₂ (Φ₂ (x, t)))‖ ≤
      ‖w₁ (Φ₁ (x, t)) - w₂ (Φ₂ (x, t))‖ * ‖p‖ := by
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _)
  calc ‖(L₁ p.1 - L₂ p.1) + p.2 • (w₁ (Φ₁ (x, t)) - w₂ (Φ₂ (x, t)))‖
      ≤ ‖L₁ p.1 - L₂ p.1‖ + ‖p.2 • (w₁ (Φ₁ (x, t)) - w₂ (Φ₂ (x, t)))‖ := norm_add_le _ _
    _ ≤ ε * Real.exp (M * T) * (T * Real.exp (M * T)) * ‖p‖ +
        ‖w₁ (Φ₁ (x, t)) - w₂ (Φ₂ (x, t))‖ * ‖p‖ := add_le_add hvar hfield
    _ = (ε * Real.exp (M * T) * (T * Real.exp (M * T)) +
        ‖w₁ (Φ₁ (x, t)) - w₂ (Φ₂ (x, t))‖) * ‖p‖ := by ring

end DifferentialGeometry.Analysis.ODE.GeodesicLimits
