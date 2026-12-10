module

public import DifferentialGeometry.Analysis.Elliptic.HarmonicMap.AnalyticRegularityGradient
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.CarrierChart
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

section AnalyticRegularityMajorant

set_option autoImplicit false

noncomputable section

open Set Filter Metric Finset
open scoped Topology ENNReal NNReal Nat ContDiff

namespace DifferentialGeometry.Analysis.Elliptic.HarmonicMap

def risingF (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => HarmonicMap.risingF s n * (s + n)

@[simp] theorem risingF_zero (s : ℝ) : risingF s 0 = 1 := rfl

theorem risingF_succ (s : ℝ) (n : ℕ) :
    risingF s (n + 1) = risingF s n * (s + n) := rfl

theorem risingF_succ_left (s : ℝ) (n : ℕ) :
    risingF s (n + 1) = s * risingF (s + 1) n := by
  induction n with
  | zero => simp [risingF_succ]
  | succ n ih =>
      rw [risingF_succ, ih, risingF_succ]
      push_cast
      ring

theorem risingF_nonneg {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : 0 ≤ risingF s n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [risingF_succ]
      exact mul_nonneg ih (by positivity)

theorem risingF_mono {s s' : ℝ} (hs : 0 ≤ s) (hss' : s ≤ s') (n : ℕ) :
    risingF s n ≤ risingF s' n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [risingF_succ, risingF_succ]
      exact mul_le_mul ih (by linarith) (by positivity) (risingF_nonneg (hs.trans hss') n)

theorem risingF_one (n : ℕ) : risingF 1 n = n ! := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [risingF_succ, ih, Nat.factorial_succ]
      push_cast
      ring

theorem risingF_half_le_factorial (n : ℕ) : risingF (1 / 2) n ≤ n ! := by
  rw [← risingF_one]
  exact risingF_mono (by norm_num) (by norm_num) n

theorem risingF_three_halves (k : ℕ) :
    risingF (3 / 2) k = (2 * k + 1) * risingF (1 / 2) k := by
  have h1 := risingF_succ_left (1 / 2) k
  have h2 := risingF_succ (1 / 2) k
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h1
  linarith

theorem risingF_add_antidiagonal (a b : ℝ) (n : ℕ) :
    risingF (a + b) n =
      ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) * (risingF a ij.1 * risingF b ij.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_antidiagonal_choose_succ_mul (fun i j => risingF a i * risingF b j) n,
        ← sum_add_distrib, risingF_succ, ih, sum_mul]
      refine sum_congr rfl fun ij hij => ?_
      have hij' : ij.1 + ij.2 = n := mem_antidiagonal.mp hij
      have hch : n.choose ij.2 = n.choose ij.1 := (Nat.choose_symm_of_eq_add hij'.symm).symm
      rw [hch, risingF_succ, risingF_succ]
      have hc : (n : ℝ) = ij.1 + ij.2 := by exact_mod_cast hij'.symm
      rw [hc]
      ring

theorem risingF_add (a b : ℝ) (n : ℕ) :
    risingF (a + b) n =
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) * risingF a i * risingF b (n - i) := by
  rw [risingF_add_antidiagonal, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (n.choose i : ℝ) * (risingF a i * risingF b j)) n]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem sum_majorant_eq (A S H lam : ℝ) (ℓ n : ℕ) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
        (A * ((ℓ + 1 : ℕ)! : ℝ) * S ^ (ℓ + 1) * H ^ i *
          risingF ((((ℓ + 1 : ℕ) : ℝ) + 1) / 2) i) *
        (lam * H ^ (n - i + 1) * risingF (1 / 2) (n - i) / 2) =
      (lam * S) * (A * (ℓ ! : ℝ) * S ^ ℓ * H ^ (n + 1) *
        risingF (((ℓ : ℝ) + 1) / 2) (n + 1)) := by
  have hterm : ∀ i ∈ range (n + 1), (n.choose i : ℝ) *
        (A * ((ℓ + 1 : ℕ)! : ℝ) * S ^ (ℓ + 1) * H ^ i *
          risingF ((((ℓ + 1 : ℕ) : ℝ) + 1) / 2) i) *
        (lam * H ^ (n - i + 1) * risingF (1 / 2) (n - i) / 2) =
      (A * ((ℓ + 1 : ℕ)! : ℝ) * S ^ (ℓ + 1) * H ^ (n + 1) * lam / 2) *
        ((n.choose i : ℝ) * risingF ((((ℓ + 1 : ℕ) : ℝ) + 1) / 2) i *
          risingF (1 / 2) (n - i)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hp : H ^ i * H ^ (n - i + 1) = H ^ (n + 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc (n.choose i : ℝ) *
          (A * ((ℓ + 1 : ℕ)! : ℝ) * S ^ (ℓ + 1) * H ^ i *
            risingF ((((ℓ + 1 : ℕ) : ℝ) + 1) / 2) i) *
          (lam * H ^ (n - i + 1) * risingF (1 / 2) (n - i) / 2)
        = (A * ((ℓ + 1 : ℕ)! : ℝ) * S ^ (ℓ + 1) * (H ^ i * H ^ (n - i + 1)) * lam / 2) *
          ((n.choose i : ℝ) * risingF ((((ℓ + 1 : ℕ) : ℝ) + 1) / 2) i *
            risingF (1 / 2) (n - i)) := by ring
      _ = _ := by rw [hp]
  rw [sum_congr rfl hterm, ← mul_sum, ← risingF_add, risingF_succ_left,
    Nat.factorial_succ]
  have harg : (((ℓ + 1 : ℕ) : ℝ) + 1) / 2 + 1 / 2 = ((ℓ : ℝ) + 1) / 2 + 1 := by
    push_cast
    ring
  rw [harg]
  push_cast
  ring

theorem norm_iteratedFDerivWithin_comp_le_risingF_aux.{u} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Fu Gu : Type u} [NormedAddCommGroup Fu]
    [NormedSpace ℝ Fu] [NormedAddCommGroup Gu] [NormedSpace ℝ Gu] {g : Fu → Gu} {f : E → Fu}
    {n : ℕ} {s : Set E} {t : Set Fu} {x : E} (hg : ContDiffOn ℝ n g t) (hf : ContDiffOn ℝ n f s)
    (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s) (hst : MapsTo f s t) (hx : x ∈ s)
    {A S H lam : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S) (hH : 0 ≤ H) (hlamS : lam * S ≤ 1)
    (ℓ : ℕ)
    (hC : ∀ m, m ≤ n → ‖iteratedFDerivWithin ℝ m g t (f x)‖ ≤ A * ((ℓ + m)! : ℝ) * S ^ (ℓ + m))
    (hD : ∀ j, 1 ≤ j → j ≤ n →
      ‖iteratedFDerivWithin ℝ j f s x‖ ≤ lam * H ^ j * risingF (1 / 2) (j - 1) / 2) :
    ‖iteratedFDerivWithin ℝ n (g ∘ f) s x‖ ≤
      A * (ℓ ! : ℝ) * S ^ ℓ * H ^ n * risingF (((ℓ : ℝ) + 1) / 2) n := by
  induction n using Nat.case_strong_induction_on generalizing Gu ℓ with
  | zero =>
    have h := hC 0 le_rfl
    simp only [add_zero, norm_iteratedFDerivWithin_zero] at h
    simpa [norm_iteratedFDerivWithin_zero] using h
  | succ n IH =>
  have M : (n : ℕ∞ω) < n.succ := Nat.cast_lt.2 n.lt_succ_self
  have I : ∀ i ∈ Finset.range (n + 1),
      ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ g t ∘ f) s x‖ ≤
        A * ((ℓ + 1 : ℕ)! : ℝ) * S ^ (ℓ + 1) * H ^ i *
          risingF ((((ℓ + 1 : ℕ) : ℝ) + 1) / 2) i := by
    intro i hi
    simp only [Finset.mem_range_succ_iff] at hi
    apply IH i hi
    · apply hg.fderivWithin ht
      grw [Nat.cast_succ, hi]
    · exact hf.of_le (Nat.cast_le.2 (hi.trans n.le_succ))
    · intro j hj
      have : ‖iteratedFDerivWithin ℝ j (fderivWithin ℝ g t) t (f x)‖ =
          ‖iteratedFDerivWithin ℝ (j + 1) g t (f x)‖ := by
        rw [iteratedFDerivWithin_succ_eq_comp_right ht (hst hx), Function.comp_apply,
          LinearIsometryEquiv.norm_map]
      rw [this]
      have h := hC (j + 1) (add_le_add (hj.trans hi) le_rfl)
      rwa [show ℓ + (j + 1) = ℓ + 1 + j by ring] at h
    · intro j hj h'j
      exact hD j hj (h'j.trans (hi.trans n.le_succ))
  have J : ∀ i, ‖iteratedFDerivWithin ℝ (n - i) (fderivWithin ℝ f s) s x‖ ≤
      lam * H ^ (n - i + 1) * risingF (1 / 2) (n - i) / 2 := by
    intro i
    have h := hD (n - i + 1) (by simp) (Nat.succ_le_succ tsub_le_self)
    simp only [Nat.add_sub_cancel] at h
    simpa [iteratedFDerivWithin_succ_eq_comp_right hs hx] using h
  have hP : 0 ≤ A * (ℓ ! : ℝ) * S ^ ℓ * H ^ (n + 1) *
      risingF (((ℓ : ℝ) + 1) / 2) (n + 1) := by
    have := risingF_nonneg (s := ((ℓ : ℝ) + 1) / 2) (by positivity) (n + 1)
    positivity
  calc
    ‖iteratedFDerivWithin ℝ (n + 1) (g ∘ f) s x‖ =
        ‖iteratedFDerivWithin ℝ n (fun y : E => fderivWithin ℝ (g ∘ f) s y) s x‖ := by
      rw [iteratedFDerivWithin_succ_eq_comp_right hs hx, Function.comp_apply,
        LinearIsometryEquiv.norm_map]
    _ = ‖iteratedFDerivWithin ℝ n (fun y : E => ContinuousLinearMap.compL ℝ E Fu Gu
        (fderivWithin ℝ g t (f y)) (fderivWithin ℝ f s y)) s x‖ := by
      congr 1
      refine iteratedFDerivWithin_congr (fun y hy => ?_) hx _
      apply fderivWithin_comp _ _ _ hst (hs y hy)
      · exact hg.differentiableOn (by positivity) _ (hst hy)
      · exact hf.differentiableOn (by positivity) _ hy
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ g t ∘ f) s x‖ *
          ‖iteratedFDerivWithin ℝ (n - i) (fderivWithin ℝ f s) s x‖ := by
      exact (ContinuousLinearMap.compL ℝ E Fu Gu).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
        ((hg.fderivWithin ht (by simp)).comp (hf.of_le M.le) hst) (hf.fderivWithin hs (by simp))
        hs hx le_rfl (ContinuousLinearMap.norm_compL_le ℝ E Fu Gu)
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (A * ((ℓ + 1 : ℕ)! : ℝ) * S ^ (ℓ + 1) * H ^ i *
          risingF ((((ℓ + 1 : ℕ) : ℝ) + 1) / 2) i) *
        (lam * H ^ (n - i + 1) * risingF (1 / 2) (n - i) / 2) := by
      gcongr with i hi
      · have := risingF_nonneg (s := (((ℓ + 1 : ℕ) : ℝ) + 1) / 2) (by positivity) i
        positivity
      · exact I i hi
      · exact J i
    _ = (lam * S) * (A * (ℓ ! : ℝ) * S ^ ℓ * H ^ (n + 1) *
        risingF (((ℓ : ℝ) + 1) / 2) (n + 1)) := sum_majorant_eq A S H lam ℓ n
    _ ≤ 1 * (A * (ℓ ! : ℝ) * S ^ ℓ * H ^ (n + 1) *
        risingF (((ℓ : ℝ) + 1) / 2) (n + 1)) := mul_le_mul_of_nonneg_right hlamS hP
    _ = _ := one_mul _

theorem norm_iteratedFDeriv_comp_le_risingF.{u} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Fu Gu : Type u} [NormedAddCommGroup Fu]
    [NormedSpace ℝ Fu] [NormedAddCommGroup Gu] [NormedSpace ℝ Gu] {g : Fu → Gu} {f : E → Fu}
    {n : ℕ} {s : Set E} {t : Set Fu} {x : E} (hg : ContDiffOn ℝ n g t) (hf : ContDiffOn ℝ n f s)
    (ht : IsOpen t) (hs : IsOpen s) (hst : MapsTo f s t) (hx : x ∈ s)
    {A S H lam : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S) (hH : 0 ≤ H) (hlamS : lam * S ≤ 1)
    (hC : ∀ m, m ≤ n → ‖iteratedFDeriv ℝ m g (f x)‖ ≤ A * (m ! : ℝ) * S ^ m)
    (hD : ∀ j, 1 ≤ j → j ≤ n →
      ‖iteratedFDeriv ℝ j f x‖ ≤ lam * H ^ j * risingF (1 / 2) (j - 1) / 2) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ A * H ^ n * risingF (1 / 2) n := by
  have h := norm_iteratedFDerivWithin_comp_le_risingF_aux hg hf ht.uniqueDiffOn
    hs.uniqueDiffOn hst hx hA hS hH hlamS 0
    (fun m hm => by
      rw [iteratedFDerivWithin_of_isOpen m ht (hst hx), zero_add]
      exact hC m hm)
    (fun j hj hjn => by
      rw [iteratedFDerivWithin_of_isOpen j hs hx]
      exact hD j hj hjn)
  rw [iteratedFDerivWithin_of_isOpen n hs hx] at h
  simpa using h

section Cauchy

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem norm_iteratedFDeriv_le_of_hasFPowerSeriesOnBall {Γ : F → G}
    {p : FormalMultilinearSeries ℝ F G} {y : F} {r : ℝ≥0∞} (h : HasFPowerSeriesOnBall Γ p y r)
    (m : ℕ) : ‖iteratedFDeriv ℝ m Γ y‖ ≤ (m ! : ℝ) * ‖p m‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [h.iteratedFDeriv_eq_sum_of_completeSpace]
  calc ‖∑ σ : Equiv.Perm (Fin m), p m (fun i => v (σ i))‖
      ≤ ∑ σ : Equiv.Perm (Fin m), ‖p m‖ * ∏ i, ‖v i‖ := by
        refine norm_sum_le_of_le _ fun σ _ => ?_
        refine ((p m).le_opNorm _).trans_eq ?_
        rw [Equiv.prod_comp σ (fun i => ‖v i‖)]
    _ = (m ! : ℝ) * ‖p m‖ * ∏ i, ‖v i‖ := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem exists_local_cauchy_bound {Γ : F → G} {y₀ : F} (h : AnalyticAt ℝ Γ y₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A S : ℝ, 0 ≤ A ∧ 0 ≤ S ∧
      ∀ y ∈ ball y₀ ρ, ∀ m : ℕ, ‖iteratedFDeriv ℝ m Γ y‖ ≤ A * (m ! : ℝ) * S ^ m := by
  obtain ⟨p, r, hp⟩ := h
  obtain ⟨r₁, hr₁0, hr₁r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr₁0' : (0 : ℝ≥0) < r₁ := by exact_mod_cast hr₁0
  set r₀ : ℝ≥0 := r₁ / 2 with hr₀def
  have hr₀ : 0 < r₀ := by rw [hr₀def]; positivity
  have hr₀r₁ : r₀ + r₀ = r₁ := by rw [hr₀def]; exact add_halves r₁
  have hrad : ((r₀ : ℝ≥0∞) + (r₀ : ℝ≥0∞)) < p.radius := by
    rw [← ENNReal.coe_add, hr₀r₁]
    exact hr₁r.trans_le hp.r_le
  have hsumm := p.changeOriginSeries_summable_aux₁ hrad
  set T : ℝ≥0 := ∑' s : Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
    ‖p (s.1 + s.2.1)‖₊ * r₀ ^ s.2.1 * r₀ ^ s.1 with hT
  refine ⟨r₀, by exact_mod_cast hr₀, T, (r₀ : ℝ)⁻¹, T.coe_nonneg, by positivity, ?_⟩
  intro y hy m
  set x : F := y - y₀ with hxdef
  have hx : ‖x‖₊ < r₀ := by
    have : dist y y₀ < r₀ := hy
    rw [dist_eq_norm] at this
    exact_mod_cast this
  have hr₀r : (r₀ : ℝ≥0∞) < r := by
    refine lt_of_le_of_lt ?_ hr₁r
    have : r₀ ≤ r₁ := by
      rw [← hr₀r₁]
      exact le_add_of_nonneg_left (by positivity)
    exact_mod_cast this
  have hxr : (‖x‖₊ : ℝ≥0∞) < r := (ENNReal.coe_lt_coe.mpr hx).trans hr₀r
  have hq := hp.changeOrigin hxr
  rw [show y₀ + x = y by rw [hxdef]; abel] at hq
  have h1 := norm_iteratedFDeriv_le_of_hasFPowerSeriesOnBall hq m
  have hxrad : (‖x‖₊ : ℝ≥0∞) < p.radius := hxr.trans_le hp.r_le
  have hco := p.nnNorm_changeOrigin_le m hxrad
  have hsm : Summable fun s : Σ l : ℕ, { s : Finset (Fin (m + l)) // s.card = l } =>
      ‖p (m + s.1)‖₊ * r₀ ^ s.1 * r₀ ^ m :=
    (NNReal.summable_sigma.1 hsumm).1 m
  have hle : ∀ s : Σ l : ℕ, { s : Finset (Fin (m + l)) // s.card = l },
      ‖p (m + s.1)‖₊ * ‖x‖₊ ^ s.1 * r₀ ^ m ≤ ‖p (m + s.1)‖₊ * r₀ ^ s.1 * r₀ ^ m := by
    intro s
    gcongr
  have h2 : ‖p.changeOrigin x m‖₊ * r₀ ^ m ≤ T := by
    calc ‖p.changeOrigin x m‖₊ * r₀ ^ m
        ≤ (∑' s : Σ l : ℕ, { s : Finset (Fin (m + l)) // s.card = l },
            ‖p (m + s.1)‖₊ * ‖x‖₊ ^ s.1) * r₀ ^ m := by gcongr
      _ = ∑' s : Σ l : ℕ, { s : Finset (Fin (m + l)) // s.card = l },
            ‖p (m + s.1)‖₊ * ‖x‖₊ ^ s.1 * r₀ ^ m := (NNReal.tsum_mul_right _ _).symm
      _ ≤ ∑' s : Σ l : ℕ, { s : Finset (Fin (m + l)) // s.card = l },
            ‖p (m + s.1)‖₊ * r₀ ^ s.1 * r₀ ^ m :=
          Summable.tsum_le_tsum hle (NNReal.summable_of_le hle hsm) hsm
      _ ≤ T := by
          have hinj := NNReal.tsum_comp_le_tsum_of_inj hsumm
            (sigma_mk_injective (i := m) (β := fun k => Σ l : ℕ,
              { s : Finset (Fin (k + l)) // s.card = l }))
          exact hinj
  have h2' : ‖p.changeOrigin x m‖ * (r₀ : ℝ) ^ m ≤ T := by exact_mod_cast h2
  have hr₀' : (0 : ℝ) < r₀ := by exact_mod_cast hr₀
  have h3 : ‖p.changeOrigin x m‖ ≤ (T : ℝ) * ((r₀ : ℝ)⁻¹) ^ m := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr₀' m)]
    exact h2'
  calc ‖iteratedFDeriv ℝ m Γ y‖ ≤ (m ! : ℝ) * ‖p.changeOrigin x m‖ := h1
    _ ≤ (m ! : ℝ) * ((T : ℝ) * ((r₀ : ℝ)⁻¹) ^ m) := by gcongr
    _ = (T : ℝ) * (m ! : ℝ) * ((r₀ : ℝ)⁻¹) ^ m := by ring

theorem exists_cauchy_bound {Γ : F → G} {K : Set F} (hK : IsCompact K)
    (hΓ : ∀ y ∈ K, AnalyticAt ℝ Γ y) :
    ∃ A S : ℝ, 0 ≤ A ∧ 0 ≤ S ∧
      ∀ y ∈ K, ∀ m : ℕ, ‖iteratedFDeriv ℝ m Γ y‖ ≤ A * (m ! : ℝ) * S ^ m := by
  have hloc : ∀ y₀ ∈ K, ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : ℝ, ∃ S : ℝ, 0 ≤ A ∧ 0 ≤ S ∧
      ∀ y ∈ ball y₀ ρ, ∀ m : ℕ, ‖iteratedFDeriv ℝ m Γ y‖ ≤ A * (m ! : ℝ) * S ^ m :=
    fun y₀ hy₀ => exists_local_cauchy_bound (hΓ y₀ hy₀)
  choose! ρ hρ A S hA hS hb using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun y₀ => ball y₀ (ρ y₀))
    (fun y₀ hy₀ => ball_mem_nhds y₀ (hρ y₀ hy₀))
  refine ⟨∑ y₀ ∈ t, A y₀, ∑ y₀ ∈ t, S y₀, sum_nonneg fun i hi => hA i (htK i hi),
    sum_nonneg fun i hi => hS i (htK i hi), ?_⟩
  intro y hy m
  obtain ⟨y₀, hy₀t, hyb⟩ := mem_iUnion₂.mp (hcover hy)
  refine (hb y₀ (htK y₀ hy₀t) y hyb m).trans ?_
  have hA' : A y₀ ≤ ∑ y₀ ∈ t, A y₀ :=
    single_le_sum (fun i hi => hA i (htK i hi)) hy₀t
  have hS' : S y₀ ≤ ∑ y₀ ∈ t, S y₀ :=
    single_le_sum (fun i hi => hS i (htK i hi)) hy₀t
  have hSy := hS y₀ (htK y₀ hy₀t)
  have hAy := hA y₀ (htK y₀ hy₀t)
  have hsA : 0 ≤ ∑ y₀ ∈ t, A y₀ := hAy.trans hA'
  gcongr

end Cauchy

end DifferentialGeometry.Analysis.Elliptic.HarmonicMap
end
end AnalyticRegularityMajorant

section AnalyticRegularityTaylor

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Topology ENNReal NNReal Nat ContDiff

namespace DifferentialGeometry.Analysis.Elliptic.HarmonicMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def taylorSeries (f : E → F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun n => ((n ! : ℝ)⁻¹) • iteratedFDeriv ℝ n f x

theorem norm_taylorSeries_le {f : E → F} {x : E} {C K : ℝ}
    (hb : ∀ n : ℕ, ‖iteratedFDeriv ℝ n f x‖ ≤ C * K ^ n * n !) (n : ℕ) :
    ‖taylorSeries f x n‖ ≤ C * K ^ n := by
  have hpos : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [taylorSeries, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_le_iff₀ hpos]
  linarith [hb n]

theorem norm_apply_diag_le {n : ℕ} (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (y : E) : ‖L (fun _ => y)‖ ≤ ‖L‖ * ‖y‖ ^ n := by
  have h := L.le_opNorm (fun _ => y)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

variable [CompleteSpace F]

theorem analyticAt_of_norm_iteratedFDeriv_le {f : E → F} {x : E} {r C K : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hf : ContDiffOn ℝ ∞ f (ball x r))
    (hb : ∀ n : ℕ, ∀ y ∈ ball x r, ‖iteratedFDeriv ℝ n f y‖ ≤ C * K ^ n * n !) :
    AnalyticAt ℝ f x := by
  have hx : x ∈ ball x r := mem_ball_self hr
  have hC : 0 ≤ C := by
    have h := hb 0 x hx
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at h
    exact (norm_nonneg _).trans h
  set ρ : ℝ := min r K⁻¹ with hρdef
  have hρ : 0 < ρ := lt_min hr (inv_pos.mpr hK)
  have hKρ : K * ρ ≤ 1 := by
    calc K * ρ ≤ K * K⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = 1 := mul_inv_cancel₀ hK.ne'
  have hpb := norm_taylorSeries_le (fun n => hb n x hx)
  refine ⟨taylorSeries f x, ENNReal.ofReal ρ, ?_⟩
  refine ⟨?_, ENNReal.ofReal_pos.mpr hρ, ?_⟩
  · have hbd : ∀ n : ℕ, ‖taylorSeries f x n‖ * ((ρ.toNNReal : ℝ≥0) : ℝ) ^ n ≤ C := by
      intro n
      rw [Real.coe_toNNReal _ hρ.le]
      calc ‖taylorSeries f x n‖ * ρ ^ n ≤ C * K ^ n * ρ ^ n :=
            mul_le_mul_of_nonneg_right (hpb n) (pow_nonneg hρ.le n)
        _ = C * (K * ρ) ^ n := by rw [mul_pow, mul_assoc]
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ (mul_nonneg hK.le hρ.le) hKρ) hC
        _ = C := mul_one C
    have h := (taylorSeries f x).le_radius_of_bound C hbd
    exact h
  · intro y hy
    have hyρ : ‖y‖ < ρ := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy
      exact (ENNReal.ofReal_lt_ofReal_iff hρ).mp hy
    have hyr : ‖y‖ < r := hyρ.trans_le (min_le_left _ _)
    set q : ℝ := K * ‖y‖ with hqdef
    have hq0 : 0 ≤ q := mul_nonneg hK.le (norm_nonneg y)
    have hq1 : q < 1 := by
      calc q < K * ρ := mul_lt_mul_of_pos_left hyρ hK
        _ ≤ 1 := hKρ
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • y ∈ ball x r := by
      intro t ht
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      calc t * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg y)
        _ < r := by rw [one_mul]; exact hyr
    have hterm : ∀ n, ‖taylorSeries f x n (fun _ => y)‖ ≤ C * q ^ n := by
      intro n
      calc ‖taylorSeries f x n (fun _ => y)‖ ≤ ‖taylorSeries f x n‖ * ‖y‖ ^ n :=
            norm_apply_diag_le _ y
        _ ≤ C * K ^ n * ‖y‖ ^ n := mul_le_mul_of_nonneg_right (hpb n) (pow_nonneg (norm_nonneg y) n)
        _ = C * q ^ n := by rw [hqdef, mul_pow, mul_assoc]
    have hsum : Summable fun n => ‖taylorSeries f x n (fun _ => y)‖ :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm
        ((summable_geometric_of_lt_one hq0 hq1).mul_left C)
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsum]
    have hrem : ∀ n : ℕ, ‖f (x + y) - ∑ i ∈ Finset.range (n + 1),
        taylorSeries f x i (fun _ => y)‖ ≤ C * ((n + 1 : ℕ) * q ^ (n + 1)) := by
      intro n
      have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := n) (f := f) (x := x) (y := y)
        (fun t ht => (hf.contDiffAt (isOpen_ball.mem_nhds (hseg t ht))).of_le
          (by exact_mod_cast le_top))
      have hsumeq : ∑ i ∈ Finset.range (n + 1), taylorSeries f x i (fun _ => y) =
          ∑ k ∈ Finset.range (n + 1), (k ! : ℝ)⁻¹ • (iteratedFDeriv ℝ k f x (fun _ => y)) := by
        rfl
      rw [hsumeq, hT, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < n !)]
      have hint : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ n •
          iteratedFDeriv ℝ (n + 1) f (x + t • y) (fun _ => y)‖ ≤
            C * K ^ (n + 1) * (n + 1) ! * ‖y‖ ^ (n + 1) * |1 - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        rw [uIoc_of_le zero_le_one] at ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        have h1 : |1 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        rw [norm_smul, Real.norm_eq_abs, abs_pow]
        calc |1 - t| ^ n * ‖iteratedFDeriv ℝ (n + 1) f (x + t • y) (fun _ => y)‖
            ≤ 1 * (‖iteratedFDeriv ℝ (n + 1) f (x + t • y)‖ * ‖y‖ ^ (n + 1)) :=
              mul_le_mul (pow_le_one₀ (abs_nonneg _) h1) (norm_apply_diag_le _ y)
                (norm_nonneg _) zero_le_one
          _ ≤ 1 * (C * K ^ (n + 1) * (n + 1) ! * ‖y‖ ^ (n + 1)) := by
              gcongr
              exact hb (n + 1) _ (hseg t ht')
          _ = C * K ^ (n + 1) * (n + 1) ! * ‖y‖ ^ (n + 1) := one_mul _
      have hfac : ((n + 1) ! : ℝ) = (n + 1 : ℕ) * n ! := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hnpos : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
      calc (n ! : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1, (1 - t) ^ n •
            iteratedFDeriv ℝ (n + 1) f (x + t • y) (fun _ => y)‖
          ≤ (n ! : ℝ)⁻¹ * (C * K ^ (n + 1) * (n + 1) ! * ‖y‖ ^ (n + 1) * |1 - 0|) :=
            mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hnpos.le)
        _ = C * ((n + 1 : ℕ) * q ^ (n + 1)) := by
            rw [hfac, hqdef, mul_pow]
            field_simp
            simp
    have hlim : Tendsto (fun n : ℕ => C * ((n + 1 : ℕ) * q ^ (n + 1))) atTop (𝓝 0) := by
      have h := (tendsto_self_mul_const_pow_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
      have h' := h.const_mul C
      rw [mul_zero] at h'
      refine h'.congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    have hlim' : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1),
        taylorSeries f x i (fun _ => y)) atTop (𝓝 (f (x + y))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
      rw [norm_sub_rev]
      exact hrem n
    exact (tendsto_add_atTop_iff_nat 1).mp hlim'

end DifferentialGeometry.Analysis.Elliptic.HarmonicMap
end
end AnalyticRegularityTaylor

set_option autoImplicit false

noncomputable section

open Set Filter Metric Finset
open scoped Topology Nat ContDiff

namespace DifferentialGeometry.Analysis.Elliptic.HarmonicMap

def forceSum (g wv : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1), (k.choose i : ℝ) *
    (∑ a ∈ range (i + 1), (i.choose a : ℝ) * g a * wv (i - a)) * wv (k - i)

theorem forceSum_mono {g g' wv wv' : ℕ → ℝ} (k : ℕ) (hg : ∀ a, 0 ≤ g a)
    (hwv : ∀ m, 0 ≤ wv m) (hgg : ∀ a ≤ k, g a ≤ g' a) (hwvwv : ∀ m ≤ k, wv m ≤ wv' m) :
    forceSum g wv k ≤ forceSum g' wv' k := by
  unfold forceSum
  refine sum_le_sum fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hin : 0 ≤ ∑ a ∈ range (i + 1), (i.choose a : ℝ) * g a * wv (i - a) :=
    sum_nonneg fun a _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hg a)) (hwv _)
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (hwvwv _ (Nat.sub_le _ _))
    (hwv _) (mul_nonneg (Nat.cast_nonneg _) ((hin.trans ?_)))
  · refine sum_le_sum fun a ha => ?_
    have hai : a ≤ i := Nat.lt_succ_iff.mp (mem_range.mp ha)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hgg a (hai.trans hik)) (Nat.cast_nonneg _))
      (hwvwv _ ((Nat.sub_le _ _).trans hik)) (hwv _)
      (mul_nonneg (Nat.cast_nonneg _) ((hg a).trans (hgg a (hai.trans hik))))
  · refine sum_le_sum fun a ha => ?_
    have hai : a ≤ i := Nat.lt_succ_iff.mp (mem_range.mp ha)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hgg a (hai.trans hik)) (Nat.cast_nonneg _))
      (hwvwv _ ((Nat.sub_le _ _).trans hik)) (hwv _)
      (mul_nonneg (Nat.cast_nonneg _) ((hg a).trans (hgg a (hai.trans hik))))

theorem forceSum_succ_eq (g wv : ℕ → ℝ) (n : ℕ) :
    forceSum g wv (n + 1) =
      (∑ i ∈ range n, ((n + 1).choose (i + 1) : ℝ) *
        (∑ a ∈ range (i + 2), ((i + 1).choose a : ℝ) * g a * wv (i + 1 - a)) * wv (n - i)) +
      (∑ a ∈ range (n + 1), ((n + 1).choose (a + 1) : ℝ) * g (a + 1) * wv (n - a)) * wv 0 +
      2 * (g 0 * wv 0 * wv (n + 1)) := by
  unfold forceSum
  rw [sum_range_succ, sum_range_succ', sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self,
    Nat.sub_zero, zero_add, range_one, sum_singleton, one_mul, Nat.succ_sub_succ_eq_sub]
  ring

theorem forceSum_le_of_top {g wv wb : ℕ → ℝ} {Y : ℝ} (n : ℕ) (hg : ∀ a, 0 ≤ g a)
    (hwv : ∀ m, 0 ≤ wv m) (hwb : ∀ m, 0 ≤ wb m) (hwvwb : ∀ m ≤ n, wv m ≤ wb m)
    (htop : wv (n + 1) ≤ Y) :
    forceSum g wv (n + 1) ≤ forceSum g wb (n + 1) + 2 * (g 0 * wb 0 * Y) := by
  rw [forceSum_succ_eq, forceSum_succ_eq]
  have h1 : (∑ i ∈ range n, ((n + 1).choose (i + 1) : ℝ) *
        (∑ a ∈ range (i + 2), ((i + 1).choose a : ℝ) * g a * wv (i + 1 - a)) * wv (n - i)) ≤
      ∑ i ∈ range n, ((n + 1).choose (i + 1) : ℝ) *
        (∑ a ∈ range (i + 2), ((i + 1).choose a : ℝ) * g a * wb (i + 1 - a)) * wb (n - i) := by
    refine sum_le_sum fun i hi => ?_
    have hin : i < n := mem_range.mp hi
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      (hwvwb _ (Nat.sub_le _ _)) (hwv _) (mul_nonneg (Nat.cast_nonneg _)
        (sum_nonneg fun a _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hg a)) (hwb _)))
    refine sum_le_sum fun a _ => ?_
    exact mul_le_mul_of_nonneg_left (hwvwb _ (by omega)) (mul_nonneg (Nat.cast_nonneg _) (hg a))
  have h2 : (∑ a ∈ range (n + 1), ((n + 1).choose (a + 1) : ℝ) * g (a + 1) * wv (n - a)) * wv 0 ≤
      (∑ a ∈ range (n + 1), ((n + 1).choose (a + 1) : ℝ) * g (a + 1) * wb (n - a)) * wb 0 := by
    refine mul_le_mul (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hwvwb _ (Nat.sub_le _ _))
      (mul_nonneg (Nat.cast_nonneg _) (hg _))) (hwvwb 0 (Nat.zero_le _)) (hwv 0)
      (sum_nonneg fun a _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hg _)) (hwb _))
  have h3 : g 0 * wv 0 * wv (n + 1) ≤ g 0 * wb 0 * Y :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hwvwb 0 (Nat.zero_le _)) (hg 0)) htop (hwv _)
      (mul_nonneg (hg 0) (hwb 0))
  have h4 : 0 ≤ g 0 * wb 0 * wb (n + 1) := mul_nonneg (mul_nonneg (hg 0) (hwb 0)) (hwb _)
  linarith

theorem forceSum_closed (A W h : ℝ) (k : ℕ) :
    forceSum (fun a => A * h ^ a * risingF (1 / 2) a)
      (fun m => W * h ^ m * risingF (1 / 2) m) k =
      A * W ^ 2 * h ^ k * risingF (3 / 2) k := by
  unfold forceSum
  have hinner : ∀ i, (∑ a ∈ range (i + 1), (i.choose a : ℝ) * (A * h ^ a * risingF (1 / 2) a) *
      (W * h ^ (i - a) * risingF (1 / 2) (i - a))) = A * W * h ^ i * risingF 1 i := by
    intro i
    have := risingF_add (1 / 2) (1 / 2) i
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at this
    rw [this, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have hai : a ≤ i := Nat.lt_succ_iff.mp (mem_range.mp ha)
    have hp : h ^ a * h ^ (i - a) = h ^ i := by rw [← pow_add, Nat.add_sub_cancel' hai]
    calc (i.choose a : ℝ) * (A * h ^ a * risingF (1 / 2) a) *
          (W * h ^ (i - a) * risingF (1 / 2) (i - a))
        = A * W * (h ^ a * h ^ (i - a)) *
          ((i.choose a : ℝ) * risingF (1 / 2) a * risingF (1 / 2) (i - a)) := by ring
      _ = _ := by rw [hp]
  simp_rw [hinner]
  have := risingF_add 1 (1 / 2) k
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at this
  rw [this, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hp : h ^ i * h ^ (k - i) = h ^ k := by rw [← pow_add, Nat.add_sub_cancel' hik]
  calc (k.choose i : ℝ) * (A * W * h ^ i * risingF 1 i) *
        (W * h ^ (k - i) * risingF (1 / 2) (k - i))
      = A * W ^ 2 * (h ^ i * h ^ (k - i)) *
        ((k.choose i : ℝ) * risingF 1 i * risingF (1 / 2) (k - i)) := by ring
    _ = _ := by rw [hp]

section Force

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def forceForm : (ℂ →L[ℝ] (F →L[ℝ] F)) →L[ℝ] (ℂ →L[ℝ] F) →L[ℝ] F :=
  -((ContinuousLinearMap.id ℝ (F →L[ℝ] F)).bilinearComp
      (ContinuousLinearMap.apply ℝ (F →L[ℝ] F) (1 : ℂ)) (ContinuousLinearMap.apply ℝ F (1 : ℂ)) +
    (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).bilinearComp
      (ContinuousLinearMap.apply ℝ (F →L[ℝ] F) Complex.I)
      (ContinuousLinearMap.apply ℝ F Complex.I))

theorem forceForm_apply (X : ℂ →L[ℝ] (F →L[ℝ] F)) (Y : ℂ →L[ℝ] F) :
    forceForm X Y = -(X 1 (Y 1) + X Complex.I (Y Complex.I)) := rfl

theorem norm_forceForm_le :
    ‖(forceForm : (ℂ →L[ℝ] (F →L[ℝ] F)) →L[ℝ] (ℂ →L[ℝ] F) →L[ℝ] F)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by norm_num) fun X Y => ?_
  rw [forceForm_apply, norm_neg]
  have hev : ∀ e : ℂ, ‖e‖ = 1 → ‖X e (Y e)‖ ≤ ‖X‖ * ‖Y‖ := by
    intro e he
    calc ‖X e (Y e)‖ ≤ ‖X e‖ * ‖Y e‖ := (X e).le_opNorm (Y e)
      _ ≤ (‖X‖ * ‖e‖) * (‖Y‖ * ‖e‖) :=
          mul_le_mul (X.le_opNorm e) (Y.le_opNorm e) (norm_nonneg _) (by positivity)
      _ = ‖X‖ * ‖Y‖ := by rw [he]; ring
  calc ‖X 1 (Y 1) + X Complex.I (Y Complex.I)‖ ≤ ‖X 1 (Y 1)‖ + ‖X Complex.I (Y Complex.I)‖ :=
        norm_add_le _ _
    _ ≤ ‖X‖ * ‖Y‖ + ‖X‖ * ‖Y‖ := add_le_add (hev 1 norm_one) (hev Complex.I Complex.norm_I)
    _ = 2 * ‖X‖ * ‖Y‖ := by ring

theorem norm_iteratedFDeriv_laplacian_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {V : Set F}
    {Γ : F → F →L[ℝ] F →L[ℝ] F} (hΓ : ContDiffOn ℝ ∞ Γ V) {v : ℂ → F} (hv : ContDiffOn ℝ ∞ v Ω)
    (hvV : MapsTo v Ω V)
    (heq : ∀ z ∈ Ω, Laplacian.laplacian v z = -(Γ (v z) (fderiv ℝ v z 1) (fderiv ℝ v z 1) +
      Γ (v z) (fderiv ℝ v z Complex.I) (fderiv ℝ v z Complex.I)))
    {z : ℂ} (hz : z ∈ Ω) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (Laplacian.laplacian v) z‖ ≤
      2 * forceSum (fun a => ‖iteratedFDeriv ℝ a (Γ ∘ v) z‖)
        (fun m => ‖iteratedFDeriv ℝ (m + 1) v z‖) k := by
  set B := ContinuousLinearMap.compL ℝ ℂ F (F →L[ℝ] F) with hB
  set S : ℂ → ℂ →L[ℝ] (F →L[ℝ] F) := fun w => B ((Γ ∘ v) w) (fderiv ℝ v w) with hSdef
  have hΓv : ContDiffOn ℝ ∞ (Γ ∘ v) Ω := hΓ.comp hv hvV
  have hDv : ContDiffOn ℝ ∞ (fderiv ℝ v) Ω := hv.fderiv_of_isOpen hΩ (by simp)
  have hS : ContDiffOn ℝ ∞ S Ω := (B.contDiff.comp_contDiffOn hΓv).clm_apply hDv
  have hfun : Laplacian.laplacian v =ᶠ[𝓝 z] fun w => forceForm (S w) (fderiv ℝ v w) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    rw [heq w hw, forceForm_apply]
    rfl
  have hk : ((k : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  rw [(hfun.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds, ← iteratedFDerivWithin_of_isOpen k hΩ hz]
  have hbil := forceForm.norm_iteratedFDerivWithin_le_of_bilinear hS hDv hΩ.uniqueDiffOn hz hk
  refine le_trans hbil ?_
  unfold forceSum
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hi' : ((i : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hSi : ‖iteratedFDerivWithin ℝ i S Ω z‖ ≤ ∑ a ∈ range (i + 1), (i.choose a : ℝ) *
      ‖iteratedFDeriv ℝ a (Γ ∘ v) z‖ * ‖iteratedFDeriv ℝ (i - a + 1) v z‖ := by
    refine (B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hΓv hDv hΩ.uniqueDiffOn hz hi'
      (ContinuousLinearMap.norm_compL_le ℝ ℂ F (F →L[ℝ] F))).trans_eq ?_
    refine sum_congr rfl fun a _ => ?_
    rw [iteratedFDerivWithin_of_isOpen a hΩ hz, iteratedFDerivWithin_of_isOpen (i - a) hΩ hz,
      norm_iteratedFDeriv_fderiv]
  have hDk : ‖iteratedFDerivWithin ℝ (k - i) (fderiv ℝ v) Ω z‖ =
      ‖iteratedFDeriv ℝ (k - i + 1) v z‖ := by
    rw [iteratedFDerivWithin_of_isOpen (k - i) hΩ hz, norm_iteratedFDeriv_fderiv]
  rw [hDk]
  have h2 := norm_forceForm_le (F := F)
  have hnn : 0 ≤ (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i S Ω z‖ *
      ‖iteratedFDeriv ℝ (k - i + 1) v z‖ := by positivity
  calc ‖(forceForm : (ℂ →L[ℝ] (F →L[ℝ] F)) →L[ℝ] (ℂ →L[ℝ] F) →L[ℝ] F)‖ *
        ((k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i S Ω z‖ *
          ‖iteratedFDeriv ℝ (k - i + 1) v z‖)
      ≤ 2 * ((k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i S Ω z‖ *
          ‖iteratedFDeriv ℝ (k - i + 1) v z‖) := mul_le_mul_of_nonneg_right h2 hnn
    _ ≤ 2 * ((k.choose i : ℝ) * (∑ a ∈ range (i + 1), (i.choose a : ℝ) *
          ‖iteratedFDeriv ℝ a (Γ ∘ v) z‖ * ‖iteratedFDeriv ℝ (i - a + 1) v z‖) *
          ‖iteratedFDeriv ℝ (k - i + 1) v z‖) := by gcongr

end Force

theorem window {x₀ y z : ℂ} {r₀ θ : ℝ} {k : ℕ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hy : y ∈ ball x₀ r₀) (hz : z ∈ ball y (θ * (r₀ - dist y x₀) / (k + 1))) :
    z ∈ ball x₀ r₀ ∧ ∀ j ≤ k + 1, (r₀ - dist y x₀) ^ j ≤ 2 * (r₀ - dist z x₀) ^ j := by
  set δ := r₀ - dist y x₀ with hδdef
  have hδ : 0 < δ := sub_pos.mpr (mem_ball.mp hy)
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  set t := θ / (k + 1) with htdef
  have ht0 : 0 ≤ t := by positivity
  have hkt : ((k + 1 : ℕ) : ℝ) * t = θ := by rw [htdef]; push_cast; field_simp
  have ht1 : t ≤ 1 / 2 := by
    have : t ≤ θ := by
      rw [htdef, div_le_iff₀ hk1]
      nlinarith
    linarith
  have hzy : dist z y < t * δ := by
    have := mem_ball.mp hz
    rw [htdef]
    calc dist z y < θ * δ / (k + 1) := this
      _ = θ / (k + 1) * δ := by ring
  have hdz : δ * (1 - t) < r₀ - dist z x₀ := by
    have := dist_triangle z y x₀
    rw [hδdef] at *
    nlinarith
  have hpos : 0 < δ * (1 - t) := mul_pos hδ (by linarith)
  refine ⟨mem_ball.mpr (by linarith), fun j hj => ?_⟩
  have hb : 1 - θ ≤ (1 - t) ^ (k + 1) := by
    have h := one_add_mul_le_pow (a := -t) (by linarith) (k + 1)
    rw [← sub_eq_add_neg] at h
    calc 1 - θ = 1 + ((k + 1 : ℕ) : ℝ) * -t := by rw [mul_neg, hkt]; ring
      _ ≤ (1 - t) ^ (k + 1) := by rw [sub_eq_add_neg]; exact h
  have hpj : (1 - t) ^ (k + 1) ≤ (1 - t) ^ j := pow_le_pow_of_le_one (by linarith) (by linarith) hj
  have hhalf : 1 / 2 ≤ (1 - t) ^ j := by linarith
  have hmono : (δ * (1 - t)) ^ j ≤ (r₀ - dist z x₀) ^ j := pow_le_pow_left₀ hpos.le hdz.le j
  rw [mul_pow] at hmono
  have hδj : 0 ≤ δ ^ j := by positivity
  nlinarith

theorem step_arith {C₀ θ r₀ A M₁ K δ R₁ Y E : ℝ} {n : ℕ} (hC₀ : 0 ≤ C₀) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hM₁ : 0 ≤ M₁) (hK : 0 < K) (hδ : 0 < δ) (hδr : δ ≤ r₀) (hR₁ : 0 ≤ R₁)
    (hY : 0 ≤ Y) (hθC : 64 * C₀ * θ * r₀ * A * M₁ ≤ 1) (hKθ : 32 * C₀ ≤ θ * K)
    (hE : E ≤ C₀ * ((2 * M₁ * K ^ n * R₁ / δ ^ n) / (θ * δ / (n + 2)) +
      θ * δ / (n + 2) * (8 * A * M₁ * (M₁ * K ^ (n + 1) * ((2 * (n + 1) + 1) *
        (R₁ * (1 / 2 + n))) + 2 * Y) / δ ^ (n + 1)))) :
    δ ^ (n + 1) * E ≤ M₁ * K ^ (n + 1) * (R₁ * (1 / 2 + n)) / 2 + Y / 2 := by
  set T := M₁ * K ^ (n + 1) * (R₁ * (1 / 2 + n)) with hT
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  have hT0 : 0 ≤ T := by positivity
  set t1 := C₀ * 2 * M₁ * K ^ n * R₁ * (n + 2) / θ with ht1
  set t2 := C₀ * θ * δ * (8 * A * M₁) *
    ((M₁ * K ^ (n + 1) * ((2 * (n + 1) + 1) * (R₁ * (1 / 2 + n))) + 2 * Y) / (n + 2)) with ht2
  have hsplit : δ ^ (n + 1) * (C₀ * ((2 * M₁ * K ^ n * R₁ / δ ^ n) / (θ * δ / (n + 2)) +
      θ * δ / (n + 2) * (8 * A * M₁ * (M₁ * K ^ (n + 1) * ((2 * (n + 1) + 1) *
        (R₁ * (1 / 2 + n))) + 2 * Y) / δ ^ (n + 1)))) = t1 + t2 := by
    rw [ht1, ht2]
    field_simp
    ring
  have hb1 : t1 ≤ T / 4 := by
    rw [ht1, div_le_iff₀ hθ]
    have hX : 0 ≤ M₁ * K ^ n * R₁ := by positivity
    have hn : (n : ℝ) + 2 ≤ 4 * (1 / 2 + n) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h1 : C₀ * 2 * M₁ * K ^ n * R₁ * (n + 2) = 2 * C₀ * ((n + 2) * (M₁ * K ^ n * R₁)) := by
      ring
    have h2 : T / 4 * θ = θ * K * ((1 / 2 + n) * (M₁ * K ^ n * R₁)) / 4 := by
      rw [hT]; ring
    rw [h1, h2]
    have h3 : (n + 2) * (M₁ * K ^ n * R₁) ≤ 4 * ((1 / 2 + n) * (M₁ * K ^ n * R₁)) := by
      nlinarith
    have h4 : 0 ≤ (1 / 2 + n) * (M₁ * K ^ n * R₁) := by positivity
    nlinarith
  have hb2 : t2 ≤ (T + Y) / 4 := by
    have hq : (M₁ * K ^ (n + 1) * ((2 * (n + 1) + 1) * (R₁ * (1 / 2 + n))) + 2 * Y) / (n + 2) ≤
        2 * T + 2 * Y := by
      rw [div_le_iff₀ hn2, hT]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hX : 0 ≤ M₁ * K ^ (n + 1) * (R₁ * (1 / 2 + n)) := by positivity
      nlinarith
    have hP : 0 ≤ C₀ * θ * δ * (8 * A * M₁) := by positivity
    calc t2 ≤ C₀ * θ * δ * (8 * A * M₁) * (2 * T + 2 * Y) := mul_le_mul_of_nonneg_left hq hP
      _ = 16 * (C₀ * θ * δ * A * M₁) * (T + Y) := by ring
      _ ≤ 16 * (C₀ * θ * r₀ * A * M₁) * (T + Y) := by gcongr
      _ ≤ (T + Y) / 4 := by nlinarith
  have hE' := mul_le_mul_of_nonneg_left hE (pow_nonneg hδ.le (n + 1))
  rw [hsplit] at hE'
  linarith

section Induction

universe u

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem depth_step {Ω : Set ℂ} (hΩ : IsOpen Ω) {V : Set F} (hV : IsOpen V)
    {Γ : F → F →L[ℝ] F →L[ℝ] F} (hΓ : ContDiffOn ℝ ∞ Γ V) {v : ℂ → F}
    (hv : ContDiffOn ℝ ∞ v Ω) (hvV : MapsTo v Ω V)
    (heq : ∀ z ∈ Ω, Laplacian.laplacian v z = -(Γ (v z) (fderiv ℝ v z 1) (fderiv ℝ v z 1) +
      Γ (v z) (fderiv ℝ v z Complex.I) (fderiv ℝ v z Complex.I)))
    {x₀ : ℂ} {r₀ : ℝ} (hball : ball x₀ r₀ ⊆ Ω)
    {M₁ A S θ K : ℝ} (hM₁ : 0 ≤ M₁) (hA : 0 ≤ A) (hS : 0 ≤ S) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hK : 0 < K) (hθC : 64 * gradConst ℂ * θ * r₀ * A * M₁ ≤ 1)
    (hKθ : 32 * gradConst ℂ ≤ θ * K) (hKS : 4 * M₁ * S * r₀ ≤ K)
    (hΓb : ∀ y ∈ ball x₀ r₀, ∀ m : ℕ, ‖iteratedFDeriv ℝ m Γ (v y)‖ ≤ A * (m ! : ℝ) * S ^ m)
    {n : ℕ} (IH : ∀ j ≤ n, ∀ y ∈ ball x₀ r₀, (r₀ - dist y x₀) ^ j *
      ‖iteratedFDeriv ℝ (j + 1) v y‖ ≤ M₁ * K ^ j * risingF (1 / 2) j)
    {Y : ℝ} (hY : 0 ≤ Y) (hYb : ∀ y ∈ ball x₀ r₀,
      (r₀ - dist y x₀) ^ (n + 1) * ‖iteratedFDeriv ℝ (n + 2) v y‖ ≤ Y)
    {y : ℂ} (hy : y ∈ ball x₀ r₀) :
    (r₀ - dist y x₀) ^ (n + 1) * ‖iteratedFDeriv ℝ (n + 2) v y‖ ≤
      M₁ * K ^ (n + 1) * risingF (1 / 2) (n + 1) / 2 + Y / 2 := by
  set δ := r₀ - dist y x₀ with hδdef
  have hδ : 0 < δ := sub_pos.mpr (mem_ball.mp hy)
  have hδr : δ ≤ r₀ := by rw [hδdef]; linarith [dist_nonneg (x := y) (y := x₀)]
  set ρ := θ * δ / (((n + 1 : ℕ) : ℝ) + 1) with hρdef
  have hρ : 0 < ρ := by positivity
  have hwin : ∀ z ∈ ball y ρ, z ∈ ball x₀ r₀ ∧
      ∀ j ≤ n + 1 + 1, δ ^ j ≤ 2 * (r₀ - dist z x₀) ^ j :=
    fun z hz => window (k := n + 1) hθ hθ2 hy hz
  set h := K / δ with hhdef
  have hh : 0 < h := div_pos hK hδ
  have ha : ∀ z ∈ ball y ρ, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ (j + 1) v z‖ ≤ 2 * M₁ * h ^ j * risingF (1 / 2) j := by
    intro z hz j hj
    obtain ⟨hzU, hpow⟩ := hwin z hz
    have h1 := IH j hj z hzU
    have h2 := hpow j (by omega)
    have hD := norm_nonneg (iteratedFDeriv ℝ (j + 1) v z)
    have h3 : ‖iteratedFDeriv ℝ (j + 1) v z‖ * δ ^ j ≤
        2 * (M₁ * K ^ j * risingF (1 / 2) j) := by
      nlinarith
    rw [hhdef, div_pow, show 2 * M₁ * (K ^ j / δ ^ j) * risingF (1 / 2) j =
      2 * (M₁ * K ^ j * risingF (1 / 2) j) / δ ^ j by ring, le_div_iff₀ (pow_pos hδ j)]
    exact h3
  have hb : ∀ z ∈ ball y ρ, ‖iteratedFDeriv ℝ (n + 2) v z‖ ≤ 2 * Y / δ ^ (n + 1) := by
    intro z hz
    obtain ⟨hzU, hpow⟩ := hwin z hz
    have h1 := hYb z hzU
    have h2 := hpow (n + 1) (by omega)
    have hD := norm_nonneg (iteratedFDeriv ℝ (n + 2) v z)
    rw [le_div_iff₀ (pow_pos hδ _)]
    nlinarith
  have hlamS : 4 * M₁ / h * S ≤ 1 := by
    rw [hhdef, div_div_eq_mul_div, div_mul_eq_mul_div, div_le_one hK]
    nlinarith
  have hc : ∀ z ∈ ball y ρ, ∀ a ≤ n + 1,
      ‖iteratedFDeriv ℝ a (Γ ∘ v) z‖ ≤ A * h ^ a * risingF (1 / 2) a := by
    intro z hz a ha'
    obtain ⟨hzU, -⟩ := hwin z hz
    refine norm_iteratedFDeriv_comp_le_risingF (hΓ.of_le (by exact_mod_cast le_top))
      (hv.of_le (by exact_mod_cast le_top)) hV hΩ hvV (hball hzU) hA hS hh.le hlamS
      (fun m _ => hΓb z hzU m) ?_
    intro j hj1 hja
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := ha z hz i (by omega)
    calc ‖iteratedFDeriv ℝ (i + 1) v z‖ ≤ 2 * M₁ * h ^ i * risingF (1 / 2) i := this
      _ = 4 * M₁ / h * h ^ (i + 1) * risingF (1 / 2) (i + 1 - 1) / 2 := by
          rw [Nat.add_sub_cancel, pow_succ]
          field_simp
          ring
  have hd : ∀ z ∈ ball y ρ, ‖iteratedFDeriv ℝ (n + 1) (Laplacian.laplacian v) z‖ ≤
      8 * A * M₁ * (M₁ * K ^ (n + 1) * risingF (3 / 2) (n + 1) + 2 * Y) / δ ^ (n + 1) := by
    intro z hz
    obtain ⟨hzU, -⟩ := hwin z hz
    have hF := norm_iteratedFDeriv_laplacian_le hΩ hΓ hv hvV heq (hball hzU) (n + 1)
    have hg0 : ∀ a, 0 ≤ A * h ^ a * risingF (1 / 2) a :=
      fun a => mul_nonneg (mul_nonneg hA (pow_nonneg hh.le a)) (risingF_nonneg (by norm_num) a)
    have hw0 : ∀ m, 0 ≤ 2 * M₁ * h ^ m * risingF (1 / 2) m :=
      fun m => mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hh.le m))
        (risingF_nonneg (by norm_num) m)
    have h1 := forceSum_mono (g' := fun a => A * h ^ a * risingF (1 / 2) a)
      (wv' := fun m => ‖iteratedFDeriv ℝ (m + 1) v z‖) (n + 1) (fun a => norm_nonneg _)
      (fun m => norm_nonneg _) (fun a ha' => hc z hz a ha') (fun m _ => le_rfl)
    have h2 := forceSum_le_of_top (g := fun a => A * h ^ a * risingF (1 / 2) a)
      (wv := fun m => ‖iteratedFDeriv ℝ (m + 1) v z‖)
      (wb := fun m => 2 * M₁ * h ^ m * risingF (1 / 2) m) (Y := 2 * Y / δ ^ (n + 1)) n hg0
      (fun m => norm_nonneg _) hw0 (fun m hm => ha z hz m hm) (hb z hz)
    rw [forceSum_closed] at h2
    have hfin : 2 * (A * (2 * M₁) ^ 2 * h ^ (n + 1) * risingF (3 / 2) (n + 1) +
        2 * (A * h ^ 0 * risingF (1 / 2) 0 * (2 * M₁ * h ^ 0 * risingF (1 / 2) 0) *
          (2 * Y / δ ^ (n + 1)))) =
        8 * A * M₁ * (M₁ * K ^ (n + 1) * risingF (3 / 2) (n + 1) + 2 * Y) / δ ^ (n + 1) := by
      rw [hhdef, div_pow]
      simp only [pow_zero, risingF_zero, mul_one]
      field_simp
      ring
    calc ‖iteratedFDeriv ℝ (n + 1) (Laplacian.laplacian v) z‖ ≤ 2 * forceSum
          (fun a => ‖iteratedFDeriv ℝ a (Γ ∘ v) z‖)
          (fun m => ‖iteratedFDeriv ℝ (m + 1) v z‖) (n + 1) := hF
      _ ≤ 2 * (A * (2 * M₁) ^ 2 * h ^ (n + 1) * risingF (3 / 2) (n + 1) +
          2 * (A * h ^ 0 * risingF (1 / 2) 0 * (2 * M₁ * h ^ 0 * risingF (1 / 2) 0) *
            (2 * Y / δ ^ (n + 1)))) := by linarith
      _ = _ := hfin
  have hfC : ContDiffOn ℝ 2 (iteratedFDeriv ℝ (n + 1) v) (ball y ρ) := by
    intro z hz
    obtain ⟨hzU, -⟩ := hwin z hz
    exact ((hv.contDiffAt (hΩ.mem_nhds (hball hzU))).iteratedFDeriv_right (m := 2) (i := n + 1)
      (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.natCast_le_infty _)).contDiffWithinAt
  have hfM : ∀ z ∈ ball y ρ, ‖iteratedFDeriv ℝ (n + 1) v z‖ ≤
      2 * M₁ * K ^ n * risingF (1 / 2) n / δ ^ n := by
    intro z hz
    have := ha z hz n le_rfl
    rw [hhdef, div_pow] at this
    calc ‖iteratedFDeriv ℝ (n + 1) v z‖ ≤ 2 * M₁ * (K ^ n / δ ^ n) * risingF (1 / 2) n := this
      _ = _ := by ring
  have hfB : ∀ z ∈ ball y ρ, ‖Laplacian.laplacian (iteratedFDeriv ℝ (n + 1) v) z‖ ≤
      8 * A * M₁ * (M₁ * K ^ (n + 1) * risingF (3 / 2) (n + 1) + 2 * Y) / δ ^ (n + 1) := by
    intro z hz
    obtain ⟨hzU, -⟩ := hwin z hz
    have hcd : ContDiffAt ℝ ((n + 1 : ℕ) + 2) v z :=
      (hv.contDiffAt (hΩ.mem_nhds (hball hzU))).of_le (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.natCast_le_infty _)
    rw [hcd.laplacian_iteratedFDeriv]
    exact hd z hz
  have hgrad := norm_fderiv_le_gradConst hρ hfC hfM hfB
  rw [norm_fderiv_iteratedFDeriv] at hgrad
  have hR₁ := risingF_nonneg (s := 1 / 2) (by norm_num) n
  have hrf : risingF (1 / 2) (n + 1) = risingF (1 / 2) n * (1 / 2 + n) :=
    risingF_succ _ _
  have hrf3 : risingF (3 / 2) (n + 1) =
      (2 * ((n : ℝ) + 1) + 1) * (risingF (1 / 2) n * (1 / 2 + n)) := by
    rw [risingF_three_halves, hrf]
    push_cast
    ring
  have hρ' : ρ = θ * δ / ((n : ℝ) + 2) := by
    rw [hρdef]
    push_cast
    ring
  rw [hρ', hrf3] at hgrad
  have hC₀ : 0 ≤ gradConst ℂ := le_trans zero_le_one one_le_gradConst
  have := step_arith (n := n) (Y := Y) (E := ‖iteratedFDeriv ℝ (n + 2) v y‖) hC₀ hθ hA hM₁ hK
    hδ hδr hR₁ hY hθC hKθ hgrad
  rw [hrf]
  linarith

theorem depth_bound {Ω : Set ℂ} (hΩ : IsOpen Ω) {V : Set F} (hV : IsOpen V)
    {Γ : F → F →L[ℝ] F →L[ℝ] F} (hΓ : ContDiffOn ℝ ∞ Γ V) {v : ℂ → F}
    (hv : ContDiffOn ℝ ∞ v Ω) (hvV : MapsTo v Ω V)
    (heq : ∀ z ∈ Ω, Laplacian.laplacian v z = -(Γ (v z) (fderiv ℝ v z 1) (fderiv ℝ v z 1) +
      Γ (v z) (fderiv ℝ v z Complex.I) (fderiv ℝ v z Complex.I)))
    {x₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball x₀ r₀ ⊆ Ω)
    {M₁ A S θ K : ℝ} (hM₁ : 0 ≤ M₁) (hA : 0 ≤ A) (hS : 0 ≤ S) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hK : 0 < K) (hθC : 64 * gradConst ℂ * θ * r₀ * A * M₁ ≤ 1)
    (hKθ : 32 * gradConst ℂ ≤ θ * K) (hKS : 4 * M₁ * S * r₀ ≤ K)
    (hΓb : ∀ y ∈ ball x₀ r₀, ∀ m : ℕ, ‖iteratedFDeriv ℝ m Γ (v y)‖ ≤ A * (m ! : ℝ) * S ^ m)
    (hDv : ∀ y ∈ ball x₀ r₀, ‖iteratedFDeriv ℝ 1 v y‖ ≤ M₁)
    (hbdd : ∀ k : ℕ, ∃ B : ℝ, ∀ y ∈ ball x₀ r₀, ‖iteratedFDeriv ℝ k v y‖ ≤ B) (k : ℕ) :
    ∀ y ∈ ball x₀ r₀, (r₀ - dist y x₀) ^ k * ‖iteratedFDeriv ℝ (k + 1) v y‖ ≤
      M₁ * K ^ k * risingF (1 / 2) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | n
  · intro y hy
    simpa using hDv y hy
  have hIH : ∀ j ≤ n, ∀ y ∈ ball x₀ r₀, (r₀ - dist y x₀) ^ j *
      ‖iteratedFDeriv ℝ (j + 1) v y‖ ≤ M₁ * K ^ j * risingF (1 / 2) j :=
    fun j hj => ih j (by omega)
  set T := M₁ * K ^ (n + 1) * risingF (1 / 2) (n + 1) with hT
  have hT0 : 0 ≤ T := by
    have := risingF_nonneg (s := 1 / 2) (by norm_num) (n + 1)
    positivity
  obtain ⟨B₀, hB₀⟩ := hbdd (n + 2)
  set Y₀ := r₀ ^ (n + 1) * max B₀ 0 with hY₀def
  have hY₀0 : 0 ≤ Y₀ := by positivity
  have hY₀ : ∀ y ∈ ball x₀ r₀,
      (r₀ - dist y x₀) ^ (n + 1) * ‖iteratedFDeriv ℝ (n + 2) v y‖ ≤ Y₀ := by
    intro y hy
    have hδ : 0 < r₀ - dist y x₀ := sub_pos.mpr (mem_ball.mp hy)
    have hδr : r₀ - dist y x₀ ≤ r₀ := by linarith [dist_nonneg (x := y) (y := x₀)]
    exact mul_le_mul (pow_le_pow_left₀ hδ.le hδr _) ((hB₀ y hy).trans (le_max_left _ _))
      (norm_nonneg _) (pow_nonneg hr₀.le _)
  have hiter : ∀ m : ℕ, ∀ y ∈ ball x₀ r₀, (r₀ - dist y x₀) ^ (n + 1) *
      ‖iteratedFDeriv ℝ (n + 2) v y‖ ≤ T + Y₀ * (1 / 2) ^ m := by
    intro m
    induction m with
    | zero =>
        intro y hy
        have := hY₀ y hy
        simp only [pow_zero, mul_one]
        linarith
    | succ m ihm =>
        intro y hy
        have hYm : 0 ≤ T + Y₀ * (1 / 2) ^ m := by positivity
        have := depth_step hΩ hV hΓ hv hvV heq hball hM₁ hA hS hθ hθ2 hK hθC hKθ hKS hΓb
          hIH hYm ihm hy
        calc (r₀ - dist y x₀) ^ (n + 1) * ‖iteratedFDeriv ℝ (n + 2) v y‖
            ≤ T / 2 + (T + Y₀ * (1 / 2) ^ m) / 2 := this
          _ = T + Y₀ * (1 / 2) ^ (m + 1) := by ring
  intro y hy
  have hlim : Tendsto (fun m : ℕ => T + Y₀ * (1 / 2 : ℝ) ^ m) atTop (𝓝 (T + Y₀ * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim fun m => hiter m y hy

theorem exists_bound_iteratedFDeriv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {v : ℂ → E'} (hv : ContDiffOn ℝ ∞ v Ω) {Kc : Set ℂ}
    (hKc : IsCompact Kc) (hsub : Kc ⊆ Ω) (k : ℕ) :
    ∃ B : ℝ, ∀ y ∈ Kc, ‖iteratedFDeriv ℝ k v y‖ ≤ B := by
  have hcont : ContinuousOn (iteratedFDeriv ℝ k v) Kc := fun y hy =>
    ((hv.contDiffAt (hΩ.mem_nhds (hsub hy))).iteratedFDeriv_right (m := 0) (i := k)
      (by rw [zero_add]; exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.natCast_le_infty k)).continuousAt.continuousWithinAt
  exact hKc.exists_bound_of_continuousOn hcont

theorem analyticOnNhd_of_laplacian_eq {Ω : Set ℂ} (hΩ : IsOpen Ω) {V : Set F}
    (hV : IsOpen V) {Γ : F → F →L[ℝ] F →L[ℝ] F} (hΓ : AnalyticOnNhd ℝ Γ V) {v : ℂ → F}
    (hv : ContDiffOn ℝ ∞ v Ω) (hvV : MapsTo v Ω V)
    (heq : ∀ z ∈ Ω, Laplacian.laplacian v z = -(Γ (v z) (fderiv ℝ v z 1) (fderiv ℝ v z 1) +
      Γ (v z) (fderiv ℝ v z Complex.I) (fderiv ℝ v z Complex.I))) :
    AnalyticOnNhd ℝ v Ω := by
  intro x₀ hx₀
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  set r₀ := ε / 2 with hr₀def
  have hr₀ : 0 < r₀ := by positivity
  have hcl : closedBall x₀ r₀ ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hεΩ
  have hballΩ : ball x₀ r₀ ⊆ Ω := ball_subset_closedBall.trans hcl
  clear_value r₀
  have hΓs : ContDiffOn ℝ ∞ Γ V := hΓ.contDiffOn hV.uniqueDiffOn
  have hKv : IsCompact (v '' closedBall x₀ r₀) :=
    (isCompact_closedBall x₀ r₀).image_of_continuousOn (hv.continuousOn.mono hcl)
  obtain ⟨A, S, hA, hS, hAS⟩ := exists_cauchy_bound hKv (fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hy
    exact hΓ _ (hvV (hcl hz)))
  have hbddK := fun k => exists_bound_iteratedFDeriv hΩ hv (isCompact_closedBall x₀ r₀) hcl k
  obtain ⟨B₁, hB₁⟩ := hbddK 1
  set M₁ := max B₁ 0 with hM₁def
  have hM₁ : 0 ≤ M₁ := le_max_right _ _
  set C₀ := gradConst ℂ with hC₀def
  have hC₀ : 1 ≤ C₀ := one_le_gradConst
  set X := 64 * C₀ * r₀ * A * M₁ with hXdef
  have hX : 0 ≤ X := by positivity
  set θ := (X + 2)⁻¹ with hθdef
  have hθ : 0 < θ := by positivity
  have hθ2 : θ ≤ 1 / 2 := by
    rw [hθdef]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hθC : 64 * C₀ * θ * r₀ * A * M₁ ≤ 1 := by
    have : 64 * C₀ * θ * r₀ * A * M₁ = X / (X + 2) := by rw [hXdef, hθdef]; ring
    rw [this, div_le_one (by positivity)]
    linarith
  set K := 32 * C₀ / θ + 4 * M₁ * S * r₀ + 1 with hKdef
  have hK : 0 < K := by positivity
  have hKθ : 32 * C₀ ≤ θ * K := by
    have h1 : θ * (32 * C₀ / θ) = 32 * C₀ := by field_simp
    have h2 : 0 ≤ θ * (4 * M₁ * S * r₀ + 1) := by positivity
    calc 32 * C₀ = θ * (32 * C₀ / θ) := h1.symm
      _ ≤ θ * (32 * C₀ / θ) + θ * (4 * M₁ * S * r₀ + 1) := by linarith
      _ = θ * K := by rw [hKdef]; ring
  have hKS : 4 * M₁ * S * r₀ ≤ K := by
    have : 0 ≤ 32 * C₀ / θ := by positivity
    rw [hKdef]
    linarith
  have hdepth := depth_bound hΩ hV hΓs hv hvV heq hr₀ hballΩ hM₁ hA hS hθ hθ2 hK hθC hKθ hKS
    (fun y hy m => hAS (v y) ⟨y, ball_subset_closedBall hy, rfl⟩ m)
    (fun y hy => (hB₁ y (ball_subset_closedBall hy)).trans (le_max_left _ _))
    (fun k => by
      obtain ⟨B, hB⟩ := hbddK k
      exact ⟨B, fun y hy => hB y (ball_subset_closedBall hy)⟩)
  obtain ⟨B₀, hB₀⟩ := hbddK 0
  set L := max (2 * K / r₀) 1 with hLdef
  have hL1 : 1 ≤ L := le_max_right _ _
  set C := max B₀ 0 + M₁ with hCdef
  have hsmall : ball x₀ (r₀ / 2) ⊆ ball x₀ r₀ := ball_subset_ball (by linarith)
  refine analyticAt_of_norm_iteratedFDeriv_le (r := r₀ / 2) (C := C) (K := L) (by positivity)
    (lt_of_lt_of_le one_pos hL1) (hv.mono (hsmall.trans hballΩ)) ?_
  intro m y hy
  have hyr : y ∈ ball x₀ r₀ := hsmall hy
  have hδ : r₀ / 2 ≤ r₀ - dist y x₀ := by
    have := mem_ball.mp hy
    linarith
  rcases m with _ | k
  · have h0 := hB₀ y (ball_subset_closedBall hyr)
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    calc ‖iteratedFDeriv ℝ 0 v y‖ ≤ B₀ := h0
      _ ≤ max B₀ 0 := le_max_left _ _
      _ ≤ C := by rw [hCdef]; linarith
  · have h := hdepth k y hyr
    have hrf := risingF_half_le_factorial k
    have hr2 : 0 < r₀ / 2 := by positivity
    have h1 : (r₀ / 2) ^ k * ‖iteratedFDeriv ℝ (k + 1) v y‖ ≤ M₁ * K ^ k * (k ! : ℝ) := by
      calc (r₀ / 2) ^ k * ‖iteratedFDeriv ℝ (k + 1) v y‖
          ≤ (r₀ - dist y x₀) ^ k * ‖iteratedFDeriv ℝ (k + 1) v y‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr2.le hδ k) (norm_nonneg _)
        _ ≤ M₁ * K ^ k * risingF (1 / 2) k := h
        _ ≤ M₁ * K ^ k * (k ! : ℝ) := by gcongr
    have h2 : ‖iteratedFDeriv ℝ (k + 1) v y‖ ≤ M₁ * (2 * K / r₀) ^ k * (k ! : ℝ) := by
      have hkey : (2 * K / r₀) ^ k * (r₀ / 2) ^ k = K ^ k := by
        rw [← mul_pow]
        congr 1
        field_simp
      have h3 : (r₀ / 2) ^ k * ‖iteratedFDeriv ℝ (k + 1) v y‖ ≤
          (r₀ / 2) ^ k * (M₁ * (2 * K / r₀) ^ k * (k ! : ℝ)) := by
        calc (r₀ / 2) ^ k * ‖iteratedFDeriv ℝ (k + 1) v y‖ ≤ M₁ * K ^ k * (k ! : ℝ) := h1
          _ = (r₀ / 2) ^ k * (M₁ * (2 * K / r₀) ^ k * (k ! : ℝ)) := by rw [← hkey]; ring
      exact le_of_mul_le_mul_left h3 (pow_pos hr2 k)
    have hL0 : 0 ≤ 2 * K / r₀ := by positivity
    calc ‖iteratedFDeriv ℝ (k + 1) v y‖ ≤ M₁ * (2 * K / r₀) ^ k * (k ! : ℝ) := h2
      _ ≤ C * L ^ (k + 1) * ((k + 1)! : ℝ) := by
        have hpow : (2 * K / r₀) ^ k ≤ L ^ (k + 1) :=
          (pow_le_pow_left₀ hL0 (le_max_left _ _) k).trans
            (pow_le_pow_right₀ hL1 (Nat.le_succ k))
        have hfac : (k ! : ℝ) ≤ ((k + 1)! : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ k)
        have hMC : M₁ ≤ C := by rw [hCdef]; linarith [le_max_right B₀ 0]
        gcongr

end Induction

end DifferentialGeometry.Analysis.Elliptic.HarmonicMap
