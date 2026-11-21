module

public import DifferentialGeometry.Analysis.Calculus.SeedArithmetic

@[expose] public section

section

set_option autoImplicit false

open scoped NNReal

namespace DifferentialGeometry.Analysis.Calculus

theorem exists_seed_window_constants
    {H M Δ γ : ℝ} (hH : 4 ≤ H) (hM : 0 < M)
    (Ctime Cgrad : ℝ≥0) (hΔ : 0 < Δ) (hγ : 0 < γ) :
    ∃ k lam delta : ℝ, 0 < k ∧ 0 < lam ∧ 0 < delta ∧
      2 * Real.sqrt 3 * (4 * M + max (8 * M) (2 * Real.exp 4)) ≤ k ∧
      H⁻¹ ≤ k ∧ lam ≤ Real.sqrt H / 50 ∧ 2 * lam < γ * Real.sqrt H ∧
      (Cgrad : ℝ) * lam * Real.sqrt (2 * M) ≤ 1 / 4 ∧ k * lam ^ 2 ≤ 1 ∧
      delta ≤ H / 4 ∧ (Ctime : ℝ) * M * delta ≤ 1 / 2 ∧
      8 * delta / lam < Δ * Real.sqrt H := by
  have hH0 : 0 < H := by linarith
  have hsH : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH0
  have hsM : 0 ≤ Real.sqrt (2 * M) := Real.sqrt_nonneg _
  have hCg : 0 ≤ (Cgrad : ℝ) := Cgrad.coe_nonneg
  have hCt : 0 ≤ (Ctime : ℝ) := Ctime.coe_nonneg
  let J := 2 * Real.sqrt 3 * (4 * M + max (8 * M) (2 * Real.exp 4))
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = max 1 (max J H⁻¹) := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by rw [hkdef]; exact le_max_left _ _
  have hk : 0 < k := zero_lt_one.trans_le hk1
  have hJ : J ≤ k := by
    rw [hkdef]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hHi : H⁻¹ ≤ k := by
    rw [hkdef]
    exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ,
      lam = min (Real.sqrt H / 100) (min (γ * Real.sqrt H / 4)
        (min (1 / (4 * ((Cgrad : ℝ) + 1) * (Real.sqrt (2 * M) + 1)))
          (1 / (k + 1)))) := ⟨_, rfl⟩
  have hlam : 0 < lam := by rw [hlamdef]; positivity
  have hlamH : lam ≤ Real.sqrt H / 100 := by
    rw [hlamdef]
    exact min_le_left _ _
  have hlamRest : lam ≤ min (γ * Real.sqrt H / 4)
      (min (1 / (4 * ((Cgrad : ℝ) + 1) * (Real.sqrt (2 * M) + 1)))
        (1 / (k + 1))) := by
    rw [hlamdef]
    exact min_le_right _ _
  have hlamγ : lam ≤ γ * Real.sqrt H / 4 := hlamRest.trans (min_le_left _ _)
  have hlamSmall : lam ≤
      min (1 / (4 * ((Cgrad : ℝ) + 1) * (Real.sqrt (2 * M) + 1)))
        (1 / (k + 1)) := hlamRest.trans (min_le_right _ _)
  have hlamGrad := hlamSmall.trans (min_le_left _ _)
  have hlamK := hlamSmall.trans (min_le_right _ _)
  obtain ⟨delta, hdeltaDef⟩ : ∃ delta : ℝ,
      delta = min (H / 4) (min (1 / (2 * ((Ctime : ℝ) + 1) * (M + 1)))
        (lam * Δ * Real.sqrt H / 16)) := ⟨_, rfl⟩
  have hdelta : 0 < delta := by rw [hdeltaDef]; positivity
  have hdeltaH : delta ≤ H / 4 := by
    rw [hdeltaDef]
    exact min_le_left _ _
  have hdeltaRest : delta ≤ min (1 / (2 * ((Ctime : ℝ) + 1) * (M + 1)))
      (lam * Δ * Real.sqrt H / 16) := by
    rw [hdeltaDef]
    exact min_le_right _ _
  have hdeltaTime := hdeltaRest.trans (min_le_left _ _)
  have hdeltaDrift := hdeltaRest.trans (min_le_right _ _)
  refine ⟨k, lam, delta, hk, hlam, hdelta, hJ, hHi, ?_, ?_, ?_, ?_, hdeltaH, ?_, ?_⟩
  · nlinarith only [hlamH, hsH]
  · have hpos : 0 < γ * Real.sqrt H := mul_pos hγ hsH
    nlinarith only [hlamγ, hpos]
  · have hden : 0 < 4 * ((Cgrad : ℝ) + 1) * (Real.sqrt (2 * M) + 1) := by
      positivity
    have hbound := (le_div_iff₀ hden).mp hlamGrad
    have hprod : (Cgrad : ℝ) * Real.sqrt (2 * M) ≤
        ((Cgrad : ℝ) + 1) * (Real.sqrt (2 * M) + 1) := by
      nlinarith only [hCg, hsM]
    have hprodLam := mul_le_mul_of_nonneg_left hprod hlam.le
    nlinarith only [hbound, hprodLam]
  · have hbound := (le_div_iff₀ (by positivity : 0 < k + 1)).mp hlamK
    have hkLam : k * lam ≤ 1 := by nlinarith only [hbound, hlam.le]
    have hnonneg : 0 ≤ k * lam := mul_nonneg hk.le hlam.le
    have hlamOne : lam ≤ 1 := by nlinarith only [hbound, hnonneg]
    calc
      k * lam ^ 2 = (k * lam) * lam := by ring
      _ ≤ 1 * lam := mul_le_mul_of_nonneg_right hkLam hlam.le
      _ ≤ 1 := by simpa only [one_mul] using hlamOne
  · have hden : 0 < 2 * ((Ctime : ℝ) + 1) * (M + 1) := by positivity
    have hbound := (le_div_iff₀ hden).mp hdeltaTime
    have hprod : (Ctime : ℝ) * M ≤ ((Ctime : ℝ) + 1) * (M + 1) := by
      nlinarith only [hCt, hM.le]
    have hprodDelta := mul_le_mul_of_nonneg_right hprod hdelta.le
    nlinarith only [hbound, hprodDelta]
  · apply (div_lt_iff₀ hlam).mpr
    have hpos : 0 < lam * Δ * Real.sqrt H := mul_pos (mul_pos hlam hΔ) hsH
    nlinarith only [hdeltaDrift, hpos]

end DifferentialGeometry.Analysis.Calculus

end

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

open scoped NNReal

namespace DifferentialGeometry.Analysis.Calculus

theorem seed_window_scale_of_constants
    {H M Δ γ k lam delta : ℝ} (hH : 4 ≤ H) (hM : 0 < M)
    (Ctime Cgrad : ℝ≥0) (hlam : 0 < lam) (hdelta : 0 < delta)
    (hJ : 2 * Real.sqrt 3 * (4 * M + max (8 * M) (2 * Real.exp 4)) ≤ k)
    (hHi : H⁻¹ ≤ k) (hlamH : lam ≤ Real.sqrt H / 50)
    (hlamγ : 2 * lam < γ * Real.sqrt H)
    (hgrad : (Cgrad : ℝ) * lam * Real.sqrt (2 * M) ≤ 1 / 4)
    (hkLam : k * lam ^ 2 ≤ 1) (hdeltaH : delta ≤ H / 4)
    (htimeDim : (Ctime : ℝ) * M * delta ≤ 1 / 2)
    (hdrift : 8 * delta / lam < Δ * Real.sqrt H)
    (r t : ℝ) (hr : 0 < r) (htime : 2 * r ^ 2 < t) :
    let Q := H * (r ^ 2)⁻¹
    let ell := lam / Real.sqrt Q
    let K := k * Q
    let tau := delta / Q
    let a := t - tau
    0 < ell ∧ 0 < tau ∧ tau ≤ r ^ 2 / 4 ∧ 1 ≤ Q * a ∧
      ell ≤ r / 50 ∧ 2 * ell < γ * r ∧
      (Cgrad : ℝ) * ell * Real.sqrt (2 * (M * Q)) ≤ 1 / 4 ∧
      K * ell ^ 2 ≤ 1 ∧ (r ^ 2)⁻¹ ≤ K ∧
      (2 * Real.sqrt 3 * (4 * M + max (8 * M) (2 * Real.exp 4))) * Q ≤ K ∧
      (Ctime : ℝ) * (M * Q) * tau ≤ 1 / 2 ∧ 8 * tau / ell < Δ * r := by
  intro Q ell K tau a
  have hH0 : 0 < H := by linarith
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hell : 0 < ell := div_pos hlam hsQ
  have htau : 0 < tau := div_pos hdelta hQ
  have hrootSq : (Real.sqrt Q) ^ 2 = Q := Real.sq_sqrt hQ.le
  have hroot : Real.sqrt Q = Real.sqrt H / r := sqrt_seed_scale hH0 hr
  have hrRoot : r * Real.sqrt Q = Real.sqrt H := by
    rw [hroot, mul_comm]
    exact div_mul_cancel₀ _ hr.ne'
  have hellRoot : ell * Real.sqrt Q = lam := div_mul_cancel₀ _ hsQ.ne'
  have htauQ : tau * Q = delta := div_mul_cancel₀ _ hQ.ne'
  have hr2Q : r ^ 2 * Q = H := by
    calc
      r ^ 2 * Q = H * (r ^ 2 * (r ^ 2)⁻¹) := by dsimp only [Q]; ring
      _ = H := by rw [mul_inv_cancel₀ (pow_pos hr 2).ne', mul_one]
  refine ⟨hell, htau, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (mul_le_mul_iff_of_pos_right hQ).mp
    calc
      tau * Q = delta := htauQ
      _ ≤ H / 4 := hdeltaH
      _ = (r ^ 2 / 4) * Q := by rw [← hr2Q]; ring
  · have htQ : 2 * H < t * Q := by
      have hh := mul_lt_mul_of_pos_right htime hQ
      nlinarith only [hh, hr2Q]
    have hQa : Q * a = t * Q - delta := by
      calc
        Q * a = t * Q - tau * Q := by dsimp only [a]; ring
        _ = t * Q - delta := by rw [htauQ]
    nlinarith only [hQa, htQ, hdeltaH, hH]
  · apply (mul_le_mul_iff_of_pos_right hsQ).mp
    calc
      ell * Real.sqrt Q = lam := hellRoot
      _ ≤ Real.sqrt H / 50 := hlamH
      _ = (r / 50) * Real.sqrt Q := by rw [← hrRoot]; ring
  · apply (mul_lt_mul_iff_of_pos_right hsQ).mp
    calc
      (2 * ell) * Real.sqrt Q = 2 * lam := by rw [mul_assoc, hellRoot]
      _ < γ * Real.sqrt H := hlamγ
      _ = (γ * r) * Real.sqrt Q := by rw [mul_assoc, hrRoot]
  · have hrootMQ : Real.sqrt (2 * (M * Q)) =
        Real.sqrt (2 * M) * Real.sqrt Q := by
      rw [show 2 * (M * Q) = (2 * M) * Q by ring,
        Real.sqrt_mul (by positivity : 0 ≤ 2 * M)]
    calc
      (Cgrad : ℝ) * ell * Real.sqrt (2 * (M * Q)) =
          (Cgrad : ℝ) * (ell * Real.sqrt Q) * Real.sqrt (2 * M) := by
        rw [hrootMQ]
        ring
      _ = (Cgrad : ℝ) * lam * Real.sqrt (2 * M) := by rw [hellRoot]
      _ ≤ 1 / 4 := hgrad
  · calc
      K * ell ^ 2 = (k * Q) * (lam ^ 2 / Q) := by
        dsimp only [K, ell]
        rw [div_pow, hrootSq]
      _ = k * ((lam ^ 2 / Q) * Q) := by ring
      _ = k * lam ^ 2 := by rw [div_mul_cancel₀ _ hQ.ne']
      _ ≤ 1 := hkLam
  · have hInvQ : H⁻¹ * Q = (r ^ 2)⁻¹ := by
      dsimp only [Q]
      rw [← mul_assoc, inv_mul_cancel₀ hH0.ne', one_mul]
    calc
      (r ^ 2)⁻¹ = H⁻¹ * Q := hInvQ.symm
      _ ≤ k * Q := mul_le_mul_of_nonneg_right hHi hQ.le
      _ = K := rfl
  · exact mul_le_mul_of_nonneg_right hJ hQ.le
  · calc
      (Ctime : ℝ) * (M * Q) * tau = (Ctime : ℝ) * M * (tau * Q) := by ring
      _ = (Ctime : ℝ) * M * delta := by rw [htauQ]
      _ ≤ 1 / 2 := htimeDim
  · apply (div_lt_iff₀ hell).mpr
    apply (mul_lt_mul_iff_of_pos_right hQ).mp
    calc
      (8 * tau) * Q = 8 * delta := by rw [mul_assoc, htauQ]
      _ < (Δ * Real.sqrt H) * lam := (div_lt_iff₀ hlam).mp hdrift
      _ = (Δ * r * ell) * Q := by
        calc
          (Δ * Real.sqrt H) * lam =
              Δ * (r * Real.sqrt Q) * (ell * Real.sqrt Q) := by rw [hrRoot, hellRoot]
          _ = (Δ * r * ell) * (Real.sqrt Q) ^ 2 := by ring
          _ = (Δ * r * ell) * Q := by rw [hrootSq]

theorem exists_seed_window_scale
    {H M Δ γ : ℝ} (hH : 4 ≤ H) (hM : 0 < M)
    (Ctime Cgrad : ℝ≥0) (hΔ : 0 < Δ) (hγ : 0 < γ) :
    ∃ k lam delta : ℝ, 0 < k ∧ 0 < lam ∧ 0 < delta ∧
      ∀ r t : ℝ, 0 < r → 2 * r ^ 2 < t →
        let Q := H * (r ^ 2)⁻¹
        let ell := lam / Real.sqrt Q
        let K := k * Q
        let tau := delta / Q
        let a := t - tau
        0 < ell ∧ 0 < tau ∧ tau ≤ r ^ 2 / 4 ∧ 1 ≤ Q * a ∧
          ell ≤ r / 50 ∧ 2 * ell < γ * r ∧
          (Cgrad : ℝ) * ell * Real.sqrt (2 * (M * Q)) ≤ 1 / 4 ∧
          K * ell ^ 2 ≤ 1 ∧ (r ^ 2)⁻¹ ≤ K ∧
          (2 * Real.sqrt 3 * (4 * M + max (8 * M) (2 * Real.exp 4))) * Q ≤ K ∧
          (Ctime : ℝ) * (M * Q) * tau ≤ 1 / 2 ∧ 8 * tau / ell < Δ * r := by
  obtain ⟨k, lam, delta, hk, hlam, hdelta, hJ, hHi, hlamH, hlamγ, hgrad, hkLam,
    hdeltaH, htimeDim, hdrift⟩ := exists_seed_window_constants hH hM Ctime Cgrad hΔ hγ
  refine ⟨k, lam, delta, hk, hlam, hdelta, ?_⟩
  exact seed_window_scale_of_constants hH hM Ctime Cgrad hlam hdelta hJ hHi
    hlamH hlamγ hgrad hkLam hdeltaH htimeDim hdrift

end DifferentialGeometry.Analysis.Calculus
