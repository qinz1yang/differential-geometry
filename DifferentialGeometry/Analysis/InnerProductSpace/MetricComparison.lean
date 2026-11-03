module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem abs_pairing_le_sqrt_mul_sqrt
    (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsym : ∀ v w, g v w = g w v)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (v w : E) :
    |g v w| ≤ Real.sqrt (g v v) * Real.sqrt (g w w) := by
  have hv_nn : 0 ≤ g v v := by
    by_cases hv : v = 0
    · subst v
      simp
    · exact (hpos v hv).le
  have hw_nn : 0 ≤ g w w := by
    by_cases hw : w = 0
    · subst w
      simp
    · exact (hpos w hw).le
  by_cases hw : w = 0
  · subst w
    simp
  have hwpos : 0 < g w w := hpos w hw
  let c : ℝ := g w w
  let a : ℝ := g v w
  let b : ℝ := g v v
  have hc : c ≠ 0 := ne_of_gt hwpos
  have hq : 0 ≤ g (v - (a / c) • w) (v - (a / c) • w) := by
    by_cases hz : v - (a / c) • w = 0
    · simp [hz]
    · exact (hpos _ hz).le
  have hexp : g (v - (a / c) • w) (v - (a / c) • w) = b - a * a / c := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rw [hsym w v]
    simp only [a, b, c]
    field_simp [hc]
    ring
  have hsq : a * a ≤ b * c := by
    have hnonneg : 0 ≤ b - a * a / c := by
      rw [hexp] at hq
      exact hq
    have hmul : 0 ≤ c * (b - a * a / c) := by
      change 0 ≤ g w w * (b - a * a / c)
      exact mul_nonneg hwpos.le hnonneg
    have hcalc : c * (b - a * a / c) = b * c - a * a := by
      field_simp [hc]
    have hmul' : 0 ≤ b * c - a * a := by
      simpa [hcalc] using hmul
    nlinarith
  calc
    |a| = Real.sqrt (a ^ 2) := (Real.sqrt_sq_eq_abs a).symm
    _ ≤ Real.sqrt (b * c) := by
      apply Real.sqrt_le_sqrt
      simpa [pow_two] using hsq
    _ = Real.sqrt b * Real.sqrt c := Real.sqrt_mul (by simpa [b] using hv_nn) _
    _ = Real.sqrt (g v v) * Real.sqrt (g w w) := by simp [b, c]

theorem metricComparisonDifferenceEndomorphism_self_adjoint
    (g₀ g₁ _h : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] E)
    (h0sym : ∀ v w, g₀ v w = g₀ w v)
    (h1sym : ∀ v w, g₁ v w = g₁ w v)
    (hD : ∀ v w, g₁ (D v) w = g₀ v w - g₁ v w) :
    ∀ v w, g₀ (D v) w = g₀ v (D w) := by
  let S : E →ₗ[ℝ] E := D + LinearMap.id
  have hS : ∀ v w, g₁ (S v) w = g₀ v w := by
    intro v w
    simp [S, hD v w]
  have hcross : ∀ v w, g₀ (S v) w = g₁ (S w) (S v) := by
    intro v w
    rw [h0sym (S v) w, ← hS w (S v)]
  intro v w
  have hDv : D v = S v - v := by
    simp [S]
  have hDw : D w = S w - w := by
    simp [S]
  have hleft : g₀ (D v) w = g₁ (S v) (S w) - g₁ (S v) w := by
    rw [hDv, map_sub, LinearMap.sub_apply, hcross v w, hS v w,
      h1sym (S w) (S v)]
  have hright : g₀ v (D w) = g₁ (S v) (S w) - g₁ (S v) w := by
    rw [hDw, map_sub, hS v (S w), hS v w]
  rw [hleft, hright]

theorem metricComparisonDifferenceEndomorphism_inner_le
    (g₀ g₁ h : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] E)
    (h0sym : ∀ v w, g₀ v w = g₀ w v)
    (_h1sym : ∀ v w, g₁ v w = g₁ w v)
    (h0pos : ∀ v, v ≠ 0 → 0 < g₀ v v)
    (htie : ∀ v w, g₁ v w = g₀ v w + h v w)
    (hD : ∀ v w, g₁ (D v) w = g₀ v w - g₁ v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : ∀ v w, |h v w| ≤ δ * Real.sqrt (g₀ v v) * Real.sqrt (g₀ w w))
    (v w : E) :
    |g₀ (D v) w| ≤
      (δ / (1 - δ)) * Real.sqrt (g₀ v v) * Real.sqrt (g₀ w w) := by
  have hg0_nonneg : ∀ x, 0 ≤ g₀ x x := by
    intro x
    by_cases hx : x = 0
    · subst x
      simp
    · exact (h0pos x hx).le
  let N : ℝ := Real.sqrt (g₀ (D v) (D v))
  let Nv : ℝ := Real.sqrt (g₀ v v)
  let κ : ℝ := δ / (1 - δ)
  have hcoeff : 0 < 1 - δ := by linarith
  have hκ : 0 ≤ κ := div_nonneg hδ_nn hcoeff.le
  have hN_nn : 0 ≤ N := Real.sqrt_nonneg _
  have hNv_nn : 0 ≤ Nv := Real.sqrt_nonneg _
  have hN_sq : N * N = g₀ (D v) (D v) := by
    dsimp [N]
    rw [← Real.sqrt_mul (hg0_nonneg _), Real.sqrt_mul_self (hg0_nonneg _)]
  have hDv : g₁ (D v) (D v) = -h v (D v) := by
    rw [hD v (D v), htie v (D v)]
    ring
  have hlow : (1 - δ) * g₀ (D v) (D v) ≤ g₁ (D v) (D v) := by
    have hsqrt_sq :
        Real.sqrt (g₀ (D v) (D v)) * Real.sqrt (g₀ (D v) (D v)) =
          g₀ (D v) (D v) := by
      rw [← Real.sqrt_mul (hg0_nonneg _), Real.sqrt_mul_self (hg0_nonneg _)]
    have hb : |h (D v) (D v)| ≤ δ * g₀ (D v) (D v) := by
      simpa only [mul_assoc, hsqrt_sq] using hδ (D v) (D v)
    have hbm := (abs_le.mp hb).1
    rw [htie (D v) (D v)]
    nlinarith
  have hgate : |h v (D v)| ≤ δ * Nv * N := by
    simpa [Nv, N] using hδ v (D v)
  have hg1_le : g₁ (D v) (D v) ≤ δ * Nv * N := by
    rw [hDv]
    exact (neg_le_abs (h v (D v))).trans hgate
  have hkey : (1 - δ) * (N * N) ≤ δ * Nv * N := by
    rw [hN_sq]
    exact hlow.trans hg1_le
  by_cases hN0 : N = 0
  · have hg0D : g₀ (D v) (D v) = 0 := by
      rw [← hN_sq, hN0, mul_zero]
    have hDzero : D v = 0 := by
      by_contra hne
      have hp := h0pos (D v) hne
      linarith
    have hz : g₀ (D v) w = 0 := by
      rw [hDzero]
      simp
    rw [hz, abs_zero]
    exact mul_nonneg (mul_nonneg hκ hNv_nn) (Real.sqrt_nonneg _)
  · have hNpos : 0 < N := lt_of_le_of_ne hN_nn (Ne.symm hN0)
    have hNN : (1 - δ) * N ≤ δ * Nv := by
      have hkey' : ((1 - δ) * N) * N ≤ (δ * Nv) * N := by
        nlinarith
      exact le_of_mul_le_mul_right hkey' hNpos
    have hNle : N ≤ κ * Nv := by
      dsimp [κ]
      rw [div_mul_eq_mul_div, le_div_iff₀ hcoeff]
      nlinarith
    have hcs := abs_pairing_le_sqrt_mul_sqrt g₀ h0sym h0pos (D v) w
    calc
      |g₀ (D v) w| ≤ N * Real.sqrt (g₀ w w) := by
        simpa [N] using hcs
      _ ≤ (κ * Nv) * Real.sqrt (g₀ w w) :=
        mul_le_mul_of_nonneg_right hNle (Real.sqrt_nonneg _)
      _ = (δ / (1 - δ)) * Real.sqrt (g₀ v v) * Real.sqrt (g₀ w w) := by
        simp [κ, Nv]

theorem sqrt_metricComparisonDifferenceEndomorphism_le
    (g₀ g₁ h : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] E)
    (h0sym : ∀ v w, g₀ v w = g₀ w v)
    (_h1sym : ∀ v w, g₁ v w = g₁ w v)
    (h0pos : ∀ v, v ≠ 0 → 0 < g₀ v v)
    (htie : ∀ v w, g₁ v w = g₀ v w + h v w)
    (hD : ∀ v w, g₁ (D v) w = g₀ v w - g₁ v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : ∀ v w, |h v w| ≤ δ * Real.sqrt (g₀ v v) * Real.sqrt (g₀ w w))
    (v : E) :
    Real.sqrt (g₀ (D v) (D v)) ≤ (δ / (1 - δ)) * Real.sqrt (g₀ v v) := by
  have hg0_nonneg : ∀ x, 0 ≤ g₀ x x := by
    intro x
    by_cases hx : x = 0
    · subst x
      simp
    · exact (h0pos x hx).le
  let N : ℝ := Real.sqrt (g₀ (D v) (D v))
  let Nv : ℝ := Real.sqrt (g₀ v v)
  let κ : ℝ := δ / (1 - δ)
  have hcoeff : 0 < 1 - δ := by linarith
  have hκ : 0 ≤ κ := div_nonneg hδ_nn hcoeff.le
  have hN_nn : 0 ≤ N := Real.sqrt_nonneg _
  have hN_sq : N * N = g₀ (D v) (D v) := by
    dsimp [N]
    rw [← Real.sqrt_mul (hg0_nonneg _), Real.sqrt_mul_self (hg0_nonneg _)]
  have hb := metricComparisonDifferenceEndomorphism_inner_le
    g₀ g₁ h D h0sym _h1sym h0pos htie hD hδ_lt hδ_nn hδ v (D v)
  have hb' : N * N ≤ κ * Nv * N := by
    have hnonneg : 0 ≤ g₀ (D v) (D v) := hg0_nonneg _
    rw [hN_sq]
    calc
      g₀ (D v) (D v) = |g₀ (D v) (D v)| := (abs_of_nonneg hnonneg).symm
      _ ≤ κ * Real.sqrt (g₀ v v) * N := by
        simpa [κ, N] using hb
      _ = κ * Nv * N := by simp [Nv]
  by_cases hN0 : N = 0
  · change N ≤ κ * Nv
    rw [hN0]
    exact mul_nonneg hκ (Real.sqrt_nonneg _)
  · have hNpos : 0 < N := lt_of_le_of_ne hN_nn (Ne.symm hN0)
    have hNN : N ≤ κ * Nv := by
      have hkey : N * N ≤ (κ * Nv) * N := by
        simpa [mul_assoc] using hb'
      exact le_of_mul_le_mul_right hkey hNpos
    exact hNN

theorem abs_sum_metricComparisonDifferenceEndomorphism_le
    {ι : Type*} [Fintype ι]
    (g₀ g₁ h : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] E)
    (h0sym : ∀ v w, g₀ v w = g₀ w v)
    (_h1sym : ∀ v w, g₁ v w = g₁ w v)
    (h0pos : ∀ v, v ≠ 0 → 0 < g₀ v v)
    (htie : ∀ v w, g₁ v w = g₀ v w + h v w)
    (hD : ∀ v w, g₁ (D v) w = g₀ v w - g₁ v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : ∀ v w, |h v w| ≤ δ * Real.sqrt (g₀ v v) * Real.sqrt (g₀ w w))
    (u v : ι → E) :
    |∑ i, g₀ (D (u i)) (v i)| ≤
      (δ / (1 - δ)) * Real.sqrt (∑ i, g₀ (u i) (u i)) *
        Real.sqrt (∑ i, g₀ (v i) (v i)) := by
  classical
  let κ : ℝ := δ / (1 - δ)
  have hcoeff : 0 < 1 - δ := by linarith
  have hκ : 0 ≤ κ := div_nonneg hδ_nn hcoeff.le
  let α : ι → ℝ := fun i => Real.sqrt (g₀ (u i) (u i))
  let β : ι → ℝ := fun i => Real.sqrt (g₀ (v i) (v i))
  have hα_nn : ∀ i, 0 ≤ α i := fun i => Real.sqrt_nonneg _
  have hβ_nn : ∀ i, 0 ≤ β i := fun i => Real.sqrt_nonneg _
  have hper : ∀ i, Real.sqrt (g₀ (D (u i)) (D (u i))) ≤ κ * α i := by
    intro i
    simpa [κ, α] using sqrt_metricComparisonDifferenceEndomorphism_le
      g₀ g₁ h D h0sym _h1sym h0pos htie hD hδ_lt hδ_nn hδ (u i)
  have hterm : ∀ i, |g₀ (D (u i)) (v i)| ≤ κ * α i * β i := by
    intro i
    have hcs := abs_pairing_le_sqrt_mul_sqrt g₀ h0sym h0pos (D (u i)) (v i)
    calc
      |g₀ (D (u i)) (v i)|
          ≤ Real.sqrt (g₀ (D (u i)) (D (u i))) * β i := by
        simpa [β] using hcs
      _ ≤ (κ * α i) * β i :=
        mul_le_mul_of_nonneg_right (hper i) (hβ_nn i)
      _ = κ * α i * β i := by ring
  have hsum1 : |∑ i, g₀ (D (u i)) (v i)| ≤ ∑ i, κ * α i * β i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum (fun i _ => hterm i)
  have hCSsum : (∑ i, α i * β i) ≤
      Real.sqrt (∑ i, α i ^ 2) * Real.sqrt (∑ i, β i ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α β
    have hL_nn : 0 ≤ ∑ i, α i * β i :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hα_nn i) (hβ_nn i))
    have hA_nn : 0 ≤ ∑ i, α i ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    calc
      ∑ i, α i * β i
          = Real.sqrt ((∑ i, α i * β i) ^ 2) := (Real.sqrt_sq hL_nn).symm
      _ ≤ Real.sqrt ((∑ i, α i ^ 2) * (∑ i, β i ^ 2)) :=
        Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ i, α i ^ 2) * Real.sqrt (∑ i, β i ^ 2) :=
        Real.sqrt_mul hA_nn _
  have hαsq : (∑ i, α i ^ 2) = ∑ i, g₀ (u i) (u i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp [α]
    exact Real.sq_sqrt (by
      by_cases hui : u i = 0
      · rw [hui]
        simp
      · exact (h0pos (u i) hui).le)
  have hβsq : (∑ i, β i ^ 2) = ∑ i, g₀ (v i) (v i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp [β]
    exact Real.sq_sqrt (by
      by_cases hvi : v i = 0
      · rw [hvi]
        simp
      · exact (h0pos (v i) hvi).le)
  calc
    |∑ i, g₀ (D (u i)) (v i)| ≤ ∑ i, κ * α i * β i := hsum1
    _ = κ * ∑ i, α i * β i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ κ * (Real.sqrt (∑ i, α i ^ 2) * Real.sqrt (∑ i, β i ^ 2)) :=
      mul_le_mul_of_nonneg_left hCSsum hκ
    _ = κ * Real.sqrt (∑ i, g₀ (u i) (u i)) *
          Real.sqrt (∑ i, g₀ (v i) (v i)) := by
      rw [hαsq, hβsq]
      ring

end DifferentialGeometry.Analysis.InnerProductSpace
