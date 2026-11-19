module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Real

theorem le_sqrt_mul_of_sq_le_mul_sq {X B K : ℝ} (hX : 0 ≤ X) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (h : X ^ 2 ≤ B * K ^ 2) : X ≤ Real.sqrt B * K := by
  have hR : 0 ≤ Real.sqrt B * K := mul_nonneg (Real.sqrt_nonneg B) hK
  have hsq : X ^ 2 ≤ (Real.sqrt B * K) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hB]
  exact (sq_le_sq₀ hX hR).mp hsq

theorem le_sq_of_sqrt_le_mul_max {N C R M : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hsqrt : Real.sqrt N ≤ C * max R 1) (hR : R ≤ 2 * M) (hM : 1 ≤ M) :
    N ≤ (2 * C * M) ^ 2 := by
  have hmax : max R 1 ≤ 2 * M := max_le hR (by linarith)
  have h1 : Real.sqrt N ≤ 2 * C * M := hsqrt.trans (by nlinarith)
  calc N = Real.sqrt N ^ 2 := (Real.sq_sqrt hN).symm
    _ ≤ (2 * C * M) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2

theorem sqrt_inv_sq_mul {R : ℝ} (hR : 0 < R) (a : ℝ) :
    Real.sqrt (R⁻¹ ^ 2 * a) = R⁻¹ * Real.sqrt a := by
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hR).le]

theorem lt_mul_sqrt_of_le_half_mul_sqrt {d θ q : ℝ} (hθ : 0 < θ) (hq : 0 < q)
    (h : d ≤ θ / 2 * Real.sqrt q) : d < θ * Real.sqrt q := by
  have hs := Real.sqrt_pos.mpr hq
  nlinarith

theorem rpow_three_halves_eq_mul_sqrt {x : Real} (hx : 0 ≤ x) :
    x ^ (3 / 2 : Real) = x * Real.sqrt x := by
  have hsplit : (3 / 2 : Real) = 1 + 1 / 2 := by norm_num
  rw [hsplit, Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem exists_pos_le_min_sqrt_inv {R q : ℝ} (hR : 0 < R) (hq : 0 < q) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ q ≤ (ρ ^ 2)⁻¹ ∧ min R (Real.sqrt q⁻¹) ≤ ρ := by
  let ρ := min R (Real.sqrt q⁻¹)
  have hρ : 0 < ρ := lt_min hR (Real.sqrt_pos.mpr (inv_pos.mpr hq))
  have hsq : ρ ^ 2 ≤ q⁻¹ := by
    calc
      ρ ^ 2 ≤ (Real.sqrt q⁻¹) ^ 2 :=
        pow_le_pow_left₀ hρ.le (min_le_right _ _) 2
      _ = q⁻¹ := Real.sq_sqrt (inv_pos.mpr hq).le
  refine ⟨ρ, hρ, min_le_left _ _, ?_, le_rfl⟩
  simpa only [inv_inv] using inv_anti₀ (sq_pos_of_pos hρ) hsq

theorem sqrt_mul_sq {R0 r : ℝ} (hR0 : 0 ≤ R0) (hr : 0 < r) :
    Real.sqrt (R0 * r ^ 2) = Real.sqrt R0 * r := by
  rw [Real.sqrt_mul hR0, Real.sqrt_sq hr.le]

theorem sqrt_mul_eq_mul_sqrt_assoc {B : ℝ} (hB : 0 ≤ B) (Q sigma : ℝ) :
    Real.sqrt B * (Real.sqrt Q * sigma) = Real.sqrt (B * Q) * sigma := by
  rw [Real.sqrt_mul hB]
  ring


theorem div_sqrt_lt_half_of_sq_lt_mul {L eta s e : ℝ} (hL : 0 < L) (heta : 0 < eta)
    (h : (2 * L / eta) ^ 2 < s * e) :
    L / Real.sqrt (s * e) < eta / 2 := by
  have hpos : 0 < 2 * L / eta := by positivity
  have hlt : 2 * L / eta < Real.sqrt (s * e) := by
    rw [Real.lt_sqrt hpos.le]
    exact h
  have hdiv := div_lt_div_of_pos_left hL hpos hlt
  have heq : L / (2 * L / eta) = eta / 2 := by
    field_simp
  simpa only [heq] using hdiv

theorem div_sqrt_lt_mul_of_div_sqrt_mul_sq_lt {L eta s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (h : L / Real.sqrt (s * d ^ 2) < eta) : L / Real.sqrt s < d * eta := by
  have hsqrt : Real.sqrt (s * d ^ 2) = Real.sqrt s * d := by
    rw [Real.sqrt_mul hs.le, Real.sqrt_sq hd.le]
  rw [hsqrt] at h
  have hne : Real.sqrt s ≠ 0 := by positivity
  calc L / Real.sqrt s = d * (L / (Real.sqrt s * d)) := by
        field_simp
    _ < d * eta := mul_lt_mul_of_pos_left h hd

theorem sqrt_le_mul_sqrt_of_le_sq_mul {A F a b c : ℝ} (hF : 0 ≤ F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hA : A ≤ F ^ 2 * a * b * c) :
    Real.sqrt A ≤ F * Real.sqrt a * Real.sqrt b * Real.sqrt c := by
  have hprod : F ^ 2 * a * b * c = (F * Real.sqrt a * Real.sqrt b * Real.sqrt c) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc]
  calc Real.sqrt A ≤ Real.sqrt ((F * Real.sqrt a * Real.sqrt b * Real.sqrt c) ^ 2) := by
        rw [← hprod]
        exact Real.sqrt_le_sqrt hA
    _ = F * Real.sqrt a * Real.sqrt b * Real.sqrt c := Real.sqrt_sq (by positivity)

theorem volume_lower_real {δ q q' C2 C2' : ℝ} (hδ : δ ≤ 1 / 10) (hq : 0 < q)
    (hq' : q / 2 ≤ q') (hC2 : 1 ≤ C2) (hC2' : 1000 * C2 ≤ C2') :
    C2'⁻¹ / (q' * Real.sqrt q') ≤ Real.sqrt ((1 - δ) ^ 3) * (C2⁻¹ / (q * Real.sqrt q)) := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hq'0 : 0 < q' := by linarith
  have hsq' : Real.sqrt q / 2 ≤ Real.sqrt q' := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, Real.sq_sqrt hq.le]
    linarith
  have hZ' : q * Real.sqrt q / 4 ≤ q' * Real.sqrt q' := by
    have := mul_le_mul hq' hsq' (by positivity) hq'0.le
    linarith
  have hC2pos : 0 < C2 := by linarith
  have hinv : C2'⁻¹ ≤ (1000 * C2)⁻¹ := inv_anti₀ (by positivity) hC2'
  have hL : C2'⁻¹ / (q' * Real.sqrt q') ≤ (1000 * C2)⁻¹ / (q * Real.sqrt q / 4) :=
    div_le_div₀ (by positivity) hinv (by positivity) hZ'
  have he : (1000 * C2)⁻¹ / (q * Real.sqrt q / 4) = 1 / 250 * (C2⁻¹ / (q * Real.sqrt q)) := by
    field_simp
    ring
  have hs : 1 / 2 ≤ Real.sqrt ((1 - δ) ^ 3) := by
    apply Real.le_sqrt_of_sq_le
    have h1 : (9 / 10 : ℝ) ^ 3 ≤ (1 - δ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    nlinarith
  have hX : 0 ≤ C2⁻¹ / (q * Real.sqrt q) := by positivity
  have h2 : 1 / 2 * (C2⁻¹ / (q * Real.sqrt q)) ≤
      Real.sqrt ((1 - δ) ^ 3) * (C2⁻¹ / (q * Real.sqrt q)) := mul_le_mul_of_nonneg_right hs hX
  rw [he] at hL
  nlinarith

theorem le_add_sq_div_of_sub_sq_le {r v δ β ρ : ℝ} (hr : ρ ≤ r) (hδρ : δ < ρ) (hvr : v ≤ r)
    (hd : (r - δ) ^ 2 ≤ (r - v) ^ 2 + β ^ 2) : v ≤ δ + β ^ 2 / (ρ - δ) := by
  have hρδ : 0 < ρ - δ := by linarith
  by_contra h
  have h := not_le.1 h
  have hβ : 0 ≤ β ^ 2 / (ρ - δ) := by positivity
  have hvδ : δ < v := by linarith
  have key : (v - δ) * (2 * r - v - δ) ≤ β ^ 2 := by nlinarith
  have h2 : (v - δ) * (ρ - δ) ≤ (v - δ) * (2 * r - v - δ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : v - δ ≤ β ^ 2 / (ρ - δ) := by
    rw [le_div_iff₀ hρδ]
    linarith
  linarith

theorem sq_lt_of_mem_Ioo_sqrt {e t : ℝ} (he : 0 ≤ e)
    (ht : t ∈ Set.Ioo (-Real.sqrt e) (Real.sqrt e)) : t ^ 2 < e := by
  have h := sq_lt_sq' ht.1 ht.2
  rwa [Real.sq_sqrt he] at h

end DifferentialGeometry.Analysis.Real
