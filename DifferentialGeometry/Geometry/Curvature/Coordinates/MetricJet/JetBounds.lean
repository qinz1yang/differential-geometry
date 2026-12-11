module

public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.Curvature
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet


def jetRiemannBound (n : ℕ) (C1 C2 K : ℝ) : ℝ :=
  2 * ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * (K * (K * C1))) * (3 * C1) + K * (3 * C2)))
    + (n : ℝ) * (2 * ((n : ℝ) * (K * (3 * C1)) * ((n : ℝ) * (K * (3 * C1)))))

private theorem abs_fin_sum_le (n : ℕ) {f : Fin n → ℝ} {C : ℝ} (h : ∀ i, |f i| ≤ C) :
    |∑ i, f i| ≤ (n : ℝ) * C := by
  calc
    |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, C := Finset.sum_le_sum fun i _ => h i
    _ = (n : ℝ) * C := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem abs_sub_le_abs_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

private theorem abs_add_sub_le (a b c : ℝ) : |a + b - c| ≤ |a| + |b| + |c| := by
  have h1 : |a + b - c| ≤ |a + b| + |c| := abs_sub_le_abs_add (a + b) c
  have h2 : |a + b| ≤ |a| + |b| := abs_add_le a b
  linarith

private theorem abs_jetChristoffel_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : Fin n → E) {p : MetricJet.MatJet E n} {C1 K : ℝ}
    (h1 : ∀ (i l m : Fin n), |p.2.1 (b i) l m| ≤ C1)
    (hK : ∀ k l : Fin n, |(Matrix.of p.1)⁻¹ k l| ≤ K)
    (hK0 : 0 ≤ K) (i j k : Fin n) :
    |MetricJet.jetChristoffel b p i j k| ≤ (n : ℝ) * (K * (3 * C1)) := by
  classical
  rw [MetricJet.jetChristoffel]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsum :
      |∑ l : Fin n, (Matrix.of p.1)⁻¹ k l *
          (p.2.1 (b i) l j + p.2.1 (b j) l i - p.2.1 (b l) i j)| ≤
        (n : ℝ) * (K * (3 * C1)) :=
    abs_fin_sum_le n (fun l => by
      rw [abs_mul]
      refine mul_le_mul (hK k l) ?_ (abs_nonneg _) hK0
      calc
        |p.2.1 (b i) l j + p.2.1 (b j) l i - p.2.1 (b l) i j|
            ≤ |p.2.1 (b i) l j| + |p.2.1 (b j) l i| + |p.2.1 (b l) i j| :=
              abs_add_sub_le _ _ _
        _ ≤ C1 + C1 + C1 := by linarith [h1 i l j, h1 j l i, h1 l i j]
        _ = 3 * C1 := by ring)
  calc
    (1 / 2) * |∑ l : Fin n, (Matrix.of p.1)⁻¹ k l *
        (p.2.1 (b i) l j + p.2.1 (b j) l i - p.2.1 (b l) i j)|
        ≤ 1 * |∑ l : Fin n, (Matrix.of p.1)⁻¹ k l *
            (p.2.1 (b i) l j + p.2.1 (b j) l i - p.2.1 (b l) i j)| :=
          mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    _ = |∑ l : Fin n, (Matrix.of p.1)⁻¹ k l *
            (p.2.1 (b i) l j + p.2.1 (b j) l i - p.2.1 (b l) i j)| := one_mul _
    _ ≤ (n : ℝ) * (K * (3 * C1)) := hsum

private theorem abs_jetChristoffelDeriv_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : Fin n → E) {p : MetricJet.MatJet E n} {C1 C2 K : ℝ}
    (h1 : ∀ (i l m : Fin n), |p.2.1 (b i) l m| ≤ C1)
    (h2 : ∀ (m i l j : Fin n), |p.2.2 (b m) (b i) l j| ≤ C2)
    (hK : ∀ k l : Fin n, |(Matrix.of p.1)⁻¹ k l| ≤ K)
    (hC1 : 0 ≤ C1) (hK0 : 0 ≤ K) (m i j k : Fin n) :
    |MetricJet.jetChristoffelDeriv b p m i j k| ≤
      (n : ℝ) *
        ((n : ℝ) * ((n : ℝ) * (K * (K * C1))) * (3 * C1)
          + K * (3 * C2)) := by
  classical
  have htri1 : ∀ l : Fin n, |p.2.1 (b i) l j + p.2.1 (b j) l i - p.2.1 (b l) i j| ≤ 3 * C1 := by
    intro l
    refine le_trans (abs_add_sub_le _ _ _) ?_
    have := h1 i l j
    have := h1 j l i
    have := h1 l i j
    linarith
  have htri2 : ∀ l : Fin n, |p.2.2 (b m) (b i) l j + p.2.2 (b m) (b j) l i
      - p.2.2 (b m) (b l) i j| ≤ 3 * C2 := by
    intro l
    refine le_trans (abs_add_sub_le _ _ _) ?_
    have := h2 m i l j
    have := h2 m j l i
    have := h2 m l i j
    linarith
  have hfirst : ∀ l : Fin n,
      |∑ a : Fin n, ∑ c : Fin n,
        (Matrix.of p.1)⁻¹ k a * (Matrix.of p.1)⁻¹ c l * p.2.1 (b m) a c| ≤
          (n : ℝ) *
            ((n : ℝ) * (K * (K * C1))) := fun l =>
    abs_fin_sum_le n (fun a =>
      abs_fin_sum_le n (fun c => by
        rw [abs_mul, abs_mul]
        refine le_trans (mul_le_mul (mul_le_mul (hK k a) (hK c l) (abs_nonneg _) hK0)
          (h1 m a c) (abs_nonneg _) (mul_nonneg hK0 hK0)) ?_
        exact le_of_eq (by ring)))
  rw [MetricJet.jetChristoffelDeriv, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsum : |∑ l : Fin n,
      ((-∑ a : Fin n, ∑ c : Fin n,
          (Matrix.of p.1)⁻¹ k a * (Matrix.of p.1)⁻¹ c l * p.2.1 (b m) a c) *
          (p.2.1 (b i) l j + p.2.1 (b j) l i - p.2.1 (b l) i j)
        + (Matrix.of p.1)⁻¹ k l *
          (p.2.2 (b m) (b i) l j + p.2.2 (b m) (b j) l i - p.2.2 (b m) (b l) i j))| ≤
      (n : ℝ) *
        ((n : ℝ) * ((n : ℝ) * (K * (K * C1))) * (3 * C1)
          + K * (3 * C2)) :=
    abs_fin_sum_le n (fun l => by
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul, abs_neg]
        refine le_trans (mul_le_mul (hfirst l) (htri1 l) (abs_nonneg _) ?_)
          (le_of_eq (by ring))
        exact mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hK0 (mul_nonneg hK0 hC1)))
      · rw [abs_mul]
        exact mul_le_mul (hK k l) (htri2 l) (abs_nonneg _) hK0)
  calc
    (1 / 2) * |∑ l : Fin n,
        ((-∑ a : Fin n, ∑ c : Fin n,
            (Matrix.of p.1)⁻¹ k a * (Matrix.of p.1)⁻¹ c l * p.2.1 (b m) a c) *
            (p.2.1 (b i) l j + p.2.1 (b j) l i - p.2.1 (b l) i j)
          + (Matrix.of p.1)⁻¹ k l *
            (p.2.2 (b m) (b i) l j + p.2.2 (b m) (b j) l i - p.2.2 (b m) (b l) i j))|
        ≤ 1 * |∑ l : Fin n,
            ((-∑ a : Fin n, ∑ c : Fin n,
                (Matrix.of p.1)⁻¹ k a * (Matrix.of p.1)⁻¹ c l * p.2.1 (b m) a c) *
                (p.2.1 (b i) l j + p.2.1 (b j) l i - p.2.1 (b l) i j)
              + (Matrix.of p.1)⁻¹ k l *
                (p.2.2 (b m) (b i) l j + p.2.2 (b m) (b j) l i - p.2.2 (b m) (b l) i j))| :=
          mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    _ = _ := one_mul _
    _ ≤ (n : ℝ) *
        ((n : ℝ) * ((n : ℝ) * (K * (K * C1))) * (3 * C1)
          + K * (3 * C2)) := hsum

theorem abs_jetRiemann_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : Fin n → E) {p : MetricJet.MatJet E n} {C1 C2 K : ℝ}
    (h1 : ∀ (i l m : Fin n), |p.2.1 (b i) l m| ≤ C1)
    (h2 : ∀ (m i l j : Fin n), |p.2.2 (b m) (b i) l j| ≤ C2)
    (hK : ∀ k l : Fin n, |(Matrix.of p.1)⁻¹ k l| ≤ K)
    (hC1 : 0 ≤ C1) (hK0 : 0 ≤ K) (i j k l : Fin n) :
    |MetricJet.jetRiemann b p i j k l| ≤ jetRiemannBound n C1 C2 K := by
  classical
  have hC3 : (0 : ℝ) ≤ 3 * C1 := by linarith
  have hΓ : ∀ a c e : Fin n,
      |MetricJet.jetChristoffel b p a c e| ≤ (n : ℝ) * (K * (3 * C1)) :=
    fun a c e => abs_jetChristoffel_le b h1 hK hK0 a c e
  have hD : ∀ a c e f : Fin n,
      |MetricJet.jetChristoffelDeriv b p a c e f| ≤
        (n : ℝ) *
          ((n : ℝ) * ((n : ℝ) * (K * (K * C1))) * (3 * C1)
            + K * (3 * C2)) :=
    fun a c e f => abs_jetChristoffelDeriv_le b h1 h2 hK hC1 hK0 a c e f
  have hGnn : (0 : ℝ) ≤ (n : ℝ) * (K * (3 * C1)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hK0 hC3)
  have hS : |∑ m : Fin n,
        (MetricJet.jetChristoffel b p j m l * MetricJet.jetChristoffel b p i k m
          - MetricJet.jetChristoffel b p k m l * MetricJet.jetChristoffel b p i j m)| ≤
      (n : ℝ) *
        (2 * ((n : ℝ) * (K * (3 * C1)) *
          ((n : ℝ) * (K * (3 * C1))))) :=
    abs_fin_sum_le n (fun m => by
      have hx : |MetricJet.jetChristoffel b p j m l * MetricJet.jetChristoffel b p i k m| ≤
          ((n : ℝ) * (K * (3 * C1))) *
            ((n : ℝ) * (K * (3 * C1))) := by
        rw [abs_mul]
        exact mul_le_mul (hΓ j m l) (hΓ i k m) (abs_nonneg _) hGnn
      have hy : |MetricJet.jetChristoffel b p k m l * MetricJet.jetChristoffel b p i j m| ≤
          ((n : ℝ) * (K * (3 * C1))) *
            ((n : ℝ) * (K * (3 * C1))) := by
        rw [abs_mul]
        exact mul_le_mul (hΓ k m l) (hΓ i j m) (abs_nonneg _) hGnn
      linarith [abs_sub_le_abs_add
        (MetricJet.jetChristoffel b p j m l * MetricJet.jetChristoffel b p i k m)
        (MetricJet.jetChristoffel b p k m l * MetricJet.jetChristoffel b p i j m)])
  rw [MetricJet.jetRiemann]
  calc
    |MetricJet.jetChristoffelDeriv b p j i k l - MetricJet.jetChristoffelDeriv b p k i j l
        + ∑ m : Fin n, (MetricJet.jetChristoffel b p j m l * MetricJet.jetChristoffel b p i k m
          - MetricJet.jetChristoffel b p k m l * MetricJet.jetChristoffel b p i j m)|
        ≤ |MetricJet.jetChristoffelDeriv b p j i k l - MetricJet.jetChristoffelDeriv b p k i j l|
          + |∑ m : Fin n, (MetricJet.jetChristoffel b p j m l * MetricJet.jetChristoffel b p i k m
            - MetricJet.jetChristoffel b p k m l * MetricJet.jetChristoffel b p i j m)| :=
          abs_add_le _ _
    _ ≤ (|MetricJet.jetChristoffelDeriv b p j i k l|
          + |MetricJet.jetChristoffelDeriv b p k i j l|)
          + (n : ℝ) *
            (2 * ((n : ℝ) * (K * (3 * C1)) *
              ((n : ℝ) * (K * (3 * C1))))) :=
          add_le_add (abs_sub_le_abs_add _ _) hS
    _ ≤ ((n : ℝ) *
          ((n : ℝ) * ((n : ℝ) * (K * (K * C1))) * (3 * C1)
            + K * (3 * C2))
        + (n : ℝ) *
          ((n : ℝ) * ((n : ℝ) * (K * (K * C1))) * (3 * C1)
            + K * (3 * C2)))
        + (n : ℝ) *
          (2 * ((n : ℝ) * (K * (3 * C1)) *
            ((n : ℝ) * (K * (3 * C1))))) :=
          add_le_add (add_le_add (hD j i k l) (hD k i j l)) le_rfl
    _ = jetRiemannBound n C1 C2 K := by
      rw [jetRiemannBound]
      ring


end DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet
