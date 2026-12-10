module

public import DifferentialGeometry.Analysis.Estimates.ProductBounds
public import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

@[expose] public section

noncomputable section
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Curvature



inductive TensorKind
  | ricci
  | riemann

abbrev TensorKind.arity : TensorKind → ℕ
  | .ricci => 2
  | .riemann => 4

inductive Term
  | inner (i j k : ℕ)
  | ricci (m : ℕ) (v : Fin (2 + m) → ℕ) (k : ℕ)
  | tensor (kind : TensorKind) (m : ℕ)
      (p : Fin (kind.arity + m)) (v : Fin (kind.arity + m) → ℕ)

def Term.Admissible (w n a : ℕ) : Term → Prop
  | .inner i j k => i + j + k ≤ w ∧ i ≤ n ∧ j ≤ n ∧ k ≤ n
  | .ricci m v k => (∑ i, v i) + k ≤ w ∧ (∀ i, v i ≤ n) ∧ k ≤ n ∧ m ≤ a
  | .tensor _ m p v => (∑ i ∈ Finset.univ.erase p, v i) ≤ w ∧
      (∀ i, i ≠ p → v i ≤ n) ∧ m ≤ a

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def Term.eval (g : SmoothRiemannianMetric I M) (x : M)
    (Z : ℕ → TangentSpace I x) (W : TangentSpace I x)
    (T : (kind : TensorKind) → (j : ℕ) →
      (Fin (kind.arity + j) → TangentSpace I x) → ℝ) : Term → ℝ
  | .inner i j k => g.inner x (Z i) (Z j) * g.inner x (Z k) W
  | .ricci m v k => T .ricci m (fun i => Z (v i)) * g.inner x (Z k) W
  | .tensor kind m p v => T kind m (Function.update (fun i => Z (v i)) p W)

theorem abs_eval_le_of_lower_derivative_bounds
    (g : SmoothRiemannianMetric I M) (x : M)
    (Z : ℕ → TangentSpace I x) (W : TangentSpace I x)
    (T : (kind : TensorKind) → (j : ℕ) →
      (Fin (kind.arity + j) → TangentSpace I x) → ℝ)
    {m : ℕ} (hm : 2 ≤ m) {C D ρ : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hρ : 1 ≤ ρ)
    (hT : ∀ (kind : TensorKind) (j : ℕ), j ≤ m + 1 →
      ∀ v : Fin (kind.arity + j) → TangentSpace I x,
        |T kind j v| ≤ C * ∏ i, Real.sqrt (g.inner x (v i) (v i)))
    (hZ : ∀ j ≤ m, Real.sqrt (g.inner x (Z j) (Z j)) ≤ D * ρ ^ j)
    (A : Term) (hA : A.Admissible (m + 3) (m + 2) (m + 1)) :
    |A.eval g x Z W T| ≤ C * D ^ (m + 4) *
      (ρ ^ (m + 3) + ρ ^ 2 * Real.sqrt (g.inner x (Z (m + 1)) (Z (m + 1))) +
        ρ * Real.sqrt (g.inner x (Z (m + 2)) (Z (m + 2)))) *
      Real.sqrt (g.inner x W W) := by
  classical
  let N := fun j => Real.sqrt (g.inner x (Z j) (Z j))
  let NW := Real.sqrt (g.inner x W W)
  let F := ρ ^ (m + 3) + ρ ^ 2 * N (m + 1) + ρ * N (m + 2)
  have hN (j : ℕ) : 0 ≤ N j := Real.sqrt_nonneg _
  have hNW : 0 ≤ NW := Real.sqrt_nonneg _
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hprod (r : ℕ) (S : Finset (Fin r)) (v : Fin r → ℕ)
      (hw : (∑ i ∈ S, v i) ≤ m + 3) (hv : ∀ i ∈ S, v i ≤ m + 2)
      (hcard : S.card ≤ m + 4) : (∏ i ∈ S, N (v i)) ≤ D ^ (m + 4) * F := by
    have hh := DifferentialGeometry.Analysis.prod_le_of_weight_sum_lt_two_mul S v N hD hρ hN
      (n := m + 1) (w := m + 3) (fun j hj => hZ j (by omega)) hw (by omega) hv
    have h2 : m + 3 - (m + 1) = 2 := by omega
    have h1 : m + 3 - (m + 1 + 1) = 1 := by omega
    rw [h2, h1, pow_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD hcard) hF)
  change |A.eval g x Z W T| ≤ C * D ^ (m + 4) * F * NW
  cases A with
  | inner i j k =>
    rcases hA with ⟨hw, hi, hj, hk⟩
    have hp : N i * N j * N k ≤ D ^ (m + 4) * F := by
      simpa [Fin.prod_univ_three] using hprod 3 Finset.univ ![i, j, k]
        (by simpa [Fin.sum_univ_three] using hw)
        (by simpa [Fin.forall_fin_succ] using And.intro hi (And.intro hj hk)) (by simp)
    have hab := DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt g x (Z i) (Z j)
    have hkw := DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt g x (Z k) W
    have hraw : |Term.eval g x Z W T (.inner i j k)| ≤ (N i * N j * N k) * NW := by
      change |g.inner x (Z i) (Z j) * g.inner x (Z k) W| ≤ _
      rw [abs_mul]
      exact (mul_le_mul hab hkw (abs_nonneg _) (mul_nonneg (hN i) (hN j))).trans_eq (by
        dsimp only [N, NW]; ring)
    refine hraw.trans ((mul_le_mul_of_nonneg_right hp hNW).trans ?_)
    have hc := mul_le_mul_of_nonneg_right hC
      (mul_nonneg (mul_nonneg (pow_nonneg hD0 (m + 4)) hF) hNW)
    simpa only [one_mul, mul_assoc] using hc
  | ricci j v k =>
    rcases hA with ⟨hw, hv, hk, hj⟩
    have hp := hprod (2 + j + 1) Finset.univ (Fin.cons k v)
      (by simpa [Fin.sum_univ_succ, add_comm] using hw)
      (by intro i _; exact Fin.cases hk (fun i => hv i) i)
      (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
    rw [Fin.prod_univ_succ] at hp
    simp only [Fin.cons_zero, Fin.cons_succ] at hp
    have htensor : |T .ricci j (fun i => Z (v i))| ≤ C * ∏ i, N (v i) := by
      simpa only [N] using hT .ricci j hj (fun i => Z (v i))
    have hkw := DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt g x (Z k) W
    have hraw : |Term.eval g x Z W T (.ricci j v k)| ≤
        C * (N k * ∏ i, N (v i)) * NW := by
      change |T .ricci j (fun i => Z (v i)) * g.inner x (Z k) W| ≤ _
      rw [abs_mul]
      exact (mul_le_mul htensor hkw (abs_nonneg _)
        (mul_nonneg hC0 (Finset.prod_nonneg (fun i _ => hN (v i))))).trans_eq (by
          dsimp only [N, NW]; ring)
    refine hraw.trans ?_
    calc
      _ ≤ C * (D ^ (m + 4) * F) * NW :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC0) hNW
      _ = _ := by ring
  | tensor kind j p v =>
    rcases hA with ⟨hw, hv, hj⟩
    have hp := hprod (kind.arity + j) (Finset.univ.erase p) v hw
      (fun i hi => hv i (Finset.ne_of_mem_erase hi)) (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
        cases kind <;> dsimp only [TensorKind.arity] <;> omega)
    have htensor : |T kind j (Function.update (fun i => Z (v i)) p W)| ≤
        C * (NW * ∏ i ∈ Finset.univ.erase p, N (v i)) := by
      have h := hT kind j hj (Function.update (fun i => Z (v i)) p W)
      have hvals : (∏ i, Real.sqrt
          (g.inner x (Function.update (fun i => Z (v i)) p W i)
            (Function.update (fun i => Z (v i)) p W i))) =
          NW * ∏ i ∈ Finset.univ.erase p, N (v i) := by
        rw [← Finset.mul_prod_erase Finset.univ
          (fun i => Real.sqrt (g.inner x (Function.update (fun i => Z (v i)) p W i)
            (Function.update (fun i => Z (v i)) p W i))) (Finset.mem_univ p)]
        congr 1
        · simp only [Function.update_self, NW]
        · apply Finset.prod_congr rfl
          intro i hi
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rwa [hvals] at h
    have hraw : |Term.eval g x Z W T (.tensor kind j p v)| ≤
        C * (NW * ∏ i ∈ Finset.univ.erase p, N (v i)) := by
      simpa only [Term.eval] using htensor
    refine hraw.trans ?_
    calc
      _ ≤ C * (NW * (D ^ (m + 4) * F)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hNW) hC0
      _ = _ := by ring



end DifferentialGeometry.Geometry.Curvature
